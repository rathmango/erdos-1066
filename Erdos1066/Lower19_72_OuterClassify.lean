module

public import Erdos1066.Lower19_72_OuterClassifyGeom2
public import Erdos1066.Lower19_72_OuterV10SubExec
public import Erdos1066.Lower19_72_OuterV10SubExec2
public import Erdos1066.Lower19_72_CertRule_Tails
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2ASkip
public import Erdos1066.Lower19_72_CertRule_FastStep

@[expose] public section

/-!
# Unconditional V10 Outer-Boundary Classification (`19 / 72`)

Discharges every single-interval finite hole and infinite tail in `SingleIntervalRefutedStrict`
by executing the pure-kernel fixed-point DP tables (`CertRule_Tails_*` and
`CertRule_Tails_Ch2ASkip`) through the exact single-interval refutation engines of
`OuterV10SubExec` and `OuterV10SubExec2`:

- Clean strip (`clean_v10_refute_single_ctrl`):
  `clean_h0` (`clean0_table`), `clean_h1` (`clean1_table`), `ch2A` (`ch2A_table` +
  `ch2ASkip_table` for the skipped-`2!!` subcase), and `ch2B` (`ch2B_table` + witness-free
  1-hop `2!!`-before-`.st3` bridge).
- Single-defect endpoints (`a5_ant_v10_refute_single`, `end_defect_v10_refute_single`):
  `endH2` and `endH3` across all four `EndKind`s (`a5`, `ant`, `m5e`, `mnte`).
- Double-defect endpoints (`double_defect_v10_refute_single`):
  `doubleEnd` across all four `(t0, tL)` pairs (`k = 0, 1, 2, ≥ 3`).
- Interior corners (`m5i_v10_refute_single`, `mnti_v10_refute_single`):
  `m5i` (both `deg(u5) ≤ 5` budget and `deg(u5) = 6` hex) and `mnti` (`L4 = 0 / ≥ 1`,
  `R4 = 0 / ≥ 1`, `forbid_33` and `only_33`).

Exports the three unconditional headline theorems:
- `not_singleIntervalRefutedStrict`
- `exists_v10_classification_unconditional`
- `exists_v10_outerAssignment_unconditional`
-/

namespace Erdos1066.Lower19_72.OuterClassify

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast effectiveLast_compatible effectiveLast_transition effectiveLast_branches
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleTails

/-! ## Section 1: Shared 1-Node Rule Window, Pool Helpers, and Generalized Traces -/

section SharedHelpers

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

private def singleRule : RuleSpec :=
  { la := 0, nodes := [0], ems := [], ra := 0 }

private def singleGeom (t0 tL : Bool) : ℕ → GeomBlockSpec :=
  fun _ =>
    { teLo := 0, teHi := 1500, dMin := 1, isM1 := false,
      t0 := t0, tL := tL, hasT := true, isAnc := false }

private def singleNodeT0 (t0 : Bool) : ℕ → Bool := fun _ => t0

private lemma cycShift_zero_eq (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    cycShift (numIntervals_pos C) r 0 = r :=
  Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt r.isLt])

private lemma single_ruleWindowGeom {t0 tL : Bool}
    (hD : 1 ≤ intLen C r)
    (hTlo : 0 ≤ intTEff C r)
    (hThi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL) :
    RuleWindowGeom C (singleGeom t0 tL) r singleRule where
  hnodes_pos := by simp [singleRule]
  hla_le := by simp [singleRule]
  hra_le := by simp [singleRule]
  hmatch t ht := by
    have ht0 : t = 0 := by simp [singleRule] at ht; omega
    subst ht0
    rw [cycShift_zero_eq]
    refine ⟨rfl, le_rfl, hD, ⟨by simpa [singleGeom] using hTlo, by simpa [singleGeom] using hThi⟩,
      (fun h => by cases h),
      (fun h => hflags.ht0.mp h),
      (fun h _ htri => by have h1 := hflags.ht0.mpr htri; simp only [singleGeom] at h; rw [h] at h1; cases h1),
      (fun h => hflags.htL.mp h),
      (fun h _ htri => by have h1 := hflags.htL.mpr htri; simp only [singleGeom] at h; rw [h] at h1; cases h1)⟩
  hla_tri h := by simp [singleRule] at h
  hra_tri h := by simp [singleRule] at h
  hT_bound t ht _ := by
    have ht0 : t = 0 := by simp [singleRule] at ht; omega
    subst ht0
    rw [cycShift_zero_eq]
    have hpi := pi_div_three_eq_ddeg
    push_cast at hThi
    linarith
  hm1_nt t ht hm := by
    have ht0 : t = 0 := by simp [singleRule] at ht; omega
    subst ht0
    simp [singleGeom] at hm

private lemma single_windowChordFree (t0 tL : Bool) :
    WindowChordFree C (winBaseIdx C r singleRule.la)
      (winOffExt C r singleRule.la singleRule.nodes.length)
      (ruleBlocks (singleGeom t0 tL) singleRule.la singleRule.ra singleRule.nodes) := by
  intro i j hij hj
  have hlen : (ruleBlocks (singleGeom t0 tL) singleRule.la singleRule.ra singleRule.nodes).length = 1 := by
    simp [singleRule, ruleBlocks]
  omega

private lemma cleanStrip_intervalFlags (hS : CleanStrip C r) (hD : 2 ≤ intLen C r) :
    IntervalFlags C r false true true := by
  refine ⟨⟨(fun h => by cases h), (fun h => by omega)⟩,
    ⟨(fun _ => by simpa only [intVert_zero] using hS.htri 0 (by omega)), (fun _ => rfl)⟩,
    ⟨(fun _ => by rw [intLastEdge_eq]; exact hS.htri (intLen C r - 1) (by omega)), (fun _ => rfl)⟩⟩

private lemma cleanStrip_intTEff_nonneg (hS : CleanStrip C r) (hD : 2 ≤ intLen C r) :
    0 ≤ intTEff C r := by
  have hfam : IntervalNodeFamily C r .cleanStrip :=
    .cleanStrip hD (fun j => hS.hdeg (j.val + 1) (by omega) (by omega))
      (fun j => hS.htri j.val j.isLt)
  rw [← cleanStrip_cleanConc_eq hfam]
  exact cleanConc_nonneg C r

private lemma hReal_le_three_of_lt_1200 (hS : CleanStrip C r) (hD : 2 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    hReal C r ≤ 3 := by
  have hfam : IntervalNodeFamily C r .cleanStrip :=
    .cleanStrip hD (fun j => hS.hdeg (j.val + 1) (by omega) (by omega))
      (fun j => hS.htri j.val j.isLt)
  by_contra h4
  have hge := (cleanStrip_le_hReal_iff hfam 4).mp (by omega)
  push_cast at hge hT
  linarith

private lemma assocDP_leBool_refl {K : Type} [DecidableEq K] (a : List (K × Int)) :
    AssocDP.leBool a a = true := by
  unfold AssocDP.leBool
  rw [List.all_eq_true]
  intro p hp
  rw [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  exact ⟨p, hp, by simp⟩

private lemma poolLeBool_dp10_refl (P : List DP10) : poolLeBool DP10.leBool P P = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  intro d hd
  rw [List.any_eq_true]
  exact ⟨d, hd, assocDP_leBool_refl d⟩

private lemma poolLeBool_dp6_refl (P : List DP6) : poolLeBool DP6.leBool P P = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  intro d hd
  rw [List.any_eq_true]
  exact ⟨d, hd, assocDP_leBool_refl d⟩

private lemma poolLeBool_dp13_refl_loc (P : List DP13) : poolLeBool DP13.leBool P P = true := by
  unfold poolLeBool; rw [List.all_eq_true]; intro d hd; rw [List.any_eq_true]
  refine ⟨d, hd, ?_⟩
  unfold DP13.leBool; rw [List.all_eq_true]; intro s _; simp

private def trivialFixTable (P : List DP10) : FixPoolTable :=
  { pools := [P], edges := [] }

private lemma trivialFixTable_closedOK (P : List DP10) : (trivialFixTable P).closedOK = true := by
  simp [trivialFixTable, FixPoolTable.closedOK]

private lemma frozenNormalize_fields (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).prevPrev = s.prevPrev ∧
    (frozenNormalize cap s).prev = s.prev ∧
    (frozenNormalize cap s).merged = s.merged ∧
    (frozenNormalize cap s).reqNext = s.reqNext ∧
    (frozenNormalize cap s).leftBusy = s.leftBusy ∧
    (frozenNormalize cap s).inOneX = s.inOneX ∧
    (frozenNormalize cap s).age = s.age ∧
    (frozenNormalize cap s).atR = s.atR := by
  unfold frozenNormalize; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma frozenNormalize_params (cap : ℕ) (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :
    b.params (frozenNormalize cap s) c = b.params s c := by
  have hf := frozenNormalize_fields cap s
  unfold FrozenBranch.params
  rw [hf.1, hf.2.1, hf.2.2.1]

private lemma frozenNormalize_leftFree (cap : ℕ) (s : FrozenState) (cols : ℕ) :
    (frozenNormalize cap s).leftFree cols = s.leftFree cols := by
  unfold FrozenState.leftFree
  rw [(frozenNormalize_fields cap s).2.2.2.2.1]

private lemma frozenNormalize_rightFree (cap : ℕ) (s : FrozenState) (cols : ℕ)
    (htot : s.total ≤ cap) :
    (frozenNormalize cap s).rightFree cols = s.rightFree cols := by
  have hf := frozenNormalize_fields cap s
  unfold FrozenState.rightFree
  rw [hf.2.1, frozenNormalize_total cap s htot, hf.2.2.2.2.2.2.1]

private lemma frozenBranches_set60_addTele_zero {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c) (ha : b.addTele = 0) (h6 : b.set60 = true) :
    s.prev = .st2 ∧ c = .st2 ∧ s.atR.val = 1 ∧ b.budget = .three := by
  unfold frozenBranches at hb; dsimp only at hb
  by_cases hc0 : c = .st0
  · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb; subst hb; cases h6
  simp only [hc0, ↓reduceIte] at hb
  by_cases hc3 : c = .st3
  · simp only [hc3, ↓reduceIte] at hb
    have hepos : 1 ≤ (frozenEntry s k .st3).add := by unfold frozenEntry; simp
    split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    · rcases hb with rfl | rfl <;> dsimp only at ha <;> omega
    · subst hb; dsimp only at ha; omega
  simp only [hc3, ↓reduceIte] at hb
  by_cases hp3 : s.prev = .st3
  · simp only [hp3, ↓reduceIte] at hb
    split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    · rcases hb with rfl | rfl <;> cases h6
    · subst hb; cases h6
  simp only [hp3, ↓reduceIte] at hb
  by_cases h22 : s.prev = .st2 ∧ c = .st2
  · simp only [h22.1, h22.2, and_self, ↓reduceIte] at hb
    by_cases he0 : (frozenEntry s k .st2).add = 0
    · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · cases h6
      · cases h6
      · dsimp only at ha
        have hat : s.atR.val = 1 := by
          by_contra hne
          simp [hne] at ha
        exact ⟨h22.1, h22.2, hat, rfl⟩
    · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb; cases h6
  simp only [h22, ↓reduceIte] at hb
  by_cases h1r2 : s.prev = .st1R ∧ c = .st2
  · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb
    split_ifs at hb
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> cases h6
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; cases h6
    · simp only [List.mem_singleton] at hb; subst hb; cases h6
  simp only [h1r2, ↓reduceIte] at hb
  by_cases h21l : s.prev = .st2 ∧ c = .st1L
  · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> cases h6
  simp only [h21l, ↓reduceIte] at hb
  split_ifs at hb <;> simp only [List.mem_singleton] at hb <;> subst hb <;> cases h6

private lemma v10_exact_transition_of_total (hS : CleanStrip C r) {cap n : ℕ}
    (hend : n + 4 ≤ intLen C r)
    (hs : (v10RawState C r n).total ≤ cap)
    (hn : (v10RawState C r (n + 1)).total ≤ cap)
    (hguard : (v10RawState C r n).rClosed + (v10RawState C r n).rTele = cap →
      (v10RawBranch C r n).addTele = 0 → (v10RawBranch C r n).set60 = false) :
    (v10RawBranch C r n, v10ExactState C r cap (n + 1)) ∈
      frozenTransitions cap (v10ExactState C r cap n) (n + 2) (v10ColState C r (n + 2)) := by
  have hb := (v10RawBranch_spec hS hend).1
  have hcompat := v10RawState_compatible hS hend
  have hnext : (frozenAdvance (v10RawState C r n) (n + 2) (v10ColState C r (n + 2))
      (v10RawBranch C r n)).total ≤ cap := hn
  have hn' := frozenNormalize_advance_budget hs hnext hguard
  have he := frozenNormalize_advance hs hnext hguard
  unfold frozenTransitions v10ExactState
  rw [frozenNormalize_compatible, hcompat]
  simp only [ite_true]
  apply List.mem_map.mpr
  refine ⟨v10RawBranch C r n, List.mem_filter.mpr ⟨?_, decide_eq_true hn'⟩, ?_⟩
  · rwa [frozenNormalize_branches cap _ _ _ hs]
  · exact congrArg (Prod.mk (v10RawBranch C r n)) he

private lemma v10_effective_transition_of_total (hS : CleanStrip C r) {cap n : ℕ}
    (hend : n + 4 ≤ intLen C r)
    (hs : (v10RawState C r n).total ≤ cap)
    (hn : (v10RawState C r (n + 1)).total ≤ cap)
    (hguard : (v10RawState C r n).rClosed + (v10RawState C r n).rTele = cap →
      (v10RawBranch C r n).addTele = 0 → (v10RawBranch C r n).set60 = false) :
    (v10RawBranch C r n, v10EffectiveState C r cap (n + 1)) ∈
      frozenTransitions cap (v10EffectiveState C r cap n) (n + 2) (v10ColState C r (n + 2)) := by
  have hh := v10_exact_transition_of_total hS hend hs hn hguard
  rw [v10_effective_state_eq, v10_effective_state_eq]
  cases n with
  | zero =>
    have hinit : v10ExactState C r cap 0 = frozenInit (v10ColState C r 1) :=
      frozenNormalize_init cap _ hs
    rw [hinit] at hh ⊢
    simpa only [effectivePrefix_init] using effectivePrefix_initial_transition hh
  | succ i =>
    cases i with
    | zero => exact effectivePrefix_memory_transition hh
    | succ i => exact hh

private lemma v10_effective_init_eq {cap : ℕ}
    (h0 : (v10RawState C r 0).total ≤ cap) :
    v10EffectiveState C r cap 0 = frozenInit (effectiveFirst (v10ColState C r 1)) := by
  rw [v10_effective_state_eq]
  change effectivePrefix 0 (frozenNormalize cap (frozenInit (v10ColState C r 1))) = _
  rw [frozenNormalize_init cap _ h0, effectivePrefix_init]

private lemma effectiveFirst_ne_st1L (c : V10ColState) : effectiveFirst c ≠ .st1L := by
  cases c <;> decide

private lemma effectiveFirst_ne_st3 {c : V10ColState} (h : c ≠ .st3) : effectiveFirst c ≠ .st3 := by
  cases c <;> simp_all [effectiveFirst]

private lemma effectiveLast_ne_st3 {c : V10ColState} (h : c ≠ .st3) : effectiveLast c ≠ .st3 := by
  cases c <;> simp_all [effectiveLast]

private lemma effectiveFirst_st2_iff (c : V10ColState) : effectiveFirst c = .st2 ↔ c = .st2 := by
  cases c <;> decide

private lemma effectiveLast_st2_iff (c : V10ColState) : effectiveLast c = .st2 ↔ c = .st2 := by
  cases c <;> decide

private lemma frozenFinishBranch_fields (s : FrozenState) (b : FrozenBranch) :
    (frozenFinishBranch s b).addTele = b.addTele ∧
    (frozenFinishBranch s b).set60 = b.set60 ∧
    (frozenFinishBranch s b).age = b.age ∧
    (frozenFinishBranch s b).busy = b.busy := by
  unfold frozenFinishBranch; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private lemma frozenFinishBranch_of_ne_st1L {s s' : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c) (hc : c ≠ .st1L) :
    frozenFinishBranch s' b = b := by
  unfold frozenFinishBranch
  by_cases hu : b.uR = true
  · exfalso; exact hc (frozenBranch_left_star hb hu).2
  · simp [hu]

private lemma effectivePrefix_fields (n : ℕ) (s : FrozenState) :
    (effectivePrefix n s).rClosed = s.rClosed ∧
    (effectivePrefix n s).rTele = s.rTele ∧
    (effectivePrefix n s).has60 = s.has60 ∧
    (effectivePrefix n s).leftBusy = s.leftBusy ∧
    (effectivePrefix n s).inOneX = s.inOneX ∧
    (effectivePrefix n s).age = s.age ∧
    (effectivePrefix n s).atR = s.atR ∧
    (effectivePrefix n s).merged = s.merged := by
  cases n with
  | zero => simp [effectivePrefix]
  | succ m => cases m <;> simp [effectivePrefix]

private lemma effectivePrefix_prev_st2_iff (n : ℕ) (s : FrozenState) :
    (effectivePrefix n s).prev = .st2 ↔ s.prev = .st2 := by
  cases n with
  | zero => simp [effectivePrefix, effectiveFirst_st2_iff]
  | succ m => cases m <;> simp [effectivePrefix]

private lemma v10_effective_state_fields (cap n : ℕ) :
    (v10EffectiveState C r cap n).leftBusy = (v10RawState C r n).leftBusy ∧
    (v10EffectiveState C r cap n).inOneX = (v10RawState C r n).inOneX ∧
    (v10EffectiveState C r cap n).age = (v10RawState C r n).age ∧
    (v10EffectiveState C r cap n).atR = (v10RawState C r n).atR ∧
    (v10EffectiveState C r cap n).merged = (v10RawState C r n).merged ∧
    ((v10EffectiveState C r cap n).prev = .st2 ↔ (v10RawState C r n).prev = .st2) := by
  unfold v10EffectiveState v10EffectiveRawState
  have hn := frozenNormalize_fields cap (effectivePrefix n (v10RawState C r n))
  have hp := effectivePrefix_fields n (v10RawState C r n)
  exact ⟨hn.2.2.2.2.1.trans hp.2.2.2.1, hn.2.2.2.2.2.1.trans hp.2.2.2.2.1,
    hn.2.2.2.2.2.2.1.trans hp.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.trans hp.2.2.2.2.2.2.1,
    hn.2.2.1.trans hp.2.2.2.2.2.2.2, by rw [hn.2.1, effectivePrefix_prev_st2_iff]⟩

private lemma v10_effective_state_total {cap n : ℕ} (htot : (v10RawState C r n).total ≤ cap) :
    (v10EffectiveState C r cap n).total = (v10RawState C r n).total := by
  unfold v10EffectiveState
  rw [frozenNormalize_total cap _ (by rw [v10_effective_raw_total]; exact htot), v10_effective_raw_total]

private lemma v10_effective_state_flanks {cap n cols : ℕ} (htot : (v10RawState C r n).total ≤ cap) :
    (v10EffectiveState C r cap n).leftFree cols = (v10RawState C r n).leftFree cols ∧
    (v10EffectiveState C r cap n).rightFree cols = (v10RawState C r n).rightFree cols := by
  have hf := v10_effective_state_fields (C := C) (r := r) cap n
  have ht := v10_effective_state_total (C := C) (r := r) htot
  constructor
  · unfold FrozenState.leftFree; rw [hf.1]
  · unfold FrozenState.rightFree; rw [decide_eq_decide.mpr hf.2.2.2.2.2, ht, hf.2.2.1]

private lemma finish_last_state_props {cap k : ℕ} {s : FrozenState} {c : V10ColState}
    {b : FrozenBranch} (htr : (b, frozenNormalize cap (frozenAdvance s (k + 2) c b)) ∈
      frozenTransitions cap s (k + 2) c) :
    let fS := frozenNormalize cap (frozenAdvance s (k + 2) (effectiveLast c) (frozenFinishBranch s b))
    let s' := frozenNormalize cap (frozenAdvance s (k + 2) c b)
    (frozenFinishBranch s b, fS) ∈ frozenTransitions cap s (k + 2) (effectiveLast c) ∧
    fS.total = s'.total ∧
    fS.leftBusy = s'.leftBusy ∧
    fS.age = s'.age ∧
    (fS.prev = .st2 ↔ s'.prev = .st2) ∧
    (fS.prevPrev = s'.prevPrev) ∧
    (fS.prev = .st2 → fS.merged = s'.merged) := by
  have htr1 := effectiveLast_transition htr
  have htr2 := frozenFinishBranch_transition htr1
  have htot1 : (frozenAdvance s (k + 2) c b).total ≤ cap := by
    unfold frozenTransitions at htr; split_ifs at htr
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
      obtain ⟨b0, ⟨_, hb0⟩, hp⟩ := htr
      have := (Prod.mk.inj hp).1; subst this; exact hb0
    · simp at htr
  have htot2 : (frozenAdvance s (k + 2) (effectiveLast c) (frozenFinishBranch s b)).total ≤ cap := by
    rw [frozenFinishBranch_total, effectiveLast_advance_total]; exact htot1
  have hff := frozenFinishBranch_fields s b
  have hnf1 := frozenNormalize_fields cap (frozenAdvance s (k + 2) (effectiveLast c) (frozenFinishBranch s b))
  have hnf2 := frozenNormalize_fields cap (frozenAdvance s (k + 2) c b)
  refine ⟨htr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frozenNormalize_total cap _ htot2, frozenNormalize_total cap _ htot1,
      frozenFinishBranch_total, effectiveLast_advance_total]
  · rw [hnf1.2.2.2.2.1, hnf2.2.2.2.2.1]; simp [frozenAdvance, hff.2.2.2]
  · rw [hnf1.2.2.2.2.2.2.1, hnf2.2.2.2.2.2.2.1]; simp [frozenAdvance, hff.2.2.1]
  · rw [hnf1.2.1, hnf2.2.1]; simp [frozenAdvance, effectiveLast_st2_iff]
  · rw [hnf1.1, hnf2.1]; rfl
  · intro hp2
    rw [hnf1.2.1] at hp2; simp only [frozenAdvance, effectiveLast_st2_iff] at hp2
    have hbmem : b ∈ frozenBranches s (k + 2) c := by
      unfold frozenTransitions at htr; split_ifs at htr
      · simp only [List.mem_map, List.mem_filter] at htr
        obtain ⟨b0, ⟨hbm, _⟩, hp⟩ := htr
        have := (Prod.mk.inj hp).1; subst this; exact hbm
      · simp at htr
    have hc_st2 : c = .st2 := hp2
    have hfb := frozenFinishBranch_of_ne_st1L (s' := s) hbmem (by rw [hc_st2]; decide)
    rw [hnf1.2.2.1, hnf2.2.2.1, hfb]; rfl

/-! ### Sub-strip normalized trace lemmas (`SubStripCtx`) -/

private lemma subRawState_compatible {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {n : ℕ} (hn : n + 1 < sz) :
    frozenCompatible (ctx.subRawState n) (ctx.subColState (n + 1)) = true := by
  have hms := ctx.sub_merged_iff_states hsmall hn
  have hprev := ctx.subRawState_prev n
  unfold frozenCompatible
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h1l : ctx.subColState (n + 1) = .st1L
    · right
      rcases (hms.1 (hms.2.2 h1l)).1 with h | h <;> simp [hprev, h, V10ColState.hasR]
    · exact Or.inl h1l
  · by_cases h1r : (ctx.subRawState n).prev = .st1R
    · right
      rcases (hms.1 (hms.2.1 (hprev.symm.trans h1r))).2 with h | h <;> simp [h, V10ColState.hasL]
    · exact Or.inl h1r
  · by_cases hrq : (ctx.subRawState n).reqNext = true
    · right
      have h2 := (ctx.subRawState_reqNext hsmall (by omega : n < sz) hrq).2
      simp [h2, frozenMulti]
    · left; cases h : (ctx.subRawState n).reqNext <;> simp_all

private noncomputable def subNormState {off sz : ℕ} (ctx : SubStripCtx C r off sz) (cap n : ℕ) :
    FrozenState :=
  frozenNormalize cap (ctx.subRawState n)

private lemma subNormState_init {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (cap : ℕ) :
    subNormState ctx cap 0 = frozenInit (ctx.subColState 0) := by
  have hne3 := ctx.sub_colState_ne_st3 hsmall 0
  have h0 : (ctx.subRawState 0).total ≤ cap := by
    have : (ctx.subRawState 0).total = 0 := by
      cases hc : ctx.subColState 0 <;> simp_all [SubStripCtx.subRawState, frozenInit,
        FrozenState.total, runDefect, V10ColState.is3]
    omega
  exact frozenNormalize_init cap _ h0

private lemma subNormState_transition {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {cap n : ℕ} (hn : n + 1 < sz)
    (htot : (ctx.subRawState (n + 1)).total ≤ cap) :
    (ctx.subRawBranch n, subNormState ctx cap (n + 1)) ∈
      frozenTransitions cap (subNormState ctx cap n) (n + 2) (ctx.subColState (n + 1)) := by
  have hs : (ctx.subRawState n).total ≤ cap :=
    (ctx.subRawState_total_mono hsmall (Nat.le_succ n) hn).trans htot
  have hspec := ctx.subRawBranch_spec hsmall hn
  have hguard : (ctx.subRawState n).rClosed + (ctx.subRawState n).rTele = cap →
      (ctx.subRawBranch n).addTele = 0 → (ctx.subRawBranch n).set60 = false :=
    fun _ _ => hspec.2.2
  have hnext : (frozenAdvance (ctx.subRawState n) (n + 2) (ctx.subColState (n + 1))
      (ctx.subRawBranch n)).total ≤ cap := htot
  have hn' := frozenNormalize_advance_budget hs hnext hguard
  have he := frozenNormalize_advance hs hnext hguard
  unfold frozenTransitions subNormState
  rw [frozenNormalize_compatible, subRawState_compatible ctx hsmall hn]
  simp only [ite_true]
  apply List.mem_map.mpr
  refine ⟨ctx.subRawBranch n, List.mem_filter.mpr ⟨?_, decide_eq_true hn'⟩, ?_⟩
  · rw [frozenNormalize_branches cap _ _ _ hs]; exact hspec.1
  · exact congrArg (Prod.mk (ctx.subRawBranch n)) he

private lemma subNormState_cap0_eq {off sz : ℕ} (ctx : SubStripCtx C r off sz) {n : ℕ}
    (htot : (ctx.subRawState n).total = 0) :
    subNormState ctx 0 n = ctx.subRawState n := by
  unfold subNormState frozenNormalize
  have hrc : (ctx.subRawState n).rClosed = 0 := by unfold FrozenState.total at htot; omega
  have hrt : (ctx.subRawState n).rTele = 0 := by
    unfold FrozenState.total runDefect at htot; omega
  have hh6 : (ctx.subRawState n).has60 = false := by
    unfold FrozenState.total runDefect at htot
    cases h : (ctx.subRawState n).has60 <;> simp_all
  rcases hs : ctx.subRawState n with ⟨a1, a2, a3, a4, rc, rt, h6, a8, a9, a10, a11⟩
  rw [hs] at hrc hrt hh6; dsimp only at hrc hrt hh6; subst hrc hrt hh6
  rfl

private lemma sub_colState_zero_ne_st1L {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsz : 1 ≤ sz) : ctx.subColState 0 ≠ .st1L := by
  intro h
  have := ((ctx.sub_colState_st1L_iff (by omega : 0 < sz)).mp h).2.1
  omega

private lemma sub_colState_last_ne_st1R {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsz : 1 ≤ sz) : ctx.subColState (sz - 1) ≠ .st1R := by
  intro h
  have := ((ctx.sub_colState_st1R_iff (by omega : sz - 1 < sz)).mp h).2.2.1
  omega

private lemma subRawState_cap0_inv {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {n : ℕ} (hn : n < sz)
    (htot : (ctx.subRawState n).total = 0) :
    (ctx.subRawState n).rClosed = 0 ∧ (ctx.subRawState n).rTele = 0 ∧
    (ctx.subRawState n).has60 = false ∧ (ctx.subRawState n).age = 0 ∧
    (ctx.subRawState n).atR = 0 := by
  induction n with
  | zero =>
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    cases hc : ctx.subColState 0 <;>
      simp_all [SubStripCtx.subRawState, frozenInit, V10ColState.is3]
  | succ k ih =>
    have hk0 : (ctx.subRawState k).total = 0 := by
      have := ctx.subRawState_total_mono hsmall (show k ≤ k + 1 by omega) hn; omega
    have hinv := ih (by omega) hk0
    have htr := subNormState_transition ctx hsmall hn (by omega : (ctx.subRawState (k + 1)).total ≤ 0)
    rw [subNormState_cap0_eq ctx hk0, subNormState_cap0_eq ctx htot] at htr
    have hinv' := frozenTransitions0_inv ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩ htr
    exact ⟨hinv'.1, hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1, Fin.ext hinv'.2.2.2.2⟩

private lemma subNormState_cap1_inv {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {n : ℕ} (hn : n < sz) :
    (subNormState ctx 1 n).rClosed ≤ 1 ∧ (subNormState ctx 1 n).rTele = 0 ∧
    (subNormState ctx 1 n).has60 = false ∧ -1 ≤ (subNormState ctx 1 n).age := by
  have hle := ctx.sub_raw_total_le_one hsmall hn
  have hage := ctx.subRawState_age_lower hsmall hn
  have h60 := ctx.subRawState_has60_false hsmall hn
  have hage_eq : (subNormState ctx 1 n).age = (ctx.subRawState n).age :=
    (frozenNormalize_fields 1 _).2.2.2.2.2.2.1
  unfold subNormState frozenNormalize
  have hrc_rt : (ctx.subRawState n).rClosed + (ctx.subRawState n).rTele ≤ 1 := by
    unfold FrozenState.total runDefect at hle; simp [h60] at hle; omega
  have hrt_lt : ¬ (2 ≤ (ctx.subRawState n).rTele) := by omega
  simp only [hrt_lt, ↓reduceIte]
  by_cases h1 : (ctx.subRawState n).rClosed + (ctx.subRawState n).rTele = 1
  · simp [h1, hage]
  · simp [h60, show (ctx.subRawState n).rClosed = 0 by omega,
      show (ctx.subRawState n).rTele = 0 by omega, hage]

private lemma sub_pinR_last_transition {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 2 ≤ sz)
    (htot : (ctx.subRawState (sz - 1)).total = 0) :
    let cLast := subEffCol ctx false true (sz - 1)
    let sLast := frozenNormalize 0 (frozenAdvance (ctx.subRawState (sz - 2)) sz cLast (ctx.subRawBranch (sz - 2)))
    (ctx.subRawBranch (sz - 2), sLast) ∈
      frozenTransitions 0 (ctx.subRawState (sz - 2)) sz cLast ∧
    sLast.prevPrev = (ctx.subRawState (sz - 1)).prevPrev ∧
    sLast.prev = cLast ∧
    sLast.merged = (ctx.subRawState (sz - 1)).merged ∧
    sLast.leftBusy = (ctx.subRawState (sz - 1)).leftBusy ∧
    sLast.rClosed = 0 ∧ sLast.rTele = 0 ∧ sLast.has60 = false ∧ sLast.age = 0 ∧ sLast.atR.val = 0 := by
  have hk_lt : sz - 2 + 1 < sz := by omega
  have htr0 := subNormState_transition ctx hsmall hk_lt (by rw [show sz - 2 + 1 = sz - 1 by omega]; omega : (ctx.subRawState (sz - 2 + 1)).total ≤ 0)
  have hk0 : (ctx.subRawState (sz - 2)).total = 0 := by
    have := ctx.subRawState_total_mono hsmall (show sz - 2 ≤ sz - 1 by omega) (by omega); omega
  have hsz_eq : sz - 2 + 2 = sz := by omega
  have hsz1_eq : sz - 2 + 1 = sz - 1 := by omega
  rw [hsz1_eq, hsz_eq, subNormState_cap0_eq ctx hk0, subNormState_cap0_eq ctx htot] at htr0
  have hne1R := sub_colState_last_ne_st1R ctx (by omega)
  have hcLast_eff : effectiveLast (subEffCol ctx false true (sz - 1)) = ctx.subColState (sz - 1) := by
    unfold subEffCol
    simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte, show sz - 1 + 1 = sz by omega,
      true_and]
    cases hc : ctx.subColState (sz - 1) <;> simp_all [effectiveLast]
  have htr_eff : (ctx.subRawBranch (sz - 2),
      frozenNormalize 0 (frozenAdvance (ctx.subRawState (sz - 2)) sz (subEffCol ctx false true (sz - 1))
        (ctx.subRawBranch (sz - 2)))) ∈
      frozenTransitions 0 (ctx.subRawState (sz - 2)) sz (subEffCol ctx false true (sz - 1)) := by
    unfold frozenTransitions at htr0 ⊢
    rw [← effectiveLast_compatible, hcLast_eff]
    split_ifs at htr0 ⊢ with hcomp
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr0 ⊢
      obtain ⟨b0, ⟨hb0, hbud0⟩, hp⟩ := htr0
      have hb_eq := (Prod.mk.inj hp).1; subst hb_eq
      refine ⟨ctx.subRawBranch (sz - 2), ⟨?_, ?_⟩, rfl⟩
      · rw [← effectiveLast_branches, hcLast_eff]; exact hb0
      · rw [← effectiveLast_advance_total, hcLast_eff]; exact hbud0
    · simp at htr0
  have hinv0 := subRawState_cap0_inv ctx hsmall (by omega : sz - 2 < sz) hk0
  have hinv_s := frozenTransitions0_inv
    ⟨hinv0.1, hinv0.2.1, hinv0.2.2.1, hinv0.2.2.2.1, by simp [hinv0.2.2.2.2]⟩ htr_eff
  have hnf := frozenNormalize_fields 0 (frozenAdvance (ctx.subRawState (sz - 2)) sz (subEffCol ctx false true (sz - 1)) (ctx.subRawBranch (sz - 2)))
  have hs1_eq : ctx.subRawState (sz - 1) =
      frozenAdvance (ctx.subRawState (sz - 2)) sz (ctx.subColState (sz - 1)) (ctx.subRawBranch (sz - 2)) := by
    have : sz - 1 = (sz - 2) + 1 := by omega
    conv_lhs => rw [this]
    change frozenAdvance (ctx.subRawState (sz - 2)) (sz - 2 + 2) (ctx.subColState (sz - 2 + 1)) (ctx.subRawBranch (sz - 2)) = _
    rw [hsz1_eq, hsz_eq]
  refine ⟨htr_eff, ?_, ?_, ?_, ?_, hinv_s.1, hinv_s.2.1, hinv_s.2.2.1, hinv_s.2.2.2.1, hinv_s.2.2.2.2⟩
  · rw [hnf.1, hs1_eq]; rfl
  · rw [hnf.2.1]; rfl
  · rw [hnf.2.2.1, hs1_eq]; rfl
  · rw [hnf.2.2.2.2.1, hs1_eq]; rfl

private lemma sub_pinL_init_eq {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) :
    subEffRawState ctx true 0 = frozenInit (subEffCol ctx true false 0) := by
  unfold subEffRawState SubStripCtx.subRawState subEffCol
  have hne3 := ctx.sub_colState_ne_st3 hsmall 0
  cases hc : ctx.subColState 0 <;> simp_all [frozenInit, V10ColState.is3]

private lemma sub_pinL_transition_cap0 {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk : k + 1 < sz)
    (htot : (ctx.subRawState (sz - 1)).total = 0) :
    (ctx.subRawBranch k, subEffRawState ctx true (k + 1)) ∈
      frozenTransitions 0 (subEffRawState ctx true k) (k + 2) (ctx.subColState (k + 1)) := by
  have hk0 : (ctx.subRawState k).total = 0 := by
    have := ctx.subRawState_total_mono hsmall (show k ≤ sz - 1 by omega) (by omega); omega
  have hk1 : (ctx.subRawState (k + 1)).total = 0 := by
    have := ctx.subRawState_total_mono hsmall (show k + 1 ≤ sz - 1 by omega) (by omega); omega
  have htr := subNormState_transition ctx hsmall hk (by omega : (ctx.subRawState (k + 1)).total ≤ 0)
  rw [subNormState_cap0_eq ctx hk0, subNormState_cap0_eq ctx hk1] at htr
  cases k with
  | zero =>
    by_cases hx : ctx.subColState 0 = .st1X
    · have h0 : ctx.subRawState 0 = frozenInit .st1X := by simp [SubStripCtx.subRawState, hx]
      have he0 : subEffRawState ctx true 0 = frozenInit .st1L := by
        rw [sub_pinL_init_eq ctx hsmall]; simp [subEffCol, hx]
      have hcomp_eq : frozenCompatible (frozenInit .st1L) (ctx.subColState 1) =
          frozenCompatible (frozenInit .st1X) (ctx.subColState 1) := by
        cases ctx.subColState 1 <;> decide
      have hbr_eq : frozenBranches (frozenInit .st1L) 2 (ctx.subColState 1) =
          frozenBranches (frozenInit .st1X) 2 (ctx.subColState 1) := by
        cases ctx.subColState 1 <;> rfl
      have hadv : ∀ b, frozenAdvance (frozenInit .st1L) 2 (ctx.subColState 1) b =
          { frozenAdvance (frozenInit .st1X) 2 (ctx.subColState 1) b with prevPrev := .st1L } := by
        intro b; cases ctx.subColState 1 <;> rfl
      rw [he0]
      rw [h0] at htr
      unfold frozenTransitions at htr ⊢
      rw [hcomp_eq, hbr_eq]
      split_ifs at htr ⊢ with hcomp
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr ⊢
        obtain ⟨b0, ⟨hb0, hbud0⟩, hp⟩ := htr
        obtain ⟨rfl, hs1⟩ := Prod.mk.inj hp
        refine ⟨ctx.subRawBranch 0, ⟨hb0, by rw [hadv]; exact hbud0⟩, Prod.mk.injEq .. |>.mpr ⟨rfl, ?_⟩⟩
        rw [hadv]
        have hnorm_pp : ∀ (u : FrozenState),
            frozenNormalize 0 { u with prevPrev := .st1L } = { frozenNormalize 0 u with prevPrev := .st1L } := by
          intro u; unfold frozenNormalize; dsimp only; split_ifs <;> rfl
        rw [hnorm_pp, hs1]
        simp [subEffRawState, subEffCol, hx]
      · simp at htr
    · have hc0 : subEffCol ctx true false 0 = ctx.subColState 0 := by
        unfold subEffCol; simp [hx]
      have he0 : subEffRawState ctx true 0 = ctx.subRawState 0 := by
        have hp0 := ctx.subRawState_prev 0
        unfold subEffRawState; simp only [hc0]
        rcases hs0 : ctx.subRawState 0 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
        rw [hs0] at hp0; dsimp only at hp0; rw [hp0]
      have he1 : subEffRawState ctx true 1 = ctx.subRawState 1 := by
        have hpp1 := ctx.subRawState_prevPrev 0
        unfold subEffRawState; simp only [hc0]
        rcases hs1 : ctx.subRawState 1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
        rw [hs1] at hpp1; dsimp only at hpp1; rw [hpp1]
      rw [he0, he1]; exact htr
  | succ m =>
    cases m with
    | zero =>
      by_cases hx : ctx.subColState 0 = .st1X
      · have hpp1 : (ctx.subRawState 1).prevPrev = .st1X := by
          rw [ctx.subRawState_prevPrev 0, hx]
        have hcomp_eq : frozenCompatible (subEffRawState ctx true 1) (ctx.subColState 2) =
            frozenCompatible (ctx.subRawState 1) (ctx.subColState 2) := rfl
        have hbr_eq : frozenBranches (subEffRawState ctx true 1) 3 (ctx.subColState 2) =
            frozenBranches (ctx.subRawState 1) 3 (ctx.subColState 2) := by
          have he_eq : frozenEntry (subEffRawState ctx true 1) 3 (ctx.subColState 2) =
              frozenEntry (ctx.subRawState 1) 3 (ctx.subColState 2) := by
            have hsub1 : subEffRawState ctx true 1 = { ctx.subRawState 1 with prevPrev := .st1L } := by
              unfold subEffRawState subEffCol; simp [hx]
            rw [hsub1]; unfold frozenEntry; simp [hpp1, reduceCtorEq, FrozenState.ageStep, FrozenState.total]
          unfold frozenBranches; dsimp only; rw [he_eq]
          have hsub1 : subEffRawState ctx true 1 = { ctx.subRawState 1 with prevPrev := .st1L } := by
            unfold subEffRawState subEffCol; simp [hx]
          rw [hsub1]; simp [hpp1, reduceCtorEq]
        have hadv_eq : ∀ b, frozenAdvance (subEffRawState ctx true 1) 3 (ctx.subColState 2) b =
            frozenAdvance (ctx.subRawState 1) 3 (ctx.subColState 2) b := fun b => rfl
        change (ctx.subRawBranch 1, ctx.subRawState 2) ∈
          frozenTransitions 0 (subEffRawState ctx true 1) 3 (ctx.subColState 2)
        unfold frozenTransitions at htr ⊢
        rw [hcomp_eq, hbr_eq]
        simp only [hadv_eq]
        exact htr
      · have hc0 : subEffCol ctx true false 0 = ctx.subColState 0 := by
          unfold subEffCol; simp [hx]
        have he1 : subEffRawState ctx true 1 = ctx.subRawState 1 := by
          have hpp1 := ctx.subRawState_prevPrev 0
          unfold subEffRawState; simp only [hc0]
          rcases hs1 : ctx.subRawState 1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
          rw [hs1] at hpp1; dsimp only at hpp1; rw [hpp1]
        rw [he1]; exact htr
    | succ k' => exact htr

end SharedHelpers

/-! ## Section 2: Witness-Free `ch2B` Pre-`.st3` `2!!` 1-Hop Bridge -/

section Ch2BTwoBangBridge

private def vecShift (off : Nat) : Vec → Vec
  | .e => .e
  | .c s v tl => .c s (v + off) (vecShift off tl)

private lemma decodeVec_vecShift (off : Nat) (u : Vec) :
    decodeVec 0 (vecShift off u) = decodeVec off u := by
  induction u with
  | e => rfl
  | c s v tl ih =>
    simp only [vecShift, decodeVec, ih, Nat.cast_add, Nat.cast_zero, add_zero]

private lemma vecHasGe_self (s : State10) (v : Nat) (u : Vec) :
    vecHasGe s v (.c s v u) = true := by
  unfold vecHasGe
  have hb : ∀ x : Bool, bEq x x = true := by intro x; cases x <;> rfl
  have hs : st10Eq s s = true := by
    rcases s with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    simp [st10Eq, bAnd, hb]
  have hv : Nat.ble v v = true := Nat.ble_eq.mpr le_rfl
  simp [hs, hv]

private lemma vecHasGe_cons_of_true {s : State10} {v : Nat} {s0 : State10} {v0 : Nat} {u : Vec}
    (h : vecHasGe s v u = true) :
    vecHasGe s v (.c s0 v0 u) = true := by
  unfold vecHasGe
  cases h1 : st10Eq s0 s <;> cases h2 : Nat.ble v v0 <;> simp [h]

private lemma vecLeBool_cons_right {w u : Vec} {s0 : State10} {v0 : Nat}
    (h : vecLeBool w u = true) :
    vecLeBool w (.c s0 v0 u) = true := by
  induction w with
  | e => rfl
  | c s v tl ih =>
    unfold vecLeBool at h ⊢
    cases hg : vecHasGe s v u with
    | false => rw [hg] at h; cases h
    | true =>
      rw [hg] at h
      rw [vecHasGe_cons_of_true hg]
      exact ih h

private lemma vecLeBool_refl (u : Vec) : vecLeBool u u = true := by
  induction u with
  | e => rfl
  | c s v tl ih =>
    unfold vecLeBool
    rw [vecHasGe_self]
    exact vecLeBool_cons_right ih

private def poolRefAnyVecLe (vecs : T16 Vec) (out : Vec) : PoolRef → Bool
  | .e => false
  | .c vid off tl =>
    if vecLeBool (vecShift off (vecs.get vid)) out then true
    else poolRefAnyVecLe vecs out tl

private lemma poolRefAnyVecLe_sound {vecs : T16 Vec} {out : Vec} {p : RunColParams} {u : Vec}
    {dstRef : PoolRef} (hout : out = stepVecNat p u .e)
    (h : poolRefAnyVecLe vecs out dstRef = true) :
    (decodePoolRef vecs dstRef).any (fun w => DPPeriodicity.DP10.leShiftBool 0 w (stepColP p (decodeVec 0 u))) = true := by
  subst hout
  induction dstRef with
  | e => simp [poolRefAnyVecLe] at h
  | c vid off tl ih =>
    unfold poolRefAnyVecLe at h
    unfold decodePoolRef
    rw [List.any_cons, Bool.or_eq_true]
    by_cases hle : vecLeBool (vecShift off (vecs.get vid)) (stepVecNat p u .e) = true
    · left
      have hs := vecLeBool_stepVecNat_sound hle
      rwa [decodeVec_vecShift] at hs
    · simp [hle] at h
      exact Or.inr (ih h)

private def decodePoolRefStep1 (vecs : T16 Vec) (r1 : RunColParams) : PoolRef → List DP10
  | .e => []
  | .c vid off tl =>
    decodeVec 0 (stepVecNat r1 (vecShift off (vecs.get vid)) .e) :: decodePoolRefStep1 vecs r1 tl

private def poolRefAllStep2 (vecs : T16 Vec) (r1 r2 : RunColParams) (dstRef : PoolRef) : PoolRef → Bool
  | .e => true
  | .c vid off tl =>
    let m := stepVecNat r1 (vecShift off (vecs.get vid)) .e
    let out := stepVecNat r2 m .e
    if poolRefAnyVecLe vecs out dstRef then poolRefAllStep2 vecs r1 r2 dstRef tl
    else false

private lemma poolRefStep1_edge1_sound (vecs : T16 Vec) (r1 : RunColParams) (srcRef : PoolRef) :
    (decodePoolRef vecs srcRef).all (fun d =>
      (decodePoolRefStep1 vecs r1 srcRef).any fun w => DPPeriodicity.DP10.leShiftBool 0 w (stepColP r1 d)) = true := by
  induction srcRef with
  | e => rfl
  | c vid off tl ih =>
    unfold decodePoolRef decodePoolRefStep1
    rw [List.all_cons, Bool.and_eq_true]
    constructor
    · rw [List.any_cons, Bool.or_eq_true]; left
      have hs := vecLeBool_stepVecNat_sound (p := r1) (u := vecShift off (vecs.get vid))
        (w := stepVecNat r1 (vecShift off (vecs.get vid)) .e) (vecLeBool_refl _)
      rwa [decodeVec_vecShift] at hs
    · rw [List.all_eq_true] at ih ⊢
      intro d hd
      rw [List.any_cons, Bool.or_eq_true]
      exact Or.inr (ih d hd)

private lemma poolRefAllStep2_sound {vecs : T16 Vec} {r1 r2 : RunColParams}
    {dstRef srcRef : PoolRef}
    (h : poolRefAllStep2 vecs r1 r2 dstRef srcRef = true) :
    (decodePoolRefStep1 vecs r1 srcRef).all (fun d =>
      (decodePoolRef vecs dstRef).any fun w => DPPeriodicity.DP10.leShiftBool 0 w (stepColP r2 d)) = true := by
  induction srcRef with
  | e => rfl
  | c vid off tl ih =>
    unfold poolRefAllStep2 at h
    dsimp only at h
    cases ha : poolRefAnyVecLe vecs (stepVecNat r2 (stepVecNat r1 (vecShift off (vecs.get vid)) .e) .e) dstRef with
    | false => simp [ha] at h
    | true =>
      simp only [ha, ↓reduceIte] at h
      unfold decodePoolRefStep1
      rw [List.all_cons, Bool.and_eq_true]
      exact ⟨poolRefAnyVecLe_sound rfl ha, ih h⟩

private def checkCh2BTwoBangNode (cid : Nat) : Bool :=
  if ch2B_phOf.get cid != 0 then true
  else
    let lm := ch2B_lmOf.get cid
    let rm := ch2B_rmOf.get cid
    let lf := ch2B_lfOf.get cid
    let p1x := ch2B_p1xOf.get cid
    let s := ch2B_fsOf.get cid
    let metaOK := decide (lm ≤ 20) && decide (rm < 20) &&
      cap2CntInvBool s && decide (-1 ≤ s.age) && decide (s.age ≤ 2) &&
      Nat.beq (ch2B_rawCode 0 lm rm lf p1x s) (ch2B_codeOf.get cid)
    let stepOK :=
      if s.total != 0 then true
      else
        allCols5.all fun c =>
          (frozenTransitions 2 s (lm + 1) c).all fun bs1 =>
            if bs1.2.total ≤ 1 then true
            else
              (frozenTransitions 2 bs1.2 (lm + 2) .st3).all fun bs2 =>
                let lm' := lm + 1
                let lf_raw := decide (2 ≤ lm') && !bs1.2.leftBusy && decide (bs1.2.inOneX.val ≠ 1)
                let cid2 := ch2B_ctrlPost lm' 0 lf_raw false bs2.2
                decide (cid2 < ch2B_N) &&
                poolRefAllStep2 ch2B_vecs (bs1.1.params s c) (bs2.1.params bs1.2 .st3)
                  (ch2B_nodes.get cid2) (ch2B_nodes.get cid)
    metaOK && stepOK

private def checkRangePow2 (f : Nat → Bool) (lim : Nat) : Nat → Nat → Bool
  | start, 0 => if start < lim then f start else true
  | start, d + 1 =>
    match checkRangePow2 f lim start d with
    | true => checkRangePow2 f lim (start + (1 <<< d)) d
    | false => false

private lemma checkRangePow2_sound {f : Nat → Bool} {lim start d : Nat}
    (h : checkRangePow2 f lim start d = true) {i : Nat}
    (hlo : start ≤ i) (hhi : i < start + (1 <<< d)) (hlim : i < lim) :
    f i = true := by
  induction d generalizing start with
  | zero =>
    have heq : i = start := by simp at hhi; omega
    subst heq
    unfold checkRangePow2 at h
    simpa [hlim] using h
  | succ d ih =>
    unfold checkRangePow2 at h
    cases hl : checkRangePow2 f lim start d with
    | false => rw [hl] at h; cases h
    | true =>
      rw [hl] at h
      have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hmid : i < start + (1 <<< d)
      · exact ih hl hlo hmid
      · exact ih h (by omega) (by omega)

private theorem ch2B_2b_chk_0 : checkRangePow2 checkCh2BTwoBangNode 916 0 9 = true := Eq.refl true
private theorem ch2B_2b_chk_1 : checkRangePow2 checkCh2BTwoBangNode 916 512 9 = true := Eq.refl true
private theorem ch2B_2b_ph0_0 : checkRangePow2 (fun c => Nat.beq (ch2B_phOf.get c) 0) 916 0 10 = true := Eq.refl true
private theorem ch2B_2b_rest_0 :
    checkRangePow2 (fun c => decide (ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get c))
      ch2B_N 916 12 = true := Eq.refl true
private theorem ch2B_2b_rest_1 :
    checkRangePow2 (fun c => decide (ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get c))
      ch2B_N 5012 12 = true := Eq.refl true
private theorem ch2B_2b_rest_2 :
    checkRangePow2 (fun c => decide (ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get c))
      ch2B_N 9108 12 = true := Eq.refl true
private theorem ch2B_2b_rest_3 :
    checkRangePow2 (fun c => decide (ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get c))
      ch2B_N 13204 12 = true := Eq.refl true
private theorem ch2B_2b_rest_4 :
    checkRangePow2 (fun c => decide (ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get c))
      ch2B_N 17300 12 = true := Eq.refl true

private lemma ch2B_preCode_lt_ph1 (lm : Nat) (s : FrozenState) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) :
    ch2B_preCode lm s < ch2B_rawCode 1 0 0 false false (frozenInit .st0) := by
  have hsn_cnt : Cap2CntInv (ch2B_normPreState (min lm 20) s) := by
    unfold ch2B_normPreState; split_ifs
    · rcases hcnt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
    · rcases hcnt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
  set sn := ch2B_normPreState (min lm 20) s
  have h1 : colIdx6 sn.prevPrev < 6 := by cases sn.prevPrev <;> decide
  have h2 : colIdx6 sn.prev < 6 := by cases sn.prev <;> decide
  have h3 : cap2CntIdx sn < 6 := by
    unfold cap2CntIdx
    rcases hsn_cnt with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
  have h4 : sn.inOneX.val < 3 := sn.inOneX.isLt
  have h5 : sn.atR.val < 3 := sn.atR.isLt
  have h6 : (min sn.age 2 + 1).toNat < 4 := by
    have : -1 ≤ sn.age := by unfold sn ch2B_normPreState; split_ifs <;> simp [stripLB, capAge] <;> omega
    omega
  have h7 : min lm 20 < 21 := by omega
  unfold ch2B_preCode ch2B_rawCode
  change (((((((((((((0 * 21 + min lm 20) * 20 + 0) * 2 + 0) * 2 + 0) * 6 +
    colIdx6 sn.prevPrev) * 6 + colIdx6 sn.prev) * 2 + (if sn.merged then 1 else 0)) * 2 +
    (if sn.reqNext then 1 else 0)) * 6 + cap2CntIdx sn) * 2 + (if sn.leftBusy then 1 else 0)) * 3 +
    sn.inOneX.val) * 4 + (min sn.age 2 + 1).toNat) * 3 + sn.atR.val) <
    ch2B_rawCode 1 0 0 false false (frozenInit .st0)
  have hbm : (if sn.merged then 1 else 0) < 2 := by cases sn.merged <;> decide
  have hbr : (if sn.reqNext then 1 else 0) < 2 := by cases sn.reqNext <;> decide
  have hbl : (if sn.leftBusy then 1 else 0) < 2 := by cases sn.leftBusy <;> decide
  have hrhs : ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≥ 21 * 20 * 2 * 2 * 6 * 6 * 2 * 2 * 6 * 2 * 3 * 4 * 3 := by
    decide
  omega

private lemma colIdx6_inj_loc {a b : V10ColState} (h : colIdx6 a = colIdx6 b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [colIdx6] at h)

private lemma cap2CntIdx_lt6_loc {s : FrozenState} (hc : Cap2CntInv s) : cap2CntIdx s < 6 := by
  unfold cap2CntIdx
  rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [a, b, c]

private lemma cap2CntIdx_inj_loc {s1 s2 : FrozenState} (h1 : Cap2CntInv s1) (h2 : Cap2CntInv s2)
    (heq : cap2CntIdx s1 = cap2CntIdx s2) :
    s1.rClosed = s2.rClosed ∧ s1.rTele = s2.rTele ∧ s1.has60 = s2.has60 := by
  unfold cap2CntIdx at heq
  rcases h1 with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
  rcases h2 with ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ <;>
  simp [a1, b1, c1, a2, b2, c2] at heq ⊢

private lemma ch2B_rawCode_pre_inj {lm1 lm2 rm1 rm2 : Nat} {lf1 lf2 p1 p2 : Bool}
    {s1 s2 : FrozenState}
    (_hlm1 : lm1 ≤ 20) (hlm2 : lm2 ≤ 20) (hrm1 : rm1 < 20) (hrm2 : rm2 < 20)
    (hc1 : Cap2CntInv s1) (hc2 : Cap2CntInv s2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (heq : ch2B_rawCode 0 lm1 rm1 lf1 p1 s1 = ch2B_rawCode 0 lm2 rm2 lf2 p2 s2) :
    lm1 = lm2 ∧ s1 = s2 := by
  have hp1 : colIdx6 s1.prevPrev < 6 := by cases s1.prevPrev <;> decide
  have hp2 : colIdx6 s2.prevPrev < 6 := by cases s2.prevPrev <;> decide
  have hq1 : colIdx6 s1.prev < 6 := by cases s1.prev <;> decide
  have hq2 : colIdx6 s2.prev < 6 := by cases s2.prev <;> decide
  have hci1 : cap2CntIdx s1 < 6 := cap2CntIdx_lt6_loc hc1
  have hci2 : cap2CntIdx s2 < 6 := cap2CntIdx_lt6_loc hc2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  have har1 := s1.atR.isLt; have har2 := s2.atR.isLt
  unfold ch2B_rawCode at heq; dsimp only at heq
  set blf1 : Nat := if lf1 then 1 else 0; have hblf1 : blf1 < 2 := by dsimp [blf1]; cases lf1 <;> decide
  set blf2 : Nat := if lf2 then 1 else 0; have hblf2 : blf2 < 2 := by dsimp [blf2]; cases lf2 <;> decide
  set bp1 : Nat := if p1 then 1 else 0; have hbp1 : bp1 < 2 := by dsimp [bp1]; cases p1 <;> decide
  set bp2 : Nat := if p2 then 1 else 0; have hbp2 : bp2 < 2 := by dsimp [bp2]; cases p2 <;> decide
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  set bl1 : Nat := if s1.leftBusy then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases s1.leftBusy <;> decide
  set bl2 : Nat := if s2.leftBusy then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases s2.leftBusy <;> decide
  set ba1 : Nat := (min s1.age 2 + 1).toNat; have hba1 : ba1 < 4 := by omega
  set ba2 : Nat := (min s2.age 2 + 1).toNat; have hba2 : ba2 < 4 := by omega
  have hlm : lm1 = lm2 := by omega
  have hpp_eq := colIdx6_inj_loc (show colIdx6 s1.prevPrev = colIdx6 s2.prevPrev by omega)
  have hq_eq := colIdx6_inj_loc (show colIdx6 s1.prev = colIdx6 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hci : cap2CntIdx s1 = cap2CntIdx s2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  obtain ⟨hrc, hrt, hh6⟩ := cap2CntIdx_inj_loc hc1 hc2 hci
  have hm_eq : s1.merged = s2.merged := by cases hm1 : s1.merged <;> cases hm2 : s2.merged <;> simp_all [bm1, bm2]
  have hrn_eq : s1.reqNext = s2.reqNext := by cases hr1 : s1.reqNext <;> cases hr2 : s2.reqNext <;> simp_all [br1, br2]
  have hlb_eq : s1.leftBusy = s2.leftBusy := by cases hl1 : s1.leftBusy <;> cases hl2 : s2.leftBusy <;> simp_all [bl1, bl2]
  rcases s1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1,j1,k1⟩
  rcases s2 with ⟨a2,b2,c2,d2,e2,f2,g2,h2,i2,j2,k2⟩
  dsimp only at hpp_eq hq_eq hm_eq hrn_eq hrc hrt hh6 hlb_eq hox hag har
  subst hlm hpp_eq hq_eq hm_eq hrn_eq hrc hrt hh6 hlb_eq hox hag har
  exact ⟨rfl, rfl⟩

private lemma ch2B_twoBang_node_ok_lt916 {cid : Nat} (hc : cid < 916) :
    ch2B_phOf.get cid = 0 ∧ checkCh2BTwoBangNode cid = true := by
  have hphb : Nat.beq (ch2B_phOf.get cid) 0 = true :=
    checkRangePow2_sound ch2B_2b_ph0_0 (by omega) (by change cid < 0 + 1024; omega) hc
  have hph : ch2B_phOf.get cid = 0 := Nat.eq_of_beq_eq_true hphb
  refine ⟨hph, ?_⟩
  by_cases h0 : cid < 512
  · exact checkRangePow2_sound ch2B_2b_chk_0 (by omega) (by change cid < 0 + 512; omega) hc
  · exact checkRangePow2_sound ch2B_2b_chk_1 (by omega) (by change cid < 512 + 512; omega) hc

private lemma ch2B_ctrlPre_lt916 {lm : Nat} {s : FrozenState}
    (hlt : ch2B_ctrlPre lm s < ch2B_N) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) :
    ch2B_ctrlPre lm s < 916 := by
  set cid := ch2B_ctrlPre lm s
  have hN : ch2B_N = 19499 := rfl
  by_contra hge
  have hge' : 916 ≤ cid := by omega
  have hcode_ge : ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get cid := by
    have hb : decide (ch2B_rawCode 1 0 0 false false (frozenInit .st0) ≤ ch2B_codeOf.get cid) = true := by
      by_cases r0 : cid < 5012
      · exact checkRangePow2_sound ch2B_2b_rest_0 (by omega) (by change cid < 916 + 4096; omega) hlt
      by_cases r1 : cid < 9108
      · exact checkRangePow2_sound ch2B_2b_rest_1 (by omega) (by change cid < 5012 + 4096; omega) hlt
      by_cases r2 : cid < 13204
      · exact checkRangePow2_sound ch2B_2b_rest_2 (by omega) (by change cid < 9108 + 4096; omega) hlt
      by_cases r3 : cid < 17300
      · exact checkRangePow2_sound ch2B_2b_rest_3 (by omega) (by change cid < 13204 + 4096; omega) hlt
      · exact checkRangePow2_sound ch2B_2b_rest_4 (by omega) (by change cid < 17300 + 4096; omega) hlt
    exact of_decide_eq_true hb
  have hinv : ch2B_codeOf.get cid = ch2B_preCode lm s := bsearchT16_sound hlt
  have hlt_c := ch2B_preCode_lt_ph1 lm s hcnt hag
  omega

private lemma mkFixTableAdj_pools_length (N : Nat) (vecs : T16 Vec) (nodes : T16 PoolRef)
    (adj : T16 (List (Nat × RunColParams))) :
    (mkFixTableAdj N vecs nodes adj).pools.length = N := by
  unfold mkFixTableAdj; exact List.length_ofFn

private lemma ch2B_table_pools_length : ch2B_table.pools.length = ch2B_N :=
  mkFixTableAdj_pools_length _ _ _ _

private lemma ch2B_table_edges_src_lt {u v : Nat} {p : RunColParams}
    (he : (u, v, p) ∈ ch2B_table.edges) : u < ch2B_N := by
  unfold ch2B_table mkFixTableAdj at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨c1, hc1, _, _, hp⟩ := he
  exact (Prod.mk.inj hp).1 ▸ hc1

private def ch2B_twoBang_extTable (cid cid2 : Nat) (r1 r2 : RunColParams) : FixPoolTable :=
  { pools := ch2B_table.pools ++ [decodePoolRefStep1 ch2B_vecs r1 (ch2B_nodes.get cid)]
    edges := (cid, ch2B_N, r1) :: (ch2B_N, cid2, r2) :: ch2B_table.edges }

private lemma ch2B_twoBang_extTable_poolAt_lt {cid cid2 k : Nat} {r1 r2 : RunColParams}
    (hk : k < ch2B_N) :
    (ch2B_twoBang_extTable cid cid2 r1 r2).poolAt k = ch2B_table.poolAt k := by
  unfold FixPoolTable.poolAt ch2B_twoBang_extTable
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ch2B_table_pools_length]; exact hk)]

private lemma ch2B_twoBang_extTable_poolAt_mid (cid cid2 : Nat) (r1 r2 : RunColParams) :
    (ch2B_twoBang_extTable cid cid2 r1 r2).poolAt ch2B_N =
      decodePoolRefStep1 ch2B_vecs r1 (ch2B_nodes.get cid) := by
  unfold FixPoolTable.poolAt ch2B_twoBang_extTable
  simp [List.getD_eq_getElem?_getD, ch2B_table_pools_length]

private lemma ch2B_twoBang_extTable_closedOK {cid cid2 : Nat} {r1 r2 : RunColParams}
    (hc1 : cid < ch2B_N) (hc2 : cid2 < ch2B_N)
    (hstep2 : poolRefAllStep2 ch2B_vecs r1 r2 (ch2B_nodes.get cid2) (ch2B_nodes.get cid) = true) :
    (ch2B_twoBang_extTable cid cid2 r1 r2).closedOK = true := by
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · unfold checkFixEdge
    rw [ch2B_twoBang_extTable_poolAt_lt hc1, ch2B_twoBang_extTable_poolAt_mid,
      ch2B_table, mkFixTableAdj_poolAt hc1]
    exact poolRefStep1_edge1_sound ch2B_vecs r1 (ch2B_nodes.get cid)
  rcases List.mem_cons.mp he' with rfl | he''
  · unfold checkFixEdge
    rw [ch2B_twoBang_extTable_poolAt_mid, ch2B_twoBang_extTable_poolAt_lt hc2,
      ch2B_table, mkFixTableAdj_poolAt hc2]
    exact poolRefAllStep2_sound hstep2
  · rcases e with ⟨u, v, p⟩
    have hu := ch2B_table_edges_src_lt he''
    have hold := FixPoolTable.edge_sound ch2B_closedOK he''
    unfold checkFixEdge at hold ⊢
    rw [ch2B_twoBang_extTable_poolAt_lt hu]
    by_cases hv : v < ch2B_N
    · rw [ch2B_twoBang_extTable_poolAt_lt hv]; exact hold
    · have hv0 : ch2B_table.poolAt v = [] := by
        unfold FixPoolTable.poolAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ch2B_table_pools_length]; omega)]; rfl
      rw [hv0] at hold
      cases hpu : ch2B_table.poolAt u with
      | nil => rfl
      | cons d ds => simp [hpu] at hold

private lemma cap2CntInv_of_bool_loc {s : FrozenState} (h : cap2CntInvBool s = true) : Cap2CntInv s := by
  unfold cap2CntInvBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
  · exact Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩))))

private lemma cap2CntInv_of_ft2 {s s' : FrozenState} {k : Nat} {c : V10ColState} {b : FrozenBranch}
    (htr : (b, s') ∈ frozenTransitions 2 s k c) : Cap2CntInv s' := by
  unfold frozenTransitions at htr; split_ifs at htr
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
    obtain ⟨b0, ⟨_, hbud⟩, hp⟩ := htr
    have hs' := (Prod.mk.inj hp).2; subst hs'
    set u := frozenAdvance s k c b0
    unfold frozenNormalize; dsimp only
    unfold FrozenState.total runDefect at hbud
    by_cases h2 : 2 ≤ u.rTele
    · simp only [h2, ↓reduceIte]
      have hrc0 : u.rClosed = 0 := by omega
      have hrt2 : u.rTele = 2 := by omega
      simp [hrc0, hrt2, Cap2CntInv]
    · simp only [h2, ↓reduceIte]
      by_cases hsum : u.rClosed + u.rTele = 2
      · simp [hsum, Cap2CntInv]
      · simp only [hsum, ↓reduceIte]
        cases hh6 : u.has60
        · simp [hh6] at hbud
          have : (u.rClosed = 0 ∧ u.rTele = 0) ∨ (u.rClosed = 0 ∧ u.rTele = 1) ∨ (u.rClosed = 1 ∧ u.rTele = 0) := by omega
          rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, hh6, Cap2CntInv]
        · simp [hh6] at hbud
          have : (u.rClosed = 0 ∧ u.rTele = 0) ∨ (u.rClosed = 0 ∧ u.rTele = 1) := by omega
          rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, hh6, Cap2CntInv]
  · simp at htr

private lemma frozenTransitions2_zero_to_gt1_age {s s1 : FrozenState} {k : Nat} {c : V10ColState}
    {b1 : FrozenBranch} (hp3 : s.prev ≠ .st3) (hc : c ≠ .st3) (ht0 : s.total = 0)
    (htr1 : (b1, s1) ∈ frozenTransitions 2 s k c) (hgt1 : 1 < s1.total) :
    s1.age = 0 ∧ s1.inOneX = 0 ∧ (4 ≤ k → s.leftBusy = false → s1.leftBusy = false) := by
  have hrc : s.rClosed = 0 := by unfold FrozenState.total at ht0; omega
  have hrt : s.rTele = 0 := by unfold FrozenState.total runDefect at ht0; omega
  have hh6 : s.has60 = false := by
    unfold FrozenState.total runDefect at ht0; cases h : s.has60 <;> simp_all
  unfold frozenTransitions at htr1; split_ifs at htr1
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr1
    obtain ⟨b0, ⟨hb0, hbud0⟩, hp⟩ := htr1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have hnf := frozenNormalize_fields 2 (frozenAdvance s k c b0)
    have htot_eq := frozenNormalize_total 2 (frozenAdvance s k c b0) hbud0
    rw [htot_eq] at hgt1
    rw [hnf.2.2.2.2.2.2.1, hnf.2.2.2.2.2.1, hnf.2.2.2.2.1]
    have hset60 : b0.set60 = true := by
      by_contra h6
      have h6f : b0.set60 = false := by cases h : b0.set60 <;> simp_all
      unfold frozenAdvance FrozenState.total runDefect at hgt1
      by_cases hc0 : c = .st0
      · simp [hc0, hrc, hrt, hh6] at hgt1
      · simp only [hc0, ↓reduceIte, hrc, hrt, hh6, h6f, Bool.false_or, Bool.false_eq_true, zero_add] at hgt1
        have hle1 : b0.addTele ≤ 1 := by
          have he : (frozenEntry s k c).add ≤ 1 := by
            rw [frozenEntry_add]; unfold frozenEntryBase; simp [hc]; split_ifs <;> omega
          unfold frozenBranches at hb0; dsimp only at hb0
          simp only [hc0, hc, hp3, ↓reduceIte] at hb0
          by_cases h22 : s.prev = .st2 ∧ c = .st2
          · simp only [h22.1, h22.2, and_self, ↓reduceIte] at hb0
            by_cases he0 : (frozenEntry s k .st2).add = 0
            · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb0
              rcases hb0 with rfl | rfl | rfl <;> dsimp only <;> first | omega | (split_ifs <;> omega)
            · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb0
              rw [hb0]; dsimp only; rw [h22.2] at he; omega
          · simp only [h22, ↓reduceIte] at hb0
            by_cases h1r2 : s.prev = .st1R ∧ c = .st2
            · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb0
              by_cases hpp : s.prevPrev = .st2
              · simp only [hpp, ↓reduceIte] at hb0
                by_cases he0 : (frozenEntry s k .st2).add = 0
                · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb0
                  rcases hb0 with rfl | rfl <;> dsimp only <;> omega
                · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb0
                  rw [hb0]; dsimp only; rw [h1r2.2] at he; omega
              · simp only [hpp, ↓reduceIte, List.mem_singleton] at hb0
                rw [hb0]; dsimp only; rw [h1r2.2] at he; omega
            · simp only [h1r2, ↓reduceIte] at hb0
              by_cases h21l : s.prev = .st2 ∧ c = .st1L
              · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb0
                rcases hb0 with rfl | rfl <;> (dsimp only; rw [h21l.2] at he; omega)
              · simp only [h21l, ↓reduceIte] at hb0
                by_cases h1r1l : s.prev = .st1R ∧ c = .st1L
                · simp only [h1r1l.1, h1r1l.2, and_self, ↓reduceIte, List.mem_singleton] at hb0
                  rw [hb0]; dsimp only; rw [h1r1l.2] at he; omega
                · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb0
                  rw [hb0]; dsimp only; omega
        omega
    have h22 : s.prev = .st2 ∧ c = .st2 ∧ b0.age = 0 ∧ b0.busy = ((frozenEntry s k .st2).busy || decide (k < 4)) := by
      unfold frozenBranches at hb0; dsimp only at hb0
      by_cases hc0 : c = .st0
      · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb0; rw [hb0] at hset60; cases hset60
      · simp only [hc0, hc, hp3, ↓reduceIte] at hb0
        by_cases h22' : s.prev = .st2 ∧ c = .st2
        · simp only [h22'.1, h22'.2, and_self, ↓reduceIte] at hb0
          by_cases he0 : (frozenEntry s k .st2).add = 0
          · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb0
            rcases hb0 with rfl | rfl | rfl
            · cases hset60
            · cases hset60
            · exact ⟨h22'.1, h22'.2, rfl, rfl⟩
          · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb0; rw [hb0] at hset60; cases hset60
        · simp only [h22', ↓reduceIte] at hb0
          by_cases h1r2 : s.prev = .st1R ∧ c = .st2
          · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb0
            by_cases hpp : s.prevPrev = .st2
            · simp only [hpp, ↓reduceIte] at hb0
              by_cases he0 : (frozenEntry s k .st2).add = 0
              · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb0
                rcases hb0 with rfl | rfl <;> cases hset60
              · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb0; rw [hb0] at hset60; cases hset60
            · simp only [hpp, ↓reduceIte, List.mem_singleton] at hb0; rw [hb0] at hset60; cases hset60
          · simp only [h1r2, ↓reduceIte] at hb0
            by_cases h21l : s.prev = .st2 ∧ c = .st1L
            · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb0
              rcases hb0 with rfl | rfl <;> cases hset60
            · simp only [h21l, ↓reduceIte] at hb0
              by_cases h1r1l : s.prev = .st1R ∧ c = .st1L
              · simp only [h1r1l.1, h1r1l.2, and_self, ↓reduceIte, List.mem_singleton] at hb0; rw [hb0] at hset60; cases hset60
              · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb0; rw [hb0] at hset60; cases hset60
    refine ⟨by simp [frozenAdvance, h22.2.1, h22.2.2.1], by simp [frozenAdvance, frozenNextOneX, h22.2.1], fun hk4 hlb => ?_⟩
    simp only [frozenAdvance, h22.2.2.2, show ¬ k < 4 by omega, decide_false, Bool.or_false]
    have heb : (frozenEntry s k .st2).busy = false := by
      unfold frozenEntry; simp only [h22.1, reduceCtorEq, ↓reduceIte, and_false, false_and]
      split_ifs with h1
      · have he0 : (frozenEntry s k .st2).add = 0 := by
          unfold frozenBranches at hb0; dsimp only at hb0
          simp only [h22.1, h22.2.1, reduceCtorEq, and_self, ↓reduceIte] at hb0
          by_cases he : (frozenEntry s k .st2).add = 0
          · exact he
          · simp only [he, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb0
            subst hb0; cases hset60
        unfold frozenEntry at he0; simp [h1, frozenMulti] at he0
      · exact hlb
    exact heb
  · simp at htr1

private lemma ch2B_twoBang_step_bridge {lm : Nat} {s s1 s2 : FrozenState} {c : V10ColState}
    {b1 b2 : FrozenBranch}
    (hlt : ch2B_ctrlPre lm s < ch2B_N) (hlm : 1 ≤ lm) (hp3 : s.prev ≠ .st3) (hc : c ≠ .st3)
    (hcnt : Cap2CntInv s) (ht0 : s.total = 0) (hag : -1 ≤ s.age)
    (htr1 : (b1, s1) ∈ frozenTransitions 2 s (lm + 1) c)
    (hgt1 : 1 < s1.total)
    (htr2 : (b2, s2) ∈ frozenTransitions 2 s1 (lm + 2) .st3) :
    let cid := ch2B_ctrlPre lm s
    let lf := decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1)
    let cid2 := ch2B_ctrlPost (lm + 1) 0 lf false s2
    cid2 < ch2B_N ∧ (Cap2CntInv s2 ∧ -1 ≤ s2.age) ∧
    poolRefAllStep2 ch2B_vecs (b1.params s c) (b2.params s1 .st3)
      (ch2B_nodes.get cid2) (ch2B_nodes.get cid) = true := by
  set cid := ch2B_ctrlPre lm s
  have hlt916 : cid < 916 := ch2B_ctrlPre_lt916 hlt hcnt hag
  obtain ⟨hph0, hchk⟩ := ch2B_twoBang_node_ok_lt916 hlt916
  unfold checkCh2BTwoBangNode at hchk
  simp only [hph0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hmeta, hstep⟩ := hchk
  simp only [decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨hlm', hrm'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, hceq'⟩ := hmeta
  have hinv_c : ch2B_codeOf.get cid = ch2B_preCode lm s := bsearchT16_sound hlt
  have hcd_eq : ch2B_rawCode 0 (min lm 20) 0 false false (ch2B_normPreState (min lm 20) s) =
      ch2B_rawCode 0 (ch2B_lmOf.get cid) (ch2B_rmOf.get cid) (ch2B_lfOf.get cid) (ch2B_p1xOf.get cid) (ch2B_fsOf.get cid) := by
    rw [Nat.eq_of_beq_eq_true hceq', hinv_c]; rfl
  have hsn_cnt : Cap2CntInv (ch2B_normPreState (min lm 20) s) := by
    unfold ch2B_normPreState; split_ifs <;>
      (rcases hcnt with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩ <;> simp [stripLB, capAge, Cap2CntInv, a, b, d])
  have hsn_ag : -1 ≤ (ch2B_normPreState (min lm 20) s).age ∧ (ch2B_normPreState (min lm 20) s).age ≤ 2 := by
    unfold ch2B_normPreState; split_ifs <;> simp [stripLB, capAge] <;> omega
  obtain ⟨hlm_eq, hfs_eq⟩ := ch2B_rawCode_pre_inj (Nat.min_le_right _ _) hlm' (by decide) hrm'
    hsn_cnt (cap2CntInv_of_bool_loc hcntb') hsn_ag ⟨haglo', haghi'⟩ hcd_eq
  have htot_fs : (ch2B_fsOf.get cid).total = 0 := by
    rw [← hfs_eq]; unfold ch2B_normPreState; split_ifs <;> simp [stripLB_total, capAge_total, ht0]
  have hp3_fs : (ch2B_fsOf.get cid).prev ≠ .st3 := by
    rw [← hfs_eq]; unfold ch2B_normPreState; split_ifs <;> exact hp3
  simp only [htot_fs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep
  have hcnt2 := cap2CntInv_of_ft2 htr2
  have hage1 := frozenTransitions_age_ge_neg1 hag htr1
  have hage2 := frozenTransitions_age_ge_neg1 hage1 htr2
  have hcmem : c ∈ allCols5 := by cases c <;> simp_all [allCols5]
  have hs1_age0 := (frozenTransitions2_zero_to_gt1_age hp3 hc ht0 htr1 hgt1).1
  by_cases h20 : lm < 20
  · have hl : ch2B_lmOf.get cid = lm := by omega
    have hsn : capAge s = ch2B_fsOf.get cid := by
      rw [← hfs_eq]; unfold ch2B_normPreState; simp [show ¬ 20 ≤ min lm 20 by omega]
    obtain ⟨b1', s1', htr1_ca, hpar1_eq, _, hca1_eq⟩ := frozenTransitions_capAge_lift htr1
    have htr1' : (b1', s1') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + 1) c := by
      rw [hl, ← hsn]; exact htr1_ca
    have htot1' : s1'.total = s1.total := by
      have := congrArg FrozenState.total hca1_eq; simpa [capAge_total] using this
    have hs1'_age0 := (frozenTransitions2_zero_to_gt1_age hp3_fs hc htot_fs htr1' (by omega)).1
    have hs1_eq : s1' = s1 := by
      rcases s1' with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
      rcases s1 with ⟨b1_,b2_,b3_,b4_,b5_,b6_,b7_,b8_,b9_,b10_,b11_⟩
      dsimp only at hs1'_age0 hs1_age0; subst hs1'_age0 hs1_age0
      unfold capAge at hca1_eq; injection hca1_eq with e1 e2 e3 e4 e5 e6 e7 e8 e9 _ e11
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e11; rfl
    have h1 := List.all_eq_true.mp hstep c hcmem
    have h2 := List.all_eq_true.mp h1 (b1', s1') htr1'
    simp only [show ¬ s1'.total ≤ 1 by omega, ↓reduceIte] at h2
    have htr2' : (b2, s2) ∈ frozenTransitions 2 s1' (ch2B_lmOf.get cid + 2) .st3 := by
      rw [hs1_eq, hl]; exact htr2
    have h3 := List.all_eq_true.mp h2 (b2, s2) htr2'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    rw [hl, hs1_eq, ← hsn, hpar1_eq] at h3
    exact ⟨h3.1, ⟨hcnt2, hage2⟩, h3.2⟩
  · have hl : ch2B_lmOf.get cid = 20 := by omega
    have hsn : stripLB s = ch2B_fsOf.get cid := by
      rw [← hfs_eq]; unfold ch2B_normPreState; simp [show 20 ≤ min lm 20 by omega]
    obtain ⟨b1', s1', htr1_sl, hpar1_eq, _, hsl1_eq⟩ := frozenTransitions_stripLB_lift htr1
    have htr1' : (b1', s1') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + 1) c := by
      rw [hl, ← hsn]
      rw [frozenTransitions_ge5 2 (stripLB s) (lm + 1) (by omega) c] at htr1_sl
      rw [frozenTransitions_ge5 2 (stripLB s) 21 (by omega) c]; exact htr1_sl
    have htot1' : s1'.total = s1.total := by
      have := congrArg FrozenState.total hsl1_eq; simpa [stripLB_total] using this
    obtain ⟨hs1'_ag, hs1'_ox, hs1'_lb⟩ := frozenTransitions2_zero_to_gt1_age hp3_fs hc htot_fs htr1' (by omega)
    have hlb_fs : (ch2B_fsOf.get cid).leftBusy = false := by rw [← hsn]; rfl
    have hs1'_sl : stripLB s1' = s1' := by
      have hlb0 := hs1'_lb (by omega) hlb_fs
      rcases s1' with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
      dsimp only at hs1'_ag hs1'_ox hlb0; subst hs1'_ag hs1'_ox hlb0
      simp [stripLB]
    have hs1_sl_eq : stripLB s1 = s1' := hsl1_eq.symm.trans hs1'_sl
    obtain ⟨b2', s2', htr2_sl, hpar2_eq, _, hsl2_eq⟩ := frozenTransitions_stripLB_lift htr2
    have htr2' : (b2', s2') ∈ frozenTransitions 2 s1' (ch2B_lmOf.get cid + 2) .st3 := by
      rw [hl, ← hs1_sl_eq]
      rw [frozenTransitions_ge5 2 (stripLB s1) (lm + 2) (by omega) .st3] at htr2_sl
      rw [frozenTransitions_ge5 2 (stripLB s1) 22 (by omega) .st3]; exact htr2_sl
    have h1 := List.all_eq_true.mp hstep c hcmem
    have h2 := List.all_eq_true.mp h1 (b1', s1') htr1'
    simp only [show ¬ s1'.total ≤ 1 by omega, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 (b2', s2') htr2'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    have hcid2_eq : ch2B_ctrlPost (ch2B_lmOf.get cid + 1) 0
        (decide (2 ≤ ch2B_lmOf.get cid + 1) && !s1'.leftBusy && decide (s1'.inOneX.val ≠ 1)) false s2' =
        ch2B_ctrlPost (lm + 1) 0 (decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1)) false s2 := by
      rw [hl]
      unfold ch2B_ctrlPost ch2B_postCode ch2B_normPostLm ch2B_normPostRm ch2B_normPostLf ch2B_postTail
      simp only [show (20 : Nat) ≤ 20 + 1 by omega, show 20 ≤ lm + 1 by omega,
        decide_true, Bool.true_or, true_or, ↓reduceIte, hsl2_eq]
    rw [hcid2_eq, ← hsn, hpar1_eq, ← hs1_sl_eq, hpar2_eq] at h3
    exact ⟨h3.1, ⟨hcnt2, hage2⟩, h3.2⟩

end Ch2BTwoBangBridge

/-! ## Section 3: Clean-Strip Refutations (`clean_h0`, `clean_h1`, `ch2A`, `ch2B`) -/

section CleanStripRefutations

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

private lemma clean_refute_D3 (hS : CleanStrip C r) (hD : intLen C r = 3)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) : False := by
  have hflags := cleanStrip_intervalFlags hS (by omega)
  have hTlo := cleanStrip_intTEff_nonneg hS (by omega)
  have hThi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by
    have hd := ddeg_pos; push_cast at hT ⊢; linarith
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hThi hflags
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hc1 := effectiveFirst_ne_st1L (v10ColState C r 1)
  have hc3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
  let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
  let P_out := poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 false 0
    (poolInitRunFromFrontier false false c1L.hasL c1L.qExt
      (poolPrepNonM1 false true true 0 (initStartPool 0 true).1))
  have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true :=
    clean0_D3_close (effectiveFirst (v10ColState C r 1)) hc1 hc3
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS)
    (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
    (by simpa [cycShift_zero_eq] using hreal)
    (cap := 0) (trivialFixTable []) (trivialFixTable_closedOK []) (fun _ => 0)
    (fun k hk => by simp [cycShift_zero_eq, hD] at hk)
    (fun h4 => by simp [cycShift_zero_eq, hD] at h4)
    P_out hclose
    ⟨fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD]
      exact poolLeBool_dp13_refl_loc P_out,
     fun h4 => by simp [cycShift_zero_eq, hD] at h4⟩
    (fun h4 => by simp [cycShift_zero_eq, hD] at h4)

private lemma clean_v10_raw_branch_set60_false_of_le1 (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 4 ≤ intLen C r) (h1 : (v10RawState C r (n + 1)).total ≤ 1) :
    (v10RawBranch C r n).set60 = false := by
  by_contra h6
  have h6t : (v10RawBranch C r n).set60 = true := by cases h : (v10RawBranch C r n).set60 <;> simp_all
  have hb := (v10RawBranch_spec hS hend).1
  have hc0 : v10ColState C r (n + 2) ≠ .st0 := by
    intro h0; unfold frozenBranches at hb; simp only [h0, ↓reduceIte, List.mem_singleton] at hb
    rw [hb] at h6t; cases h6t
  change (frozenAdvance (v10RawState C r n) (n + 2) (v10ColState C r (n + 2)) (v10RawBranch C r n)).total ≤ 1 at h1
  unfold frozenAdvance FrozenState.total runDefect at h1
  simp only [hc0, ↓reduceIte, h6t, Bool.or_true] at h1
  omega

/-- Refutation of `SingleIntervalRefuted.clean_h0`. -/
private theorem refute_clean_h0 (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total = 0)
    (hmiss : cleanH0Canon (intLen C r) = none ∨
      ((v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = false ∨
       (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = false) ∧
      intTEff C r < ((300 : ℤ) : ℝ) * ddeg) : False := by
  by_cases hD3 : intLen C r = 3
  · exact clean_refute_D3 hS hD3 hT hno3
  have hD4 : 4 ≤ intLen C r := by omega
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_eq : L = n + 1 := by omega
  have hL_add : L + 3 = intLen C r := by omega
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total = 0 := fun k hk => by
    have := v10RawState_total_mono hS hk (by omega); omega
  have htr_all : ∀ k < L,
      (v10RawBranch C r k, v10EffectiveState C r 0 (k + 1)) ∈
        frozenTransitions 0 (v10EffectiveState C r 0 k) (k + 2) (v10ColState C r (k + 2)) := fun k hk =>
    v10_effective_transition_of_total hS (by omega) (by rw [htot_all k (by omega)])
      (by rw [htot_all (k + 1) (by omega)])
      (fun _ _ => clean_v10_raw_branch_set60_false_of_le1 hS (by omega) (by rw [htot_all (k + 1) (by omega)]; omega))
  let sF := frozenNormalize 0 (frozenAdvance (v10EffectiveState C r 0 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 0 n) (v10RawBranch C r n)))
  let ctrl : ℕ → ℕ := fun k =>
    if k ≤ n then clean0_ctrl k (v10EffectiveState C r 0 k) else clean0_ctrl L sF
  have hinit0 := clean0_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  have hinv : ∀ k ≤ n, clean0_ctrl k (v10EffectiveState C r 0 k) < clean0_N ∧
      ((v10EffectiveState C r 0 k).rClosed = 0 ∧ (v10EffectiveState C r 0 k).rTele = 0 ∧
       (v10EffectiveState C r 0 k).has60 = false ∧ (v10EffectiveState C r 0 k).age = 0 ∧
       (v10EffectiveState C r 0 k).atR = 0) := by
    intro k hk; induction k with
    | zero =>
      rw [v10_effective_init_eq (by rw [htot_all 0 (by omega)])]
      refine ⟨hinit0.1, ?_⟩
      have hne3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
      cases hc : effectiveFirst (v10ColState C r 1) <;> simp_all [frozenInit, V10ColState.is3]
    | succ j ih =>
      obtain ⟨hlt, hr⟩ := ih (by omega)
      have hst := clean0_step_mem hlt (hno3 (j + 1) (by omega)) hr (htr_all j (by omega))
      exact ⟨hst.1, hst.2.1⟩
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 0 (frozenAdvance (v10EffectiveState C r 0 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 0 (v10EffectiveState C r 0 n) (n + 2) (v10ColState C r (n + 2)) := by
    have htr_n := htr_all n (by omega)
    have hs_eq : v10EffectiveState C r 0 (n + 1) =
        frozenNormalize 0 (frozenAdvance (v10EffectiveState C r 0 n) (n + 2)
          (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
      unfold frozenTransitions at htr_n; split_ifs at htr_n
      · simp only [List.mem_map, List.mem_filter] at htr_n
        obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp; exact hs.symm
      · simp at htr_n
    rwa [← hs_eq]
  have hfin_props := finish_last_state_props hfin_raw
  obtain ⟨hlt_n, hr_n⟩ := hinv n le_rfl
  have hfin_step := clean0_step_mem hlt_n (effectiveLast_ne_st3 (hno3 (n + 1) (by omega))) hr_n hfin_props.1
  have hmiss_sF : cleanH0Canon (L + 3) = none ∨ sF.leftFree (L + 1) = false ∨ sF.rightFree (L + 1) = false := by
    rw [hL_add]
    rcases hmiss with h1 | ⟨h2, _⟩
    · exact Or.inl h1
    · right
      have hfl := v10_effective_state_flanks (C := C) (r := r) (cap := 0) (n := L) (cols := L + 1)
        (by rw [htot_all L le_rfl])
      have hsF_eq : v10EffectiveState C r 0 L =
          frozenNormalize 0 (frozenAdvance (v10EffectiveState C r 0 n) (n + 2)
            (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
        have htr_n := htr_all n (by omega)
        unfold frozenTransitions at htr_n; split_ifs at htr_n
        · simp only [List.mem_map, List.mem_filter] at htr_n
          obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
          rw [hL_eq]; exact hs.symm
        · simp at htr_n
      have hlf_sF : sF.leftFree (L + 1) = (v10RawState C r L).leftFree (L + 1) := by
        rw [← hfl.1, hsF_eq]; unfold FrozenState.leftFree; rw [hfin_props.2.2.1]
      have hrf_sF : sF.rightFree (L + 1) = (v10RawState C r L).rightFree (L + 1) := by
        rw [← hfl.2, hsF_eq]; unfold FrozenState.rightFree
        rw [decide_eq_decide.mpr hfin_props.2.2.2.2.1, hfin_props.2.1, hfin_props.2.2.2.1]
      have hcols_eq : intLen C r - 2 = L + 1 := by omega
      rw [hcols_eq] at h2
      rw [hlf_sF, hrf_sF]; exact h2
  have hclose : closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
      sF.prev.hasL sF.merged sF.prev.is3 false 0 (clean0_table.poolAt (clean0_ctrl L sF)))) true 0 = true :=
    clean0_close_clean_h0 (by rw [hL_eq]; exact hfin_step.1) (by omega) hfin_step.2.1 hmiss_sF
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith)
    (cleanStrip_intervalFlags hS (by omega))
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using hD)
    (by simpa [cycShift_zero_eq] using hReal_le_three_of_lt_1200 hS (by omega) hT)
    (cap := 0) clean0_table clean0_closedOK ctrl
    (fun k hk => by
      simp only [cycShift_zero_eq] at hk ⊢
      obtain ⟨hlt_k, hr_k⟩ := hinv k (by omega)
      have he := (clean0_step_mem hlt_k (hno3 (k + 1) (by omega)) hr_k (htr_all k (by omega))).2.2
      have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 0 k) (v10ColState C r (k + 2)) =
          (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
        frozenNormalize_params 0 _ _ _
      rw [hp_eq] at he
      simpa only [ctrl, show k ≤ n by omega, show k + 1 ≤ n by omega, ↓reduceIte] using he)
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def, ctrl, le_rfl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      rw [hL_eq]; exact hfin_step.2.2)
    _ hclose
    ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
     fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
        ctrl, Nat.zero_le, ↓reduceIte, v10_effective_init_eq (by rw [htot_all 0 (by omega)])]
      exact hinit0.2⟩
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def, ctrl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      exact poolLeBool_dp13_refl_loc _)

private lemma v10_isPipe2_iff_bool {cap k : ℕ} (c : V10ColState) (b : FrozenBranch)
    (hc : c = v10ColState C r (k + 2) ∨ c = effectiveLast (v10ColState C r (k + 2)))
    (hb : b = v10RawBranch C r k ∨ b = frozenFinishBranch (v10EffectiveState C r cap k) (v10RawBranch C r k))
    (hbr : (v10RawBranch C r k) ∈ frozenBranches (v10RawState C r k) (k + 2) (v10ColState C r (k + 2))) :
    (decide ((v10EffectiveState C r cap k).prev = .st2) && decide (c = .st2) &&
      decide (b.budget = .absent) && decide ((v10EffectiveState C r cap k).inOneX.val = 0)) = true ↔
      IsPipe2Step C r k := by
  have hf := v10_effective_state_fields (C := C) (r := r) cap k
  have hc2 : c = .st2 ↔ v10ColState C r (k + 2) = .st2 := by
    rcases hc with rfl | rfl
    · exact Iff.rfl
    · exact effectiveLast_st2_iff _
  have hprev2 : (v10EffectiveState C r cap k).prev = .st2 ↔ v10ColState C r (k + 1) = .st2 := by
    rw [hf.2.2.2.2.2, v10RawState_prev k]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hprev2, hc2, hf.2.1]
  unfold IsPipe2Step
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hbud⟩, hx⟩
    have hbeq : b = v10RawBranch C r k := by
      rcases hb with rfl | rfl
      · rfl
      · exact frozenFinishBranch_of_ne_st1L hbr (by rw [h2]; decide)
    rw [hbeq] at hbud
    exact ⟨h1, h2, hbud, Fin.ext hx⟩
  · rintro ⟨h1, h2, hbud, hx⟩
    have hbeq : b = v10RawBranch C r k := by
      rcases hb with rfl | rfl
      · rfl
      · exact frozenFinishBranch_of_ne_st1L hbr (by rw [h2]; decide)
    rw [hbeq]
    exact ⟨⟨⟨h1, h2⟩, hbud⟩, congrArg Fin.val hx⟩

private lemma cleanH1Canon_nonMid_eq (c1 c2 : H1Cls) (D : ℕ)
    (h1 : c1 ≠ .mid_bf ∧ c1 ≠ .mid_1x) (h2 : c2 ≠ .mid_bf ∧ c2 ≠ .mid_1x) :
    cleanH1Canon c1 D = none ↔ cleanH1Canon c2 D = none := by
  have hall : ∀ c : H1Cls, c ≠ .mid_bf → c ≠ .mid_1x →
      (cleanH1Canon c D = none ↔ (D ≠ 7 ∧ D ≠ 8 ∧ D ≠ 9 ∧ D ≠ 15)) := by
    intro c hm1 hm2
    cases c with
    | mid_bf => exact absurd rfl hm1
    | mid_1x => exact absurd rfl hm2
    | r0 | L_02tau_bf | L_02tau_1x | L_1tau | R_02tau_bf | R_02tau_1x | R_1tau =>
      unfold cleanH1Canon cleanH1Table v10Lookup
      simp only [List.find?_cons]
      by_cases hD : D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 15
      · rcases hD with rfl | rfl | rfl | rfl <;> decide
      · have h7 : (7 == D) = false := beq_false_of_ne (fun h => hD (Or.inl h.symm))
        have h8 : (8 == D) = false := beq_false_of_ne (fun h => hD (Or.inr (Or.inl h.symm)))
        have h9 : (9 == D) = false := beq_false_of_ne (fun h => hD (Or.inr (Or.inr (Or.inl h.symm))))
        have h15 : (15 == D) = false := beq_false_of_ne (fun h => hD (Or.inr (Or.inr (Or.inr h.symm))))
        simp [List.find?, h7, h8, h9, h15]; omega
  rw [hall c1 h1.1 h1.2, hall c2 h2.1 h2.2]

/-- Refutation of `SingleIntervalRefuted.clean_h1`. -/
private theorem refute_clean_h1 {cls : H1Cls} (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hcls : H1ClsMatches C r cls)
    (hmiss : cleanH1Canon cls (intLen C r) = none) : False := by
  by_cases hD3 : intLen C r = 3
  · exact clean_refute_D3 hS hD3 hT hno3
  have hD4 : 4 ≤ intLen C r := by omega
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_eq : L = n + 1 := by omega
  have hL_add : L + 3 = intLen C r := by omega
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 1 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans htot
  have htr_all : ∀ k < L,
      (v10RawBranch C r k, v10EffectiveState C r 1 (k + 1)) ∈
        frozenTransitions 1 (v10EffectiveState C r 1 k) (k + 2) (v10ColState C r (k + 2)) := fun k hk =>
    v10_effective_transition_of_total hS (by omega) (htot_all k (by omega))
      (htot_all (k + 1) (by omega))
      (fun _ _ => clean_v10_raw_branch_set60_false_of_le1 hS (by omega) (htot_all (k + 1) (by omega)))
  let sF := frozenNormalize 1 (frozenAdvance (v10EffectiveState C r 1 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)))
  let p2Seq : ℕ → Bool := Nat.rec false fun k acc =>
    if k < n then
      clean1_nextP2 (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
        (v10ColState C r (k + 2)) (v10RawBranch C r k) acc
    else
      clean1_nextP2 (v10EffectiveState C r 1 n) sF
        (effectiveLast (v10ColState C r (n + 2)))
        (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)) acc
  let ok12Seq : ℕ → Bool := Nat.rec false fun k acc =>
    if k < n then
      clean1_nextOk12 k (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
        (v10ColState C r (k + 2)) (v10RawBranch C r k) acc
    else
      clean1_nextOk12 n (v10EffectiveState C r 1 n) sF
        (effectiveLast (v10ColState C r (n + 2)))
        (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)) acc
  have hp2_zero : p2Seq 0 = false := rfl
  have hok_zero : ok12Seq 0 = false := rfl
  have hp2_succ : ∀ k, p2Seq (k + 1) =
      if k < n then
        clean1_nextP2 (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
          (v10ColState C r (k + 2)) (v10RawBranch C r k) (p2Seq k)
      else
        clean1_nextP2 (v10EffectiveState C r 1 n) sF
          (effectiveLast (v10ColState C r (n + 2)))
          (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)) (p2Seq k) := fun _ => rfl
  have hok_succ : ∀ k, ok12Seq (k + 1) =
      if k < n then
        clean1_nextOk12 k (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
          (v10ColState C r (k + 2)) (v10RawBranch C r k) (ok12Seq k)
      else
        clean1_nextOk12 n (v10EffectiveState C r 1 n) sF
          (effectiveLast (v10ColState C r (n + 2)))
          (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)) (ok12Seq k) := fun _ => rfl
  let ctrl : ℕ → ℕ := fun k =>
    if k ≤ n then clean1_ctrl k (v10EffectiveState C r 1 k) (p2Seq k) (ok12Seq k)
    else clean1_ctrl L sF (p2Seq L) (ok12Seq L)
  have hinit1 := clean1_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  have hinv : ∀ k ≤ n, clean1_ctrl k (v10EffectiveState C r 1 k) (p2Seq k) (ok12Seq k) < clean1_N ∧
      ((v10EffectiveState C r 1 k).rClosed ≤ 1 ∧ (v10EffectiveState C r 1 k).rTele = 0 ∧
       (v10EffectiveState C r 1 k).has60 = false ∧ -1 ≤ (v10EffectiveState C r 1 k).age) := by
    intro k hk; induction k with
    | zero =>
      rw [hp2_zero, hok_zero, v10_effective_init_eq (htot_all 0 (by omega))]
      refine ⟨hinit1.1, ?_⟩
      have hne3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
      cases hc : effectiveFirst (v10ColState C r 1) <;> simp_all [frozenInit, V10ColState.is3]
    | succ j ih =>
      obtain ⟨hlt, hrc, hrt, hh6, hag⟩ := ih (by omega)
      have hst := clean1_step_mem hlt (hno3 (j + 1) (by omega)) hrc hrt hh6 hag (htr_all j (by omega))
      have hp2 : p2Seq (j + 1) = clean1_nextP2 (v10EffectiveState C r 1 j)
          (v10EffectiveState C r 1 (j + 1)) (v10ColState C r (j + 2)) (v10RawBranch C r j) (p2Seq j) := by
        rw [hp2_succ]; simp only [show j < n by omega, ↓reduceIte]
      have hok : ok12Seq (j + 1) = clean1_nextOk12 j (v10EffectiveState C r 1 j)
          (v10EffectiveState C r 1 (j + 1)) (v10ColState C r (j + 2)) (v10RawBranch C r j) (ok12Seq j) := by
        rw [hok_succ]; simp only [show j < n by omega, ↓reduceIte]
      rw [hp2, hok]
      exact ⟨hst.1, hst.2.1⟩
  have hfin_eq_L : v10EffectiveState C r 1 L =
      frozenNormalize 1 (frozenAdvance (v10EffectiveState C r 1 n) (n + 2)
        (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
    have htr_n := htr_all n (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [hL_eq]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 1 (frozenAdvance (v10EffectiveState C r 1 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 1 (v10EffectiveState C r 1 n) (n + 2) (v10ColState C r (n + 2)) := by
    rw [← hfin_eq_L, hL_eq]; exact htr_all n (by omega)
  have hfin_props := finish_last_state_props hfin_raw
  obtain ⟨hlt_n, hrc_n, hrt_n, hh6_n, hag_n⟩ := hinv n le_rfl
  have hfin_step := clean1_step_mem hlt_n (effectiveLast_ne_st3 (hno3 (n + 1) (by omega)))
    hrc_n hrt_n hh6_n hag_n hfin_props.1
  have hp2_L_eq : p2Seq L = clean1_nextP2 (v10EffectiveState C r 1 n) sF
      (effectiveLast (v10ColState C r (n + 2)))
      (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)) (p2Seq n) := by
    rw [hL_eq, hp2_succ]; simp only [lt_self_iff_false, ↓reduceIte]
  have hok_L_eq : ok12Seq L = clean1_nextOk12 n (v10EffectiveState C r 1 n) sF
      (effectiveLast (v10ColState C r (n + 2)))
      (frozenFinishBranch (v10EffectiveState C r 1 n) (v10RawBranch C r n)) (ok12Seq n) := by
    rw [hL_eq, hok_succ]; simp only [lt_self_iff_false, ↓reduceIte]
  -- Track `p2Seq k = true ↔ ∃ k₀ < k, total k₀ = 0 ∧ total (k₀ + 1) = 1 ∧ IsPipe2Step C r k₀`.
  have hp2_spec : ∀ k ≤ L, p2Seq k = true ↔
      ∃ k₀ < k, (v10RawState C r k₀).total = 0 ∧ (v10RawState C r (k₀ + 1)).total = 1 ∧
        IsPipe2Step C r k₀ := by
    intro k hk; induction k with
    | zero => rw [hp2_zero]; simp
    | succ j ih =>
      have hjL : j < L := by omega
      have htot_j : (v10EffectiveState C r 1 j).total = (v10RawState C r j).total :=
        v10_effective_state_total (htot_all j (by omega))
      have hp2_step : p2Seq (j + 1) =
          if (v10RawState C r (j + 1)).total = 0 then false
          else if (v10RawState C r j).total = 0 ∧ (v10RawState C r (j + 1)).total = 1 then
            decide ((v10EffectiveState C r 1 j).prev = .st2) &&
            decide ((if j < n then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2))) = .st2) &&
            decide ((if j < n then v10RawBranch C r j else frozenFinishBranch (v10EffectiveState C r 1 j) (v10RawBranch C r j)).budget = .absent) &&
            decide ((v10EffectiveState C r 1 j).inOneX.val = 0)
          else p2Seq j := by
        rw [hp2_succ]
        by_cases hjn : j < n
        · have h1 := v10_effective_state_total (C := C) (r := r) (cap := 1) (htot_all (j + 1) (by omega))
          simp only [hjn, ↓reduceIte, clean1_nextP2, htot_j, h1]
        · have hj_eq : j = n := by omega
          subst hj_eq
          have h1 : sF.total = (v10RawState C r (n + 1)).total := by
            rw [hfin_props.2.1, ← hfin_eq_L, hL_eq]
            exact v10_effective_state_total (htot_all (n + 1) (by omega))
          simp only [lt_self_iff_false, ↓reduceIte, clean1_nextP2, htot_j, h1]
      rw [hp2_step]
      by_cases h1z : (v10RawState C r (j + 1)).total = 0
      · simp only [h1z, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
        intro k₀ ⟨hk₀, _, h1k, _⟩
        have := v10RawState_total_mono hS (show k₀ + 1 ≤ j + 1 by omega) (by omega)
        omega
      · have h1_eq : (v10RawState C r (j + 1)).total = 1 := by have := htot_all (j + 1) (by omega); omega
        by_cases h0z : (v10RawState C r j).total = 0
        · simp only [h0z, h1_eq, and_self, ↓reduceIte]
          have hiff := v10_isPipe2_iff_bool (C := C) (r := r) (cap := 1) (k := j)
            (if j < n then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2)))
            (if j < n then v10RawBranch C r j else frozenFinishBranch (v10EffectiveState C r 1 j) (v10RawBranch C r j))
            (by split_ifs <;> simp) (by split_ifs <;> simp) (v10RawBranch_spec hS (by omega)).1
          exact hiff.trans ⟨fun hp => ⟨j, Nat.lt_succ_self _, h0z, h1_eq, hp⟩, fun ⟨k₀, hk₀, h0k, h1k, hp⟩ => by
            have heq : k₀ = j := by
              by_contra hne
              have := v10RawState_total_mono hS (show k₀ + 1 ≤ j by omega) (by omega)
              omega
            subst heq; exact hp⟩
        · simp only [h1z, h0z, false_and, ↓reduceIte]
          rw [ih (by omega)]
          constructor
          · rintro ⟨k₀, hk₀, h0k, h1k, hp⟩; exact ⟨k₀, by omega, h0k, h1k, hp⟩
          · rintro ⟨k₀, hk₀, h0k, h1k, hp⟩
            have hne : k₀ ≠ j := fun h => h0z (h ▸ h0k)
            exact ⟨k₀, by omega, h0k, h1k, hp⟩
  have htot_sF : sF.total = (v10RawState C r L).total := by
    rw [hfin_props.2.1, ← hfin_eq_L]; exact v10_effective_state_total (htot_all L le_rfl)
  have hfl_L := v10_effective_state_flanks (C := C) (r := r) (cap := 1) (n := L) (cols := L + 1)
    (htot_all L le_rfl)
  have hlf_sF : (!sF.leftBusy) = (v10RawState C r L).leftFree (intLen C r - 2) := by
    have h1 : (v10RawState C r L).leftFree (intLen C r - 2) = !(v10RawState C r L).leftBusy := by
      unfold FrozenState.leftFree; simp [show 2 ≤ intLen C r - 2 by omega]
    rw [h1, hfin_props.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 1 L).1]
  have hrf_sF : (decide (sF.prev = .st2) && (decide (sF.total = 0) || decide (2 ≤ sF.age))) =
      (v10RawState C r L).rightFree (intLen C r - 2) := by
    have hcols : intLen C r - 2 = L + 1 := by omega
    rw [hcols, ← hfl_L.2, hfin_eq_L]
    unfold FrozenState.rightFree
    rw [decide_eq_true (show 2 ≤ L + 1 by omega), Bool.true_and, decide_eq_decide.mpr hfin_props.2.2.2.2.1,
      hfin_props.2.1, hfin_props.2.2.2.1]
  have hp2_iff : p2Seq L = true ↔ ∃ k₀, V10H1Pipe2 C r k₀ := by
    rw [hp2_spec L le_rfl]
    constructor
    · rintro ⟨k₀, hk₀, h0, h1, hp⟩; exact ⟨k₀, by omega, h0, h1, hp⟩
    · rintro ⟨k₀, hk₀, h0, h1, hp⟩; exact ⟨k₀, by omega, h0, h1, hp⟩
  -- Prove `cleanH1Canon (clean1_h1ClsOf L sF (p2Seq L) (ok12Seq L)) (L + 3) = none`!
  have hmiss_cls' : cleanH1Canon (clean1_h1ClsOf L sF (p2Seq L) (ok12Seq L)) (L + 3) = none := by
    rw [hL_add]
    set c' := clean1_h1ClsOf L sF (p2Seq L) (ok12Seq L)
    by_cases hmid : cls = .mid_bf ∨ cls = .mid_1x
    · rcases hmid with rfl | rfl
      · obtain ⟨ht1, hlf, hrf, hp2⟩ := hcls
        have hce : c' = .mid_bf := by
          unfold c' clean1_h1ClsOf; dsimp only
          rw [hrf_sF, hlf_sF, htot_sF, ht1, hlf, hrf, hp2_iff.mpr hp2]; rfl
        rw [hce]; exact hmiss
      · obtain ⟨ht1, hlf, hrf, hnp2⟩ := hcls
        have hp2f : p2Seq L = false := by cases h : p2Seq L; rfl; exact absurd (hp2_iff.mp h) hnp2
        have hce : c' = .mid_1x := by
          unfold c' clean1_h1ClsOf; dsimp only
          rw [hrf_sF, hlf_sF, htot_sF, ht1, hlf, hrf, hp2f]; rfl
        rw [hce]; exact hmiss
    · push Not at hmid
      have hc'_nonMid : c' ≠ .mid_bf ∧ c' ≠ .mid_1x := by
        have hnot_both : (v10RawState C r L).total = 0 ∨
            (v10RawState C r L).leftFree (intLen C r - 2) = false ∨
            (v10RawState C r L).rightFree (intLen C r - 2) = false := by
          cases cls with
          | mid_bf => exact absurd rfl hmid.1
          | mid_1x => exact absurd rfl hmid.2
          | R_1tau | R_02tau_bf | R_02tau_1x => exact Or.inr (Or.inr hcls.2.2.1)
          | L_1tau | L_02tau_bf | L_02tau_1x => exact Or.inr (Or.inl hcls.2.1)
          | r0 =>
            rcases hcls with ⟨h0, _, _⟩ | ⟨_, hlf, _⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl hlf)
        unfold c' clean1_h1ClsOf; dsimp only
        rw [hrf_sF, hlf_sF, htot_sF]
        rcases hnot_both with h0 | hlf | hrf
        · simp [h0]
        · by_cases ht0 : (v10RawState C r L).total = 0
          · simp [ht0]
          · simp only [ht0, hlf, Bool.false_and, Bool.not_false, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte]
            cases p2Seq L <;> split_ifs <;> simp
        · by_cases ht0 : (v10RawState C r L).total = 0
          · simp [ht0]
          · simp only [ht0, hrf, Bool.and_false, Bool.not_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte]
            cases p2Seq L <;> split_ifs <;> simp
      exact (cleanH1Canon_nonMid_eq c' cls (intLen C r) hc'_nonMid hmid).mpr hmiss
  have hclose : closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
      sF.prev.hasL sF.merged sF.prev.is3 false 0 (clean1_table.poolAt (clean1_ctrl L sF (p2Seq L) (ok12Seq L))))) true 0 = true :=
    clean1_close_h1 (by rw [hp2_L_eq, hok_L_eq, hL_eq]; exact hfin_step.1) (by omega)
      hfin_step.2.1.1 hfin_step.2.1.2.1 hfin_step.2.1.2.2.1 hfin_step.2.1.2.2.2 rfl hmiss_cls'
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith)
    (cleanStrip_intervalFlags hS (by omega))
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using hD)
    (by simpa [cycShift_zero_eq] using hReal_le_three_of_lt_1200 hS (by omega) hT)
    (cap := 1) clean1_table clean1_closedOK ctrl
    (fun k hk => by
      simp only [cycShift_zero_eq] at hk ⊢
      obtain ⟨hlt_k, hrc_k, hrt_k, hh6_k, hag_k⟩ := hinv k (by omega)
      have he := (clean1_step_mem hlt_k (hno3 (k + 1) (by omega)) hrc_k hrt_k hh6_k hag_k (htr_all k (by omega))).2.2
      have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 1 k) (v10ColState C r (k + 2)) =
          (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
        frozenNormalize_params 1 _ _ _
      rw [hp_eq] at he
      have hp2k : p2Seq (k + 1) = clean1_nextP2 (v10EffectiveState C r 1 k)
          (v10EffectiveState C r 1 (k + 1)) (v10ColState C r (k + 2)) (v10RawBranch C r k) (p2Seq k) := by
        rw [hp2_succ]; simp only [show k < n by omega, ↓reduceIte]
      have hokk : ok12Seq (k + 1) = clean1_nextOk12 k (v10EffectiveState C r 1 k)
          (v10EffectiveState C r 1 (k + 1)) (v10ColState C r (k + 2)) (v10RawBranch C r k) (ok12Seq k) := by
        rw [hok_succ]; simp only [show k < n by omega, ↓reduceIte]
      simpa only [ctrl, show k ≤ n by omega, show k + 1 ≤ n by omega, ↓reduceIte, hp2k, hokk] using he)
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def, ctrl, le_rfl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      rw [hp2_L_eq, hok_L_eq, hL_eq]; exact hfin_step.2.2)
    _ hclose
    ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
     fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
        ctrl, Nat.zero_le, ↓reduceIte, hp2_zero, hok_zero, v10_effective_init_eq (htot_all 0 (by omega))]
      exact hinit1.2⟩
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def, ctrl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      exact poolLeBool_dp13_refl_loc _)

private lemma v10_raw_same_total_age_step (hS : CleanStrip C r) {k : ℕ}
    (hend : k + 4 ≤ intLen C r) (hc3 : v10ColState C r (k + 2) ≠ .st3)
    (hp3 : (v10RawState C r k).prev ≠ .st3)
    (h1pos : 1 ≤ (v10RawState C r k).total)
    (hsame : (v10RawState C r (k + 1)).total = (v10RawState C r k).total)
    (hh6 : (v10RawState C r k).has60 = false)
    (hno60 : (v10RawBranch C r k).set60 = false) :
    (v10RawState C r (k + 1)).age = min 3 ((v10RawState C r k).age + 1) := by
  have hb := (v10RawBranch_spec hS hend).1
  set s := v10RawState C r k
  set c := v10ColState C r (k + 2)
  set b := v10RawBranch C r k
  have h1pos' : 1 ≤ s.total := h1pos
  have hage_step : s.ageStep = min 3 (s.age + 1) := by
    unfold FrozenState.ageStep; simp [show s.total > 0 by omega]
  have hzero_add : c ≠ .st0 → b.addTele = 0 := by
    intro hc0
    have hs1 : (frozenAdvance s (k + 2) c b).total = s.total := hsame
    unfold frozenAdvance FrozenState.total runDefect at hs1
    simp only [hc0, ↓reduceIte, hh6, hno60, Bool.or_false, Bool.false_eq_true] at hs1
    omega
  change (frozenAdvance s (k + 2) c b).age = min 3 (s.age + 1)
  unfold frozenAdvance; dsimp only
  by_cases hc0 : c = .st0
  · unfold frozenBranches at hb; simp only [hc0, ↓reduceIte, List.mem_singleton] at hb
    rw [hb]; dsimp only; unfold frozenEntry; simp [frozenMulti, hage_step]
  · have ha0 := hzero_add hc0
    have he_props : (frozenEntry s (k + 2) c).add = 0 ∧ b.age = (frozenEntry s (k + 2) c).age := by
      unfold frozenBranches at hb; dsimp only at hb
      simp only [hc0, hc3, hp3, ↓reduceIte] at hb
      by_cases h22 : s.prev = .st2 ∧ c = .st2
      · simp only [h22.1, h22.2, and_self, ↓reduceIte] at hb
        by_cases he0 : (frozenEntry s (k + 2) .st2).add = 0
        · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with hEq | hEq | hEq
          · rw [h22.2, hEq]; exact ⟨he0, rfl⟩
          · rw [hEq] at ha0; dsimp only at ha0; omega
          · rw [hEq] at hno60; cases hno60
        · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rw [hb] at ha0; rw [h22.2, hb]; exact ⟨ha0, rfl⟩
      · simp only [h22, ↓reduceIte] at hb
        by_cases h1r2 : s.prev = .st1R ∧ c = .st2
        · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb
          by_cases hpp : s.prevPrev = .st2
          · simp only [hpp, ↓reduceIte] at hb
            by_cases he0 : (frozenEntry s (k + 2) .st2).add = 0
            · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with hEq | hEq
              · rw [h1r2.2, hEq]; exact ⟨he0, rfl⟩
              · rw [hEq] at ha0; dsimp only at ha0; omega
            · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
              rw [hb] at ha0; rw [h1r2.2, hb]; exact ⟨ha0, rfl⟩
          · simp only [hpp, ↓reduceIte, List.mem_singleton] at hb
            rw [hb] at ha0; rw [h1r2.2, hb]; exact ⟨ha0, rfl⟩
        · simp only [h1r2, ↓reduceIte] at hb
          by_cases h21l : s.prev = .st2 ∧ c = .st1L
          · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with hEq | hEq <;> (rw [hEq] at ha0; rw [h21l.2, hEq]; exact ⟨ha0, rfl⟩)
          · simp only [h21l, ↓reduceIte] at hb
            by_cases h1r1l : s.prev = .st1R ∧ c = .st1L
            · simp only [h1r1l.1, h1r1l.2, and_self, ↓reduceIte, List.mem_singleton] at hb
              rw [hb] at ha0; rw [h1r1l.2, hb]; exact ⟨ha0, rfl⟩
            · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb
              rw [hb] at ha0; rw [hb]; exact ⟨ha0, rfl⟩
    rw [he_props.2]
    have he0 := he_props.1
    unfold frozenEntry at he0 ⊢; simp only [hc3, ↓reduceIte] at he0 ⊢
    split_ifs at he0 ⊢
    all_goals omega

private lemma v10_raw_branch_at_k0_busy (hS : CleanStrip C r) (hend : 4 ≤ intLen C r)
    (h0 : (v10RawState C r 1).total = 0) (hc1 : v10ColState C r 1 ≠ .st3) (hc2 : v10ColState C r 2 ≠ .st3) :
    (v10RawState C r 1).leftBusy = decide (v10ColState C r 1 ≠ .st2) := by
  have hb := (v10RawBranch_spec hS (show 0 + 4 ≤ intLen C r by omega)).1
  have hset60 := clean_v10_raw_branch_set60_false_of_le1 hS (show 0 + 4 ≤ intLen C r by omega)
    (by change (v10RawState C r 1).total ≤ 1; omega)
  have hs0 : v10RawState C r 0 = frozenInit (v10ColState C r 1) := rfl
  have hrc0 : (v10RawState C r 0).rClosed = 0 := rfl
  have hrt0 : (v10RawState C r 0).rTele = 0 := by simp [hs0, frozenInit, hc1]
  have hh60 : (v10RawState C r 0).has60 = false := by
    cases h : v10ColState C r 1 <;> simp_all [frozenInit, V10ColState.is3]
  have ha0 : v10ColState C r 2 ≠ .st0 → (v10RawBranch C r 0).addTele = 0 := fun hc0 => by
    change (frozenAdvance (v10RawState C r 0) 2 (v10ColState C r 2) (v10RawBranch C r 0)).total = 0 at h0
    unfold frozenAdvance FrozenState.total runDefect at h0
    simp only [hc0, ↓reduceIte, hrc0, hrt0, hh60, hset60, Bool.false_or, zero_add] at h0
    omega
  change (frozenAdvance (v10RawState C r 0) 2 (v10ColState C r 2) (v10RawBranch C r 0)).leftBusy = _
  unfold frozenAdvance; dsimp only
  have he : (frozenEntry (v10RawState C r 0) 2 (v10ColState C r 2)).busy = decide (v10ColState C r 1 ≠ .st2) := by
    unfold frozenEntry; simp [hs0, frozenInit, hc2]
  simp only [Nat.zero_add] at hb
  by_cases hc0 : v10ColState C r 2 = .st0
  · unfold frozenBranches at hb; simp only [hc0, ↓reduceIte, List.mem_singleton] at hb
    rw [hb]; dsimp only; rwa [hc0] at he
  · have ha := ha0 hc0
    have hbr_busy : (v10RawBranch C r 0).busy = (frozenEntry (v10RawState C r 0) 2 (v10ColState C r 2)).busy := by
      unfold frozenBranches at hb; dsimp only at hb
      simp only [hc0, hc2, show (v10RawState C r 0).prev ≠ .st3 from hc1, ↓reduceIte] at hb
      by_cases h22 : (v10RawState C r 0).prev = .st2 ∧ v10ColState C r 2 = .st2
      · simp only [h22.1, h22.2, and_self, ↓reduceIte] at hb
        by_cases he0 : (frozenEntry (v10RawState C r 0) 2 .st2).add = 0
        · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with hEq | hEq | hEq
          · rw [h22.2, hEq]
          · rw [hEq] at ha; dsimp only at ha; omega
          · rw [hEq] at hset60; cases hset60
        · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rw [h22.2, hb]
      · simp only [h22, ↓reduceIte] at hb
        by_cases h1r2 : (v10RawState C r 0).prev = .st1R ∧ v10ColState C r 2 = .st2
        · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb
          by_cases hpp : (v10RawState C r 0).prevPrev = .st2
          · simp only [hpp, ↓reduceIte] at hb
            by_cases he0 : (frozenEntry (v10RawState C r 0) 2 .st2).add = 0
            · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with hEq | hEq
              · rw [h1r2.2, hEq]
              · rw [hEq] at ha; dsimp only at ha; omega
            · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
              rw [h1r2.2, hb]
          · simp only [hpp, ↓reduceIte, List.mem_singleton] at hb
            rw [h1r2.2, hb]
        · simp only [h1r2, ↓reduceIte] at hb
          by_cases h21l : (v10RawState C r 0).prev = .st2 ∧ v10ColState C r 2 = .st1L
          · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with hEq | hEq <;> rw [h21l.2, hEq]
          · simp only [h21l, ↓reduceIte] at hb
            by_cases h1r1l : (v10RawState C r 0).prev = .st1R ∧ v10ColState C r 2 = .st1L
            · simp only [h1r1l.1, h1r1l.2, and_self, ↓reduceIte, List.mem_singleton] at hb
              rw [h1r1l.2, hb]
            · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb
              rw [hb]
    rw [hbr_busy]; exact he

private lemma v10_raw_step_total_jump_of_pipe2 (hS : CleanStrip C r) {k : ℕ}
    (hend : k + 4 ≤ intLen C r) (hp2 : IsPipe2Step C r k)
    (hh6 : (v10RawState C r k).has60 = false) :
    (v10RawState C r (k + 1)).has60 = false := by
  have hb := (v10RawBranch_spec hS hend).1
  obtain ⟨h1, h2, hbud, hx0⟩ := hp2
  have hp : (v10RawState C r k).prev = .st2 := (v10RawState_prev k).trans h1
  have he0 : (frozenEntry (v10RawState C r k) (k + 2) .st2).add = 0 := by
    unfold frozenEntry; simp [hx0, hp]
  unfold frozenBranches at hb; dsimp only at hb
  rw [h2, hp] at hb
  simp only [reduceCtorEq, ite_false, ite_true, and_self, he0, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with hEq | hEq | hEq
  · have := congrArg FrozenBranch.budget hEq; rw [hbud] at this; cases this
  · change (frozenAdvance (v10RawState C r k) (k + 2) (v10ColState C r (k + 2)) (v10RawBranch C r k)).has60 = false
    simp [frozenAdvance, h2, hh6, hEq]
  · have := congrArg FrozenBranch.budget hEq; rw [hbud] at this; cases this

private lemma v10RawState_succ (k : ℕ) :
    v10RawState C r (k + 1) =
      frozenAdvance (v10RawState C r k) (k + 2) (v10ColState C r (k + 2)) (v10RawBranch C r k) := rfl

private lemma frozenBranch_addTele_le_one {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (hc3 : c ≠ .st3) (hp3 : s.prev ≠ .st3)
    (he0 : (frozenEntry s k c).add = 0) : b.addTele ≤ 1 := by
  unfold frozenBranches at hb; dsimp only at hb
  by_cases hc0 : c = .st0
  · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb; rw [hb]; dsimp only; rw [hc0] at he0; omega
  · simp only [hc0, hc3, hp3, ↓reduceIte] at hb
    by_cases h22 : s.prev = .st2 ∧ c = .st2
    · simp only [h22.1, h22.2, and_self, ↓reduceIte] at hb
      rw [h22.2] at he0
      simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> dsimp only <;> first | omega | (split_ifs <;> omega)
    · simp only [h22, ↓reduceIte] at hb
      by_cases h1r2 : s.prev = .st1R ∧ c = .st2
      · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb
        rw [h1r2.2] at he0
        by_cases hpp : s.prevPrev = .st2
        · simp only [hpp, he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> dsimp only <;> omega
        · simp only [hpp, ↓reduceIte, List.mem_singleton] at hb
          rw [hb]; dsimp only; omega
      · simp only [h1r2, ↓reduceIte] at hb
        by_cases h21l : s.prev = .st2 ∧ c = .st1L
        · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
          rw [h21l.2] at he0
          rcases hb with rfl | rfl <;> dsimp only <;> omega
        · simp only [h21l, ↓reduceIte] at hb
          by_cases h1r1l : s.prev = .st1R ∧ c = .st1L
          · simp only [h1r1l.1, h1r1l.2, and_self, ↓reduceIte, List.mem_singleton] at hb
            rw [h1r1l.2] at he0; rw [hb]; dsimp only; omega
          · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb
            rw [hb]; dsimp only; omega

private lemma frozenBranch_atR1_addTele_pos {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (hc0 : c ≠ .st0) (hc3 : c ≠ .st3) (hp3 : s.prev ≠ .st3)
    (har : s.atR.val ≠ 1) (hb_ar : b.atR.val = 1) : 1 ≤ b.addTele := by
  unfold frozenBranches at hb; dsimp only at hb
  simp only [hc0, hc3, hp3, ↓reduceIte] at hb
  by_cases h22 : s.prev = .st2 ∧ c = .st2
  · simp only [h22.1, h22.2, and_self, ↓reduceIte] at hb
    by_cases he0 : (frozenEntry s k .st2).add = 0
    · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simp at hb_ar
      · simp at hb_ar
      · dsimp only; simp [har]
    · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
      rw [hb] at hb_ar; simp at hb_ar
  · simp only [h22, ↓reduceIte] at hb
    by_cases h1r2 : s.prev = .st1R ∧ c = .st2
    · simp only [h1r2.1, h1r2.2, and_self, ↓reduceIte] at hb
      by_cases hpp : s.prevPrev = .st2
      · simp only [hpp, ↓reduceIte] at hb
        by_cases he0 : (frozenEntry s k .st2).add = 0
        · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · simp at hb_ar
          · dsimp only; omega
        · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
          rw [hb] at hb_ar; simp at hb_ar
      · simp only [hpp, ↓reduceIte, List.mem_singleton] at hb
        rw [hb] at hb_ar; simp at hb_ar
    · simp only [h1r2, ↓reduceIte] at hb
      by_cases h21l : s.prev = .st2 ∧ c = .st1L
      · simp only [h21l.1, h21l.2, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · simp at hb_ar
        · split_ifs at hb_ar <;> simp at hb_ar
      · simp only [h21l, ↓reduceIte] at hb
        by_cases h1r1l : s.prev = .st1R ∧ c = .st1L
        · simp only [h1r1l.1, h1r1l.2, and_self, ↓reduceIte, List.mem_singleton] at hb
          rw [hb] at hb_ar; simp at hb_ar
        · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb
          rw [hb] at hb_ar; simp at hb_ar

/-- Branch 1 of `refute_ch2A`: saturation guard holds at every step (`ch2A_table`). -/
private theorem refute_ch2A_normal {cls : Ch2ACls} (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls)
    (hmiss : ch2ACanon cls (intLen C r) = none)
    (hguard_all : ∀ k < intLen C r - 3,
      (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 →
      (v10RawBranch C r k).addTele = 0 → (v10RawBranch C r k).set60 = false) : False := by
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_eq : L = n + 1 := by omega
  have hL_add : L + 3 = intLen C r := by omega
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans htot
  have htot_nz : (v10RawState C r L).total ≠ 0 := by
    cases cls <;> (have h1 := hcls.1; change (v10RawState C r L).total = _ at h1; omega)
  have hflags := cleanStrip_intervalFlags hS (by omega)
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith) hflags
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hinit2 := ch2A_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  have hinit_cnt : Cap2CntInv (frozenInit (effectiveFirst (v10ColState C r 1))) := by
    have hne3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
    cases hc : effectiveFirst (v10ColState C r 1) <;> simp_all [frozenInit, V10ColState.is3, Cap2CntInv]
  have hinit_ag : -1 ≤ (frozenInit (effectiveFirst (v10ColState C r 1))).age := by
    simp [frozenInit]
  have htr_all : ∀ k < L,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2)) :=
    fun k hk => v10_effective_transition_of_total hS (by omega) (htot_all k (by omega))
      (htot_all (k + 1) (by omega)) (hguard_all k hk)
  let sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
  obtain ⟨auxSeq, haux_zero, haux_succ⟩ : ∃ auxSeq : ℕ → ℕ, auxSeq 0 = 0 ∧
      ∀ k, auxSeq (k + 1) =
        if k < n then
          ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
            (v10ColState C r (k + 2)) (v10RawBranch C r k) (auxSeq k)
        else
          ch2A_nextAux n (v10EffectiveState C r 2 n) sF
            (effectiveLast (v10ColState C r (n + 2)))
            (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) (auxSeq k) :=
    ⟨Nat.rec 0 fun k acc =>
      if k < n then
        ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
          (v10ColState C r (k + 2)) (v10RawBranch C r k) acc
      else
        ch2A_nextAux n (v10EffectiveState C r 2 n) sF
          (effectiveLast (v10ColState C r (n + 2)))
          (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) acc,
      rfl, fun _ => rfl⟩
  let ctrl : ℕ → ℕ := fun k =>
    if k ≤ n then ch2A_ctrl k (v10EffectiveState C r 2 k) (auxSeq k)
    else ch2A_ctrl L sF (auxSeq L)
  have hinv : ∀ k ≤ n, ch2A_ctrl k (v10EffectiveState C r 2 k) (auxSeq k) < ch2A_N ∧
      (Cap2CntInv (v10EffectiveState C r 2 k) ∧ -1 ≤ (v10EffectiveState C r 2 k).age ∧ auxSeq k < 3) := by
    intro k hk; induction k with
    | zero =>
      rw [haux_zero, v10_effective_init_eq (htot_all 0 (by omega))]
      exact ⟨hinit2.1, hinit_cnt, hinit_ag, by omega⟩
    | succ j ih =>
      obtain ⟨hlt, hcnt, hag, hax⟩ := ih (by omega)
      have hst := ch2A_step_mem hlt (hno3 (j + 1) (by omega)) hcnt hag hax (htr_all j (by omega))
      have hax_eq : auxSeq (j + 1) = ch2A_nextAux j (v10EffectiveState C r 2 j)
          (v10EffectiveState C r 2 (j + 1)) (v10ColState C r (j + 2)) (v10RawBranch C r j) (auxSeq j) := by
        rw [haux_succ]; simp only [show j < n by omega, ↓reduceIte]
      rw [hax_eq]; exact ⟨hst.1, hst.2.1⟩
  have hfin_eq_L : v10EffectiveState C r 2 L =
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
        (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
    have htr_n := htr_all n (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [hL_eq]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2) (v10ColState C r (n + 2)) := by
    rw [← hfin_eq_L, hL_eq]; exact htr_all n (by omega)
  have hfin_props := finish_last_state_props hfin_raw
  obtain ⟨hlt_n, hcnt_n, hag_n, hax_n⟩ := hinv n le_rfl
  have hfin_step := ch2A_step_mem hlt_n (effectiveLast_ne_st3 (hno3 (n + 1) (by omega)))
    hcnt_n hag_n hax_n hfin_props.1
  have hax_L_eq : auxSeq L = ch2A_nextAux n (v10EffectiveState C r 2 n) sF
      (effectiveLast (v10ColState C r (n + 2)))
      (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) (auxSeq n) := by
    rw [hL_eq, haux_succ]; simp only [lt_self_iff_false, ↓reduceIte]
  have hno60_of_tot1 : ∀ k ≤ L, (v10RawState C r k).total ≤ 1 → (v10RawState C r k).has60 = false := by
    intro k hk hle
    unfold FrozenState.total runDefect at hle
    cases h : (v10RawState C r k).has60
    · rfl
    · simp [h] at hle; omega
  have hz0_raw : (v10RawState C r 0).total = 0 := by
    have hne3 := hno3 0 (by omega)
    cases hc : v10ColState C r 1 <;>
      first | exact absurd hc hne3 | simp [v10RawState, frozenInit, FrozenState.total, runDefect, hc, V10ColState.is3]
  have hage_linear_tot1 : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ L →
      (v10RawState C r k₁).total = 0 → (v10RawState C r (k₁ + 1)).total = 1 →
      (v10RawState C r k₂).total = 1 → IsPipe2Step C r k₁ →
      (v10RawState C r k₂).age = min 3 ((k₂ - (k₁ + 1) : ℕ) : ℤ) := by
    intro k₁ k₂ hk12 hk2L h0 h1 h1_end hp2
    have hage0 := (hp2.age_zero hS (by omega)).1
    have hind : ∀ m, k₁ + 1 ≤ m → m ≤ k₂ → (v10RawState C r m).age = min 3 ((m - (k₁ + 1) : ℕ) : ℤ) := by
      intro m hlo hhi
      induction hlo with
      | refl => simpa using hage0
      | @step j hle ih =>
        have hj_lo : k₁ + 1 ≤ j := hle
        have hj_hi : j + 1 ≤ k₂ := hhi
        have hj1 : (v10RawState C r j).total = 1 := by
          have hlo1 := v10RawState_total_mono hS hj_lo (show j + 3 ≤ intLen C r by omega)
          have hhi1 := v10RawState_total_mono hS (show j ≤ k₂ by omega) (show k₂ + 3 ≤ intLen C r by omega)
          omega
        have hj1' : (v10RawState C r (j + 1)).total = 1 := by
          have hlo1 := v10RawState_total_mono hS (show k₁ + 1 ≤ j + 1 by omega) (show (j + 1) + 3 ≤ intLen C r by omega)
          have hhi1 := v10RawState_total_mono hS hj_hi (show k₂ + 3 ≤ intLen C r by omega)
          omega
        have hstep := v10_raw_same_total_age_step hS (show j + 4 ≤ intLen C r by omega)
          (hno3 (j + 1) (by omega)) (by rw [v10RawState_prev j]; exact hno3 j (by omega))
          (by omega) (by omega) (hno60_of_tot1 j (by omega) (by omega))
          (clean_v10_raw_branch_set60_false_of_le1 hS (show j + 4 ≤ intLen C r by omega) (by omega))
        have hih := ih (by omega)
        change (v10RawState C r (j + 1)).age = min 3 (((j + 1) - (k₁ + 1) : ℕ) : ℤ)
        rw [hstep, hih]; omega
    exact hind k₂ (by omega) le_rfl
  have hage_linear_tot2 : ∀ k₂ m, k₂ + 1 ≤ m → m ≤ L →
      (v10RawState C r k₂).total = 1 → (v10RawState C r (k₂ + 1)).total = 2 →
      IsPipe2Step C r k₂ →
      (v10RawState C r m).age = min 3 ((m - (k₂ + 1) : ℕ) : ℤ) := by
    intro k₂ m hlo hhi h1 h2 hp2
    have hage0 := (hp2.age_zero hS (by omega)).1
    have hh6_k21 : (v10RawState C r (k₂ + 1)).has60 = false :=
      v10_raw_step_total_jump_of_pipe2 hS (by omega) hp2 (hno60_of_tot1 k₂ (by omega) (by omega))
    have hind : ∀ j, k₂ + 1 ≤ j → j ≤ m →
        (v10RawState C r j).age = min 3 ((j - (k₂ + 1) : ℕ) : ℤ) ∧ (v10RawState C r j).has60 = false := by
      intro j hlo' hhi'
      induction hlo' with
      | refl => exact ⟨by simpa using hage0, hh6_k21⟩
      | @step i hle ih =>
        have hi_lo : k₂ + 1 ≤ i := hle
        have hi_hi : i + 1 ≤ m := hhi'
        obtain ⟨hih_ag, hih_60⟩ := ih (by omega)
        have hi2 : (v10RawState C r i).total = 2 := by
          have hlo1 := v10RawState_total_mono hS hi_lo (show i + 3 ≤ intLen C r by omega)
          have hhi1 := htot_all i (by omega); omega
        have hi2' : (v10RawState C r (i + 1)).total = 2 := by
          have hlo1 := v10RawState_total_mono hS (show k₂ + 1 ≤ i + 1 by omega) (show (i + 1) + 3 ≤ intLen C r by omega)
          have hhi1 := htot_all (i + 1) (by omega); omega
        have hsum2 : (v10RawState C r i).rClosed + (v10RawState C r i).rTele = 2 := by
          unfold FrozenState.total runDefect at hi2; simp [hih_60] at hi2; omega
        have hno60_i : (v10RawBranch C r i).set60 = false := by
          by_cases hc0 : v10ColState C r (i + 2) = .st0
          · have hb := (v10RawBranch_spec hS (n := i) (by omega)).1
            rw [hc0] at hb
            unfold frozenBranches at hb; simp only [↓reduceIte, List.mem_singleton] at hb
            rw [hb]
          · have ha0 : (v10RawBranch C r i).addTele = 0 := by
              change (frozenAdvance (v10RawState C r i) (i + 2) (v10ColState C r (i + 2)) (v10RawBranch C r i)).total = 2 at hi2'
              unfold frozenAdvance FrozenState.total runDefect at hi2'
              simp only [hc0, ↓reduceIte] at hi2'
              have : (v10RawState C r i).rClosed + ((v10RawState C r i).rTele + (v10RawBranch C r i).addTele) ≤ 2 := by omega
              omega
            exact hguard_all i (by omega) hsum2 ha0
        have hh6_next : (v10RawState C r (i + 1)).has60 = false := by
          change (frozenAdvance (v10RawState C r i) (i + 2) (v10ColState C r (i + 2)) (v10RawBranch C r i)).has60 = false
          unfold frozenAdvance; simp [hih_60, hno60_i]
        have hstep := v10_raw_same_total_age_step hS (show i + 4 ≤ intLen C r by omega)
          (hno3 (i + 1) (by omega)) (by rw [v10RawState_prev i]; exact hno3 i (by omega))
          (by omega) (by omega) hih_60 hno60_i
        change (v10RawState C r (i + 1)).age = min 3 (((i + 1) - (k₂ + 1) : ℕ) : ℤ) ∧ (v10RawState C r (i + 1)).has60 = false
        exact ⟨by rw [hstep, hih_ag]; omega, hh6_next⟩
    exact (hind m hlo le_rfl).1
  have haux_spec : ∀ k ≤ L,
      ((v10RawState C r k).total = 0 → auxSeq k = 0) ∧
      ((v10RawState C r k).total = 1 →
        (1 ≤ auxSeq k ↔ ∃ k₁ < k, (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧ IsPipe2Step C r k₁) ∧
        (auxSeq k = 2 ↔ ∃ k₁ < k, (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧ IsPipe2Step C r k₁ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2)) ∧
      ((v10RawState C r k).total = 2 →
        (auxSeq k ≠ 0 ↔ ∃ k₁ k₂, k₁ + 3 ≤ k₂ ∧ k₂ < k ∧
          (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧
          (v10RawState C r k₂).total = 1 ∧ (v10RawState C r (k₂ + 1)).total = 2 ∧
          IsPipe2Step C r k₁ ∧ IsPipe2Step C r k₂) ∧
        (auxSeq k = 2 ↔ ∃ k₁ k₂, k₁ + 3 ≤ k₂ ∧ k₂ < k ∧
          (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧
          (v10RawState C r k₂).total = 1 ∧ (v10RawState C r (k₂ + 1)).total = 2 ∧
          IsPipe2Step C r k₁ ∧ IsPipe2Step C r k₂ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2)) := by
    intro k hk; induction k with
    | zero =>
      rw [haux_zero]
      exact ⟨fun _ => rfl, fun h1 => by omega, fun h2 => by omega⟩
    | succ j ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih (by omega)
      have htot_j : (v10EffectiveState C r 2 j).total = (v10RawState C r j).total :=
        v10_effective_state_total (htot_all j (by omega))
      have hage_j : (v10EffectiveState C r 2 j).age = (v10RawState C r j).age :=
        (v10_effective_state_fields (C := C) (r := r) 2 j).2.2.1
      have hlb_j : (v10EffectiveState C r 2 j).leftBusy = (v10RawState C r j).leftBusy :=
        (v10_effective_state_fields (C := C) (r := r) 2 j).1
      set bP2 : Bool := decide ((v10EffectiveState C r 2 j).prev = .st2) &&
        decide ((if j < n then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2))) = .st2) &&
        decide ((if j < n then v10RawBranch C r j else frozenFinishBranch (v10EffectiveState C r 2 j) (v10RawBranch C r j)).budget = .absent) &&
        decide ((v10EffectiveState C r 2 j).inOneX.val = 0)
      have hstep_aux : auxSeq (j + 1) =
          if (v10RawState C r (j + 1)).total = 0 then 0
          else if (v10RawState C r (j + 1)).total = 1 then
            if (v10RawState C r j).total = 0 then (if bP2 = true then (if j = 1 ∧ !(v10RawState C r j).leftBusy then 2 else 1) else 0) else auxSeq j
          else
            if (v10RawState C r j).total = 1 then
              (if 1 ≤ auxSeq j ∧ bP2 = true ∧ 2 ≤ (v10RawState C r j).age then (if auxSeq j = 2 then 2 else 1) else 0)
            else if (v10RawState C r j).total = 2 then auxSeq j else 0 := by
        rw [haux_succ]
        by_cases hjn : j < n
        · have h1 := v10_effective_state_total (C := C) (r := r) (cap := 2) (htot_all (j + 1) (by omega))
          dsimp only [bP2]
          simp only [hjn, ↓reduceIte, ch2A_nextAux, htot_j, h1, hage_j, hlb_j]
        · have hj_eq : j = n := by omega
          subst hj_eq
          have h1 : sF.total = (v10RawState C r (n + 1)).total := by
            rw [hfin_props.2.1, ← hfin_eq_L, hL_eq]
            exact v10_effective_state_total (htot_all (n + 1) (by omega))
          dsimp only [bP2]
          simp only [lt_self_iff_false, ↓reduceIte, ch2A_nextAux, htot_j, h1, hage_j, hlb_j]
      have hp2_j : bP2 = true ↔ IsPipe2Step C r j :=
        v10_isPipe2_iff_bool (C := C) (r := r) (cap := 2) (k := j)
          (if j < n then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2)))
          (if j < n then v10RawBranch C r j else frozenFinishBranch (v10EffectiveState C r 2 j) (v10RawBranch C r j))
          (by split_ifs <;> simp) (by split_ifs <;> simp) (v10RawBranch_spec hS (by omega)).1
      refine ⟨fun h0 => by rw [hstep_aux]; simp [h0], fun h1 => ?_, fun h2 => ?_⟩
      · rw [hstep_aux]; simp only [h1, one_ne_zero, ↓reduceIte]
        by_cases hj0 : (v10RawState C r j).total = 0
        · simp only [hj0, ↓reduceIte]
          have hunique : ∀ k₁ < j + 1, (v10RawState C r k₁).total = 0 → (v10RawState C r (k₁ + 1)).total = 1 → k₁ = j := by
            intro k₁ hk1 h0k h1k; by_contra hne
            have := v10RawState_total_mono hS (show k₁ + 1 ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega
          constructor
          · by_cases hp : IsPipe2Step C r j
            · rw [hp2_j.mpr hp]; simp only [↓reduceIte]
              exact ⟨fun _ => ⟨j, Nat.lt_succ_self _, hj0, h1, hp⟩, fun _ => by split_ifs <;> omega⟩
            · have hpf : bP2 = false := by
                cases hb : bP2; rfl; exact absurd (hp2_j.mp hb) hp
              rw [hpf]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun h => by omega, fun ⟨k₁, hk1, h0k, h1k, hpk⟩ => absurd (hunique k₁ hk1 h0k h1k ▸ hpk) hp⟩
          · by_cases hp : IsPipe2Step C r j
            · rw [hp2_j.mpr hp]; simp only [↓reduceIte]
              by_cases hj1 : j = 1
              · subst hj1
                have hlb1 : (!(v10RawState C r 1).leftBusy) = true ↔ v10ColState C r 1 = .st2 := by
                  rw [v10_raw_branch_at_k0_busy hS (by omega) hj0 (hno3 0 (by omega)) (hno3 1 (by omega))]
                  cases v10ColState C r 1 <;> decide
                simp only [true_and]
                constructor
                · intro h2v
                  have hlt : (!(v10RawState C r 1).leftBusy) = true := by split_ifs at h2v with h; exact h; omega
                  exact ⟨1, by omega, hj0, h1, hp, rfl, hlb1.mp hlt⟩
                · rintro ⟨k₁, hk1, h0k, h1k, _, rfl, hc1⟩
                  have hlt := hlb1.mpr hc1
                  simp [hlt]
              · simp only [hj1, false_and, ↓reduceIte]
                exact ⟨fun h => by omega, fun ⟨k₁, hk1, h0k, h1k, _, hk1_eq, _⟩ => absurd (hunique k₁ hk1 h0k h1k ▸ hk1_eq) hj1⟩
            · have hpf : bP2 = false := by
                cases hb : bP2; rfl; exact absurd (hp2_j.mp hb) hp
              rw [hpf]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun h => by omega, fun ⟨k₁, hk1, h0k, h1k, hpk, _, _⟩ => absurd (hunique k₁ hk1 h0k h1k ▸ hpk) hp⟩
        · have hj1 : (v10RawState C r j).total = 1 := by
            have hmon := v10RawState_total_mono hS (show j ≤ j + 1 by omega) (show (j + 1) + 3 ≤ intLen C r by omega)
            omega
          simp only [hj0, ↓reduceIte]
          obtain ⟨ih1a, ih1b⟩ := ih1 hj1
          rw [ih1a, ih1b]
          constructor
          · constructor
            · rintro ⟨k₁, hk1, h0k, h1k, hp⟩; exact ⟨k₁, by omega, h0k, h1k, hp⟩
            · rintro ⟨k₁, hk1, h0k, h1k, hp⟩
              have hne : k₁ ≠ j := fun h => hj0 (h ▸ h0k)
              exact ⟨k₁, by omega, h0k, h1k, hp⟩
          · constructor
            · rintro ⟨k₁, hk1, h0k, h1k, hp, e1, e2⟩; exact ⟨k₁, by omega, h0k, h1k, hp, e1, e2⟩
            · rintro ⟨k₁, hk1, h0k, h1k, hp, e1, e2⟩
              have hne : k₁ ≠ j := fun h => hj0 (h ▸ h0k)
              exact ⟨k₁, by omega, h0k, h1k, hp, e1, e2⟩
      · rw [hstep_aux]; simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        by_cases hj1 : (v10RawState C r j).total = 1
        · simp only [hj1, ↓reduceIte]
          obtain ⟨ih1a, ih1b⟩ := ih1 hj1
          have hunique2 : ∀ k₂ < j + 1, (v10RawState C r k₂).total = 1 → (v10RawState C r (k₂ + 1)).total = 2 → k₂ = j := by
            intro k₂ hk2 h1k h2k; by_contra hne
            have := v10RawState_total_mono hS (show k₂ + 1 ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega
          constructor
          · constructor
            · intro hnz
              have hcond : 1 ≤ auxSeq j ∧ bP2 = true ∧ 2 ≤ (v10RawState C r j).age := by
                by_contra hnc; rw [ite_eq_right hnc] at hnz; exact hnz rfl
              obtain ⟨k₁, hk1, h0k, h1k, hp1⟩ := ih1a.mp hcond.1
              have hp2 := hp2_j.mp hcond.2.1
              have hag := hage_linear_tot1 k₁ j hk1 (by omega) h0k h1k hj1 hp1
              exact ⟨k₁, j, by omega, Nat.lt_succ_self _, h0k, h1k, hj1, h2, hp1, hp2⟩
            · rintro ⟨k₁, k₂, h12, hk2, h0k, h1k, h1k2, h2k2, hp1, hp2⟩
              have hk2_eq := hunique2 k₂ hk2 h1k2 h2k2; subst hk2_eq
              have hax1 := ih1a.mpr ⟨k₁, by omega, h0k, h1k, hp1⟩
              have hag := hage_linear_tot1 k₁ k₂ (by omega) (by omega) h0k h1k hj1 hp1
              have hcond : 1 ≤ auxSeq k₂ ∧ bP2 = true ∧ 2 ≤ (v10RawState C r k₂).age :=
                ⟨hax1, hp2_j.mpr hp2, by rw [hag]; omega⟩
              rw [ite_eq_left hcond]; split_ifs <;> decide
          · constructor
            · intro heq2
              have hcond : 1 ≤ auxSeq j ∧ bP2 = true ∧ 2 ≤ (v10RawState C r j).age := by
                by_contra hnc; rw [ite_eq_right hnc] at heq2; cases heq2
              rw [ite_eq_left hcond] at heq2
              have hax2 : auxSeq j = 2 := by split_ifs at heq2 with h; exact h; cases heq2
              obtain ⟨k₁, hk1, h0k, h1k, hp1, e1, e2⟩ := ih1b.mp hax2
              have hp2 := hp2_j.mp hcond.2.1
              have hag := hage_linear_tot1 k₁ j hk1 (by omega) h0k h1k hj1 hp1
              exact ⟨k₁, j, by omega, Nat.lt_succ_self _, h0k, h1k, hj1, h2, hp1, hp2, e1, e2⟩
            · rintro ⟨k₁, k₂, h12, hk2, h0k, h1k, h1k2, h2k2, hp1, hp2, e1, e2⟩
              have hk2_eq := hunique2 k₂ hk2 h1k2 h2k2; subst hk2_eq
              have hax2 := ih1b.mpr ⟨k₁, by omega, h0k, h1k, hp1, e1, e2⟩
              have hag := hage_linear_tot1 k₁ k₂ (by omega) (by omega) h0k h1k hj1 hp1
              have hcond : 1 ≤ auxSeq k₂ ∧ bP2 = true ∧ 2 ≤ (v10RawState C r k₂).age :=
                ⟨by omega, hp2_j.mpr hp2, by rw [hag]; omega⟩
              rw [ite_eq_left hcond, ite_eq_left hax2]
        · simp only [hj1, ↓reduceIte]
          by_cases hj0 : (v10RawState C r j).total = 0
          · simp only [hj0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
            constructor
            · exact ⟨(fun h => absurd rfl h), (fun ⟨k₁, k₂, h12, hk2, _, _, h1k2, _, _, _⟩ => by
                have := v10RawState_total_mono hS (show k₂ ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega)⟩
            · exact ⟨(fun h => by cases h), (fun ⟨k₁, k₂, h12, hk2, _, _, h1k2, _, _, _, _, _⟩ => by
                have := v10RawState_total_mono hS (show k₂ ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega)⟩
          · have hj2 : (v10RawState C r j).total = 2 := by have := htot_all j (by omega); omega
            simp only [hj2, ↓reduceIte]
            obtain ⟨ih2a, ih2b⟩ := ih2 hj2
            rw [ih2a, ih2b]
            constructor
            · constructor
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩; exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩
                have hne : k₂ ≠ j := fun h => by rw [h] at c; omega
                exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩
            · constructor
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f, g, h⟩; exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f, g, h⟩
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f, g, h⟩
                have hne : k₂ ≠ j := fun h => by rw [h] at c; omega
                exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f, g, h⟩
  have htot_sF : sF.total = (v10RawState C r L).total := by
    rw [hfin_props.2.1, ← hfin_eq_L]; exact v10_effective_state_total (htot_all L le_rfl)
  have hfl_L := v10_effective_state_flanks (C := C) (r := r) (cap := 2) (n := L) (cols := L + 1) (htot_all L le_rfl)
  have hlf_sF : (!sF.leftBusy) = (v10RawState C r L).leftFree (intLen C r - 2) := by
    have h1 : (v10RawState C r L).leftFree (intLen C r - 2) = !(v10RawState C r L).leftBusy := by
      unfold FrozenState.leftFree; simp [show 2 ≤ intLen C r - 2 by omega]
    rw [h1, hfin_props.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 2 L).1]
  have hrf_sF : (decide (sF.prev = .st2) && (decide (sF.total = 0) || decide (2 ≤ sF.age))) =
      (v10RawState C r L).rightFree (intLen C r - 2) := by
    have hcols : intLen C r - 2 = L + 1 := by omega
    rw [hcols, ← hfl_L.2, hfin_eq_L]
    unfold FrozenState.rightFree
    rw [decide_eq_true (show 2 ≤ L + 1 by omega), Bool.true_and, decide_eq_decide.mpr hfin_props.2.2.2.2.1,
      hfin_props.2.1, hfin_props.2.2.2.1]
  have hage_sF : sF.age = (v10RawState C r L).age := by
    rw [hfin_props.2.2.2.1, ← hfin_eq_L]; exact (v10_effective_state_fields (C := C) (r := r) 2 L).2.2.1
  have hprev2_sF : sF.prev = .st2 ↔ v10ColState C r (intLen C r - 2) = .st2 := by
    rw [hfin_props.2.2.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 2 L).2.2.2.2.2,
      v10RawState_prev L, show L + 1 = intLen C r - 2 by omega]
  have hcls_eq : cls = ch2A_clsOf L sF (auxSeq L) := by
    unfold ch2A_clsOf; dsimp only
    have hprev2_dec : decide (sF.prev = .st2) = decide (v10ColState C r (intLen C r - 2) = .st2) :=
      decide_eq_decide.mpr hprev2_sF
    rw [hrf_sF, hlf_sF, htot_sF, hage_sF, hprev2_dec]
    have hd2b_iff : (v10RawState C r L).total = 2 →
        (auxSeq L ≠ 0 ↔ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂) ∧
        (auxSeq L = 2 ↔ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2) := fun ht2 => by
      obtain ⟨ha, hb⟩ := (haux_spec L le_rfl).2.2 ht2
      refine ⟨ha.trans ⟨fun ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩ => ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩,
        fun ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩ => ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩⟩,
        hb.trans ⟨fun ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f, g, h⟩ => ⟨k₁, k₂, ⟨h12, by omega, a, b, c, d, e, f⟩, g, h⟩,
          fun ⟨k₁, k₂, ⟨h12, hk2, a, b, c, d, e, f⟩, g, h⟩ => ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f, g, h⟩⟩⟩
    have huniq_d2b : ∀ {k₁ k₂ k₁' k₂'}, V10Ch2AD2b C r k₁ k₂ → V10Ch2AD2b C r k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂' := by
      intro a1 a2 b1 b2 ha hb
      obtain ⟨ha12, ha2L, ha0, ha1, ha1', ha2', _, _⟩ := ha
      obtain ⟨hb12, hb2L, hb0, hb1, hb1', hb2', _, _⟩ := hb
      constructor
      · by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have hmon := v10RawState_total_mono hS (show a1 + 1 ≤ b1 by omega) (show b1 + 3 ≤ intLen C r by omega); omega
        · have hmon := v10RawState_total_mono hS (show b1 + 1 ≤ a1 by omega) (show a1 + 3 ≤ intLen C r by omega); omega
      · by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have hmon := v10RawState_total_mono hS (show a2 + 1 ≤ b2 by omega) (show b2 + 3 ≤ intLen C r by omega); omega
        · have hmon := v10RawState_total_mono hS (show b2 + 1 ≤ a2 by omega) (show a2 + 3 ≤ intLen C r by omega); omega
    have hisR1_iff : ∀ {k₁ k₂}, V10Ch2AD2b C r k₁ k₂ →
        ((decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = true ↔
          5 ≤ intLen C r ∧ k₂ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2) := by
      intro k₁ k₂ hd2b
      obtain ⟨_, hk2L, _, _, h1_2, h2_2, _, hp2_2⟩ := hd2b
      have hag := hage_linear_tot2 k₂ L (by omega) le_rfl h1_2 h2_2 hp2_2
      simp only [Bool.and_eq_true, decide_eq_true_eq, hag]
      constructor
      · rintro ⟨⟨h2L, hag1⟩, hst2⟩; exact ⟨by omega, by omega, hst2⟩
      · rintro ⟨h5, hk2e, hst2⟩; exact ⟨⟨by omega, by omega⟩, hst2⟩
    unfold Ch2AClsMatches at hcls; dsimp only at hcls
    rw [show v10RawState C r (intLen C r - 3) = v10RawState C r L from rfl] at hcls
    cases cls with
    | r01 =>
      have h1 : (v10RawState C r L).total = 1 := hcls.1
      simp [h1]
    | mid_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | R_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | L_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | LR_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | mid_d2b =>
      obtain ⟨ht2, hlf, hrf, hd⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr hd
      simp [ht2, hax_nz, hlf, hrf]
    | R_d2b_1tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hr1t := (hisR1_iff hd).mpr hr1
      simp [ht2, hax_nz, hlf, hrf, hr1t]
    | R_d2b_02tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hr1f : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = false := by
        cases h : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2))
        · rfl
        · exact absurd ((hisR1_iff hd).mp h) hnr1
      simp [ht2, hax_nz, hlf, hrf, hr1f]
    | L_d2b_1tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hl1⟩ := hcls
      have hax2 : auxSeq L = 2 := (hd2b_iff ht2).2.mpr ⟨k₁, k₂, hd, hl1⟩
      simp [ht2, hax2, hlf, hrf]
    | L_d2b_02tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnl1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hax_ne2 : auxSeq L ≠ 2 := fun h2 => by
        obtain ⟨k₁', k₂', hd', hl1'⟩ := (hd2b_iff ht2).2.mp h2
        obtain ⟨rfl, rfl⟩ := huniq_d2b hd hd'; exact hnl1 hl1'
      simp [ht2, hax_nz, hax_ne2, hlf, hrf]
    | LR_d2b_TT =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hl1, hr1⟩ := hcls
      have hax2 : auxSeq L = 2 := (hd2b_iff ht2).2.mpr ⟨k₁, k₂, hd, hl1⟩
      have hr1t := (hisR1_iff hd).mpr hr1
      simp [ht2, hax2, hlf, hrf, hr1t]
    | LR_d2b_TF =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hl1, hnr1⟩ := hcls
      have hax2 : auxSeq L = 2 := (hd2b_iff ht2).2.mpr ⟨k₁, k₂, hd, hl1⟩
      have hr1f : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = false := by
        cases h : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2))
        · rfl
        · exact absurd ((hisR1_iff hd).mp h) hnr1
      simp [ht2, hax2, hlf, hrf, hr1f]
    | LR_d2b_FT =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnl1, hr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hax_ne2 : auxSeq L ≠ 2 := fun h2 => by
        obtain ⟨k₁', k₂', hd', hl1'⟩ := (hd2b_iff ht2).2.mp h2
        obtain ⟨rfl, rfl⟩ := huniq_d2b hd hd'; exact hnl1 hl1'
      have hr1t := (hisR1_iff hd).mpr hr1
      simp [ht2, hax_nz, hax_ne2, hlf, hrf, hr1t]
    | LR_d2b_FF =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnl1, hnr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hax_ne2 : auxSeq L ≠ 2 := fun h2 => by
        obtain ⟨k₁', k₂', hd', hl1'⟩ := (hd2b_iff ht2).2.mp h2
        obtain ⟨rfl, rfl⟩ := huniq_d2b hd hd'; exact hnl1 hl1'
      have hr1f : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = false := by
        cases h : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2))
        · rfl
        · exact absurd ((hisR1_iff hd).mp h) hnr1
      simp [ht2, hax_nz, hax_ne2, hlf, hrf, hr1f]
  have hclose : closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
      sF.prev.hasL sF.merged sF.prev.is3 false 0 (ch2A_table.poolAt (ch2A_ctrl L sF (auxSeq L))))) true 0 = true :=
    ch2A_close (by rw [hax_L_eq, hL_eq]; exact hfin_step.1) (by omega)
      hfin_step.2.1.1 (by rw [htot_sF]; exact htot_nz) hfin_step.2.1.2.1
      (by rw [hax_L_eq]; exact hfin_step.2.1.2.2) hcls_eq (by rw [hL_add]; exact hmiss)
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
    (by simpa [cycShift_zero_eq] using hreal)
    (cap := 2) ch2A_table ch2A_closedOK ctrl
    (fun k hk => by
      simp only [cycShift_zero_eq] at hk ⊢
      obtain ⟨hlt_k, hcnt_k, hag_k, hax_k⟩ := hinv k (by omega)
      have he := (ch2A_step_mem hlt_k (hno3 (k + 1) (by omega)) hcnt_k hag_k hax_k (htr_all k (by omega))).2.2
      have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
          (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
        frozenNormalize_params 2 _ _ _
      rw [hp_eq] at he
      have haxk : auxSeq (k + 1) = ch2A_nextAux k (v10EffectiveState C r 2 k)
          (v10EffectiveState C r 2 (k + 1)) (v10ColState C r (k + 2)) (v10RawBranch C r k) (auxSeq k) := by
        rw [haux_succ]; simp only [show k < n by omega, ↓reduceIte]
      simpa only [ctrl, show k ≤ n by omega, show k + 1 ≤ n by omega, ↓reduceIte, haxk] using he)
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def, ctrl, le_rfl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      rw [hax_L_eq, hL_eq]; exact hfin_step.2.2)
    _ hclose
    ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
     fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
        ctrl, Nat.zero_le, ↓reduceIte, haux_zero, v10_effective_init_eq (htot_all 0 (by omega))]
      exact hinit2.2⟩
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def, ctrl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      exact poolLeBool_dp13_refl_loc _)

private structure Ch2ASkipKbFacts {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (kb : ℕ) : Prop where
  hkb_lt : kb < intLen C r - 3
  hkb_ge2 : 2 ≤ kb
  hL_tot2 : (v10RawState C r (intLen C r - 3)).total = 2
  hkb_m2_tot0 : (v10RawState C r (kb - 2)).total = 0
  hkb_prev : (v10RawState C r kb).prev = .st2
  hkb_c2 : v10ColState C r (kb + 2) = .st2
  hrc_m1 : (v10RawState C r (kb - 1)).rClosed = 0
  hrt_m1 : (v10RawState C r (kb - 1)).rTele = 1
  hh6_m1 : (v10RawState C r (kb - 1)).has60 = false
  har_m1 : (v10RawState C r (kb - 1)).atR.val = 0
  hp2_m1 : (v10RawState C r (kb - 1)).prev = .st2
  hmg_m1 : (v10RawState C r (kb - 1)).merged = false
  hbud_m1 : (v10RawBranch C r (kb - 1)).budget = .three
  huS_m1 : (v10RawBranch C r (kb - 1)).uS = false
  huR_m1 : (v10RawBranch C r (kb - 1)).uR = false
  hcl_m1 : (v10RawBranch C r (kb - 1)).closeNow = false
  hlb_kb : (v10RawState C r kb).leftBusy = ((v10RawState C r (kb - 1)).leftBusy || decide (kb + 1 < 4))
  hlb_kb1 : (v10RawState C r (kb + 1)).leftBusy = (v10RawState C r kb).leftBusy
  hkb1_eq : v10EffectiveState C r 2 (kb + 1) = ch2ASkip_s3Of (v10RawState C r (kb + 1)).leftBusy
  hbr_kb_eq : v10RawBranch C r kb =
    { budget := .three, addTele := 0, set60 := true, age := 0,
      busy := (frozenEntry (v10RawState C r kb) (kb + 2) .st2).busy || decide (kb + 2 < 4), atR := 0 }
  hpost_guard : ∀ j, kb + 1 ≤ j → j < intLen C r - 3 →
    (v10RawState C r j).rClosed + (v10RawState C r j).rTele = 2 →
    (v10RawBranch C r j).addTele = 0 → (v10RawBranch C r j).set60 = false
  hnd2b : ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂

private lemma ch2A_skip_kb_facts (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hno2b : (v10RawState C r (intLen C r - 3)).total = 2 →
      ¬ ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total)
    (hbad : ∃ k < intLen C r - 3,
      (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 ∧
      (v10RawBranch C r k).addTele = 0 ∧ (v10RawBranch C r k).set60 = true) :
    ∃ kb, Ch2ASkipKbFacts C r kb := by
  classical
  set L := intLen C r - 3
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans htot
  let badP : ℕ → Prop := fun k => k < L ∧
    (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 ∧
    (v10RawBranch C r k).addTele = 0 ∧ (v10RawBranch C r k).set60 = true
  have hex_bad : ∃ k, badP k := by
    obtain ⟨k, hk, hsum, ha, h6⟩ := hbad; exact ⟨k, hk, hsum, ha, h6⟩
  set kb := Nat.find hex_bad
  have hkb_spec : badP kb := Nat.find_spec hex_bad
  obtain ⟨hkb_lt, hkb_sum, hkb_a0, hkb_60⟩ := hkb_spec
  have hkb_br := frozenBranches_set60_addTele_zero (v10RawBranch_spec hS (n := kb) (by omega)).1 hkb_a0 hkb_60
  have hkb_tot2 : (v10RawState C r kb).total = 2 := by
    have hle := htot_all kb (by omega)
    unfold FrozenState.total runDefect at hle ⊢; omega
  have hL_tot2 : (v10RawState C r L).total = 2 := by
    have h1 := v10RawState_total_mono hS (show kb ≤ L by omega) (by omega); omega
  have hkb_2b : IsTwoBangStep C r kb := by
    have hbr_r := (v10RawBranch_spec hS (n := kb) (by omega)).2
    have hcol1 : v10ColState C r (kb + 1) = .st2 := (v10RawState_prev kb).symm.trans hkb_br.1
    have hcol2 : v10ColState C r (kb + 2) = .st2 := hkb_br.2.1
    have hbud3 : (v10RouteAt C r (kb + 1)).budget = .three := by
      rw [← hbr_r]; exact hkb_br.2.2.2
    unfold v10RouteAt at hbud3
    simp only [hcol1, hcol2, and_self, ↓reduceIte] at hbud3
    by_cases hm : MergedAt C r (kb + 1)
    · simp only [hm, ↓reduceIte] at hbud3
      by_cases hle2 : (mergedExternal C r (kb + 1)).card ≤ 2
      · simp [hle2] at hbud3
      · have hle3 := mergedExternal_le_three hS (by omega : 1 ≤ kb + 1) (by omega) hm
        exact ⟨by omega, hcol1, hcol2, hm, by omega⟩
    · simp [hm] at hbud3
  have hkb_ge2 : 2 ≤ kb := by
    by_contra hlt2
    have hcases : kb = 0 ∨ kb = 1 := by omega
    rcases hcases with h0 | h1
    · have : (v10RawState C r 0).atR.val = 0 := rfl
      rw [h0] at hkb_br; omega
    · rw [h1] at hkb_sum hkb_br
      have hb0 := (v10RawBranch_spec hS (n := 0) (by omega)).1
      have hs0 : v10RawState C r 0 = frozenInit (v10ColState C r 1) := rfl
      have hne3_0 := hno3 0 (by omega)
      have hne3_1 := hno3 1 (by omega)
      have hsum0 : (v10RawState C r 0).rClosed = 0 ∧ (v10RawState C r 0).rTele = 0 := by
        simp [hs0, frozenInit, hne3_0]
      have hh60 : (v10RawState C r 0).has60 = false := by
        cases h : v10ColState C r 1 <;> simp_all [frozenInit, V10ColState.is3]
      have hsum1 : (v10RawBranch C r 0).addTele = 2 := by
        rw [v10RawState_succ 0] at hkb_sum; unfold frozenAdvance at hkb_sum
        by_cases hc0 : v10ColState C r 2 = .st0
        · simp only [hc0, ↓reduceIte, FrozenState.total, runDefect, hsum0.1, hsum0.2, hh60,
            Nat.add_zero, Bool.false_eq_true, max_self] at hkb_sum
          omega
        · simp only [hc0, ↓reduceIte, hsum0.1, hsum0.2, zero_add] at hkb_sum; exact hkb_sum
      have he0 : (frozenEntry (v10RawState C r 0) 2 (v10ColState C r 2)).add = 0 := by
        unfold frozenEntry; simp [hs0, frozenInit, hne3_1]
      have hle1 := frozenBranch_addTele_le_one hb0 hne3_1 (by simpa [hs0, frozenInit] using hne3_0) he0
      omega
  have hkb_m2_tot0 : (v10RawState C r (kb - 2)).total = 0 := by
    by_contra hnz
    exact hno2b hL_tot2 ⟨kb, hkb_2b, hkb_ge2, by omega⟩
  have hkb_eq : kb = (kb - 1) + 1 := by omega
  have hkm1_eq : kb - 1 = (kb - 2) + 1 := by omega
  have hbr_m1 := (v10RawBranch_spec hS (n := kb - 1) (by omega)).1
  have hbr_m2 := (v10RawBranch_spec hS (n := kb - 2) (by omega)).1
  have hc_kb : v10ColState C r ((kb - 1) + 2) = .st2 := by
    rw [show (kb - 1) + 2 = kb + 1 by omega]; exact (v10RawState_prev kb).symm.trans hkb_br.1
  have hstep_kb : v10RawState C r kb = frozenAdvance (v10RawState C r (kb - 1)) ((kb - 1) + 2)
      .st2 (v10RawBranch C r (kb - 1)) := by
    conv_lhs => rw [hkb_eq, v10RawState_succ]
    rw [hc_kb]
  have hatR1 : (v10RawBranch C r (kb - 1)).atR.val = 1 := by
    have := congrArg (fun x => x.atR.val) hstep_kb
    simp only [frozenAdvance, reduceCtorEq, ↓reduceIte] at this
    omega
  have hne3_m1 : (v10RawState C r (kb - 1)).prev ≠ .st3 := by
    rw [v10RawState_prev (kb - 1)]; exact hno3 (kb - 1) (by omega)
  have htwo :
      ((v10RawState C r (kb - 1)).prev = .st2 ∧ (v10RawState C r (kb - 1)).atR.val ≠ 1 ∧
        (frozenEntry (v10RawState C r (kb - 1)) ((kb - 1) + 2) .st2).add = 0 ∧
        v10RawBranch C r (kb - 1) =
          { budget := .three, addTele := 1, set60 := true, age := 0,
            busy := (frozenEntry (v10RawState C r (kb - 1)) ((kb - 1) + 2) .st2).busy || decide ((kb - 1) + 2 < 4),
            atR := 1 }) ∨
      ((v10RawState C r (kb - 1)).prev = .st1R ∧ (v10RawState C r (kb - 1)).prevPrev = .st2 ∧
        (frozenEntry (v10RawState C r (kb - 1)) ((kb - 1) + 2) .st2).add = 0 ∧
        v10RawBranch C r (kb - 1) =
          { budget := .three, addTele := 1, age := -1,
            busy := (frozenEntry (v10RawState C r (kb - 1)) ((kb - 1) + 2) .st2).busy || decide ((kb - 1) + 2 < 5),
            atR := 1 }) := by
    rw [hc_kb] at hbr_m1
    unfold frozenBranches at hbr_m1; dsimp only at hbr_m1
    simp only [hne3_m1, reduceCtorEq, ↓reduceIte] at hbr_m1
    by_cases h22 : (v10RawState C r (kb - 1)).prev = .st2
    · simp only [h22, and_self, ↓reduceIte] at hbr_m1
      by_cases he0 : (frozenEntry (v10RawState C r (kb - 1)) ((kb - 1) + 2) .st2).add = 0
      · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbr_m1
        rcases hbr_m1 with hEq | hEq | hEq
        · rw [hEq] at hatR1; simp at hatR1
        · rw [hEq] at hatR1; simp at hatR1
        · have har_ne : (v10RawState C r (kb - 1)).atR.val ≠ 1 := by
            intro h1; rw [hEq] at hatR1; simp [h1] at hatR1
          left; refine ⟨h22, har_ne, he0, ?_⟩
          simpa [har_ne] using hEq
      · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hbr_m1
        rw [hbr_m1] at hatR1; simp at hatR1
    · simp only [h22, false_and, ↓reduceIte] at hbr_m1
      by_cases h1r : (v10RawState C r (kb - 1)).prev = .st1R
      · simp only [h1r, and_self, ↓reduceIte] at hbr_m1
        by_cases hpp2 : (v10RawState C r (kb - 1)).prevPrev = .st2
        · simp only [hpp2, ↓reduceIte] at hbr_m1
          by_cases he0 : (frozenEntry (v10RawState C r (kb - 1)) ((kb - 1) + 2) .st2).add = 0
          · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbr_m1
            rcases hbr_m1 with hEq | hEq
            · rw [hEq] at hatR1; simp at hatR1
            · exact Or.inr ⟨h1r, hpp2, he0, hEq⟩
          · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hbr_m1
            rw [hbr_m1] at hatR1; simp at hatR1
        · simp only [hpp2, ↓reduceIte, List.mem_singleton] at hbr_m1
          rw [hbr_m1] at hatR1; simp at hatR1
      · simp only [h1r, false_and, ↓reduceIte, List.mem_singleton] at hbr_m1
        rw [hbr_m1] at hatR1; simp at hatR1
  have hkb_m1_props :
      (v10RawState C r (kb - 1)).rClosed = 0 ∧
      (v10RawState C r (kb - 1)).rTele = 1 ∧
      (v10RawState C r (kb - 1)).has60 = false ∧
      (v10RawState C r (kb - 1)).atR.val = 0 ∧
      (v10RawState C r (kb - 1)).prev = .st2 ∧
      (v10RawState C r (kb - 1)).merged = false ∧
      (v10RawBranch C r (kb - 1)).budget = .three ∧
      (v10RawBranch C r (kb - 1)).uS = false ∧
      (v10RawBranch C r (kb - 1)).uR = false ∧
      (v10RawBranch C r (kb - 1)).closeNow = false ∧
      (v10RawState C r kb).leftBusy = ((v10RawState C r (kb - 1)).leftBusy || decide (kb + 1 < 4)) := by
    rcases htwo with ⟨hp2, har_ne, he0, hbr_eq⟩ | ⟨hp1r, hpp2, he0, hbr_eq⟩
    · have hsum_m1 : (v10RawState C r (kb - 1)).rClosed + (v10RawState C r (kb - 1)).rTele = 1 := by
        rw [hstep_kb] at hkb_sum; unfold frozenAdvance at hkb_sum
        simp only [reduceCtorEq, ↓reduceIte, hbr_eq] at hkb_sum; omega
      have hm2_rc : (v10RawState C r (kb - 2)).rClosed = 0 := by unfold FrozenState.total at hkb_m2_tot0; omega
      have hm2_rt : (v10RawState C r (kb - 2)).rTele = 0 := by unfold FrozenState.total runDefect at hkb_m2_tot0; omega
      have hm2_60 : (v10RawState C r (kb - 2)).has60 = false := by
        unfold FrozenState.total runDefect at hkb_m2_tot0
        cases h : (v10RawState C r (kb - 2)).has60; · rfl
        · simp [h] at hkb_m2_tot0
      have hc_m1 : v10ColState C r ((kb - 2) + 2) = .st2 := by
        rw [show (kb - 2) + 2 = (kb - 1) + 1 by omega]; exact (v10RawState_prev (kb - 1)).symm.trans hp2
      have hstep_m1 : v10RawState C r (kb - 1) =
          frozenAdvance (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2)) := by
        conv_lhs => rw [hkm1_eq, v10RawState_succ]
        rw [hc_m1]
      have hrc_m1 : (v10RawState C r (kb - 1)).rClosed = 0 := by
        rw [hstep_m1]; unfold frozenAdvance; simp [hm2_rc]
      have hrt_m1 : (v10RawState C r (kb - 1)).rTele = 1 := by omega
      have hbr_m2' : v10RawBranch C r (kb - 2) ∈ frozenBranches (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st2 := by
        rwa [hc_m1] at hbr_m2
      have hadd_m2 : (v10RawBranch C r (kb - 2)).addTele = 1 := by
        have := congrArg FrozenState.rTele hstep_m1
        simp only [frozenAdvance, reduceCtorEq, ↓reduceIte, hm2_rt, zero_add] at this; omega
      have hne3_m2 : (v10RawState C r (kb - 2)).prev ≠ .st3 := by
        rw [v10RawState_prev (kb - 2)]; exact hno3 (kb - 2) (by omega)
      have hbm2_props : (v10RawBranch C r (kb - 2)).set60 = false ∧
          (v10RawBranch C r (kb - 2)).atR.val = 0 ∧
          (v10RawBranch C r (kb - 2)).budget = .absent := by
        have har_m2 : (v10RawBranch C r (kb - 2)).atR.val ≠ 1 := by
          intro h1; have := congrArg (fun x => x.atR.val) hstep_m1
          simp only [frozenAdvance, reduceCtorEq, ↓reduceIte, h1] at this; exact har_ne this
        unfold frozenBranches at hbr_m2'; dsimp only at hbr_m2'
        simp only [hne3_m2, reduceCtorEq, ↓reduceIte] at hbr_m2'
        by_cases h22 : (v10RawState C r (kb - 2)).prev = .st2
        · simp only [h22, and_self, ↓reduceIte] at hbr_m2'
          by_cases he2 : (frozenEntry (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st2).add = 0
          · simp only [he2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbr_m2'
            rcases hbr_m2' with hEq | hEq | hEq
            · rw [hEq] at hadd_m2; dsimp only at hadd_m2; omega
            · rw [hEq]; exact ⟨rfl, rfl, rfl⟩
            · exfalso
              have hm2_ar : (v10RawState C r (kb - 2)).atR.val ≠ 1 := by
                intro h1; rw [hEq] at hadd_m2; simp [h1] at hadd_m2
              rw [hEq] at har_m2; simp [hm2_ar] at har_m2
          · exfalso
            have hx0 : (v10RawState C r (kb - 2)).inOneX = 0 := by
              by_contra hne
              have hv := v10RawState_oneXValid (C := C) (r := r) (kb - 2) (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz))
              rw [h22] at hv; cases hv
            apply he2; unfold frozenEntry; simp [hx0, h22]
        · simp only [h22, false_and, ↓reduceIte] at hbr_m2'
          by_cases h1r : (v10RawState C r (kb - 2)).prev = .st1R
          · simp only [h1r, and_self, ↓reduceIte] at hbr_m2'
            have hx0 : (v10RawState C r (kb - 2)).inOneX = 0 := by
              by_contra hne
              have hv := v10RawState_oneXValid (C := C) (r := r) (kb - 2) (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz))
              rw [h1r] at hv; cases hv
            have he2' : (frozenEntry (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st2).add = 0 := by
              unfold frozenEntry; simp [hx0, h1r]
            by_cases hpp2' : (v10RawState C r (kb - 2)).prevPrev = .st2
            · simp only [hpp2', he2', ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbr_m2'
              rcases hbr_m2' with hEq | hEq
              · rw [hEq] at hadd_m2; dsimp only at hadd_m2; omega
              · rw [hEq] at har_m2; simp at har_m2
            · simp only [hpp2', ↓reduceIte, List.mem_singleton] at hbr_m2'
              rw [hbr_m2'] at hadd_m2; dsimp only at hadd_m2; omega
          · simp only [h1r, false_and, ↓reduceIte, List.mem_singleton] at hbr_m2'
            rw [hbr_m2']; exact ⟨rfl, rfl, rfl⟩
      have hh6_m1 : (v10RawState C r (kb - 1)).has60 = false := by
        rw [hstep_m1]; simp [frozenAdvance, hm2_60, hbm2_props.1]
      have har_m1 : (v10RawState C r (kb - 1)).atR.val = 0 := by
        rw [hstep_m1]; simp [frozenAdvance, hbm2_props.2.1]
      have hmg_m1 : (v10RawState C r (kb - 1)).merged = false := by
        rw [hstep_m1]; simp [frozenAdvance, hbm2_props.2.2, FrozenBudget.exists]
      have hlb_kb : (v10RawState C r kb).leftBusy = ((v10RawState C r (kb - 1)).leftBusy || decide (kb + 1 < 4)) := by
        rw [hstep_kb]; simp only [frozenAdvance, hbr_eq, show (kb - 1) + 2 = kb + 1 by omega]
        have heb : (frozenEntry (v10RawState C r (kb - 1)) (kb + 1) .st2).busy = (v10RawState C r (kb - 1)).leftBusy := by
          have hx0 : (v10RawState C r (kb - 1)).inOneX = 0 := by
            by_contra hne
            have hv := v10RawState_oneXValid (C := C) (r := r) (kb - 1) (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz))
            rw [hp2] at hv; cases hv
          unfold frozenEntry; simp [hx0, hp2]
        rw [heb]
      refine ⟨hrc_m1, hrt_m1, hh6_m1, har_m1, hp2, hmg_m1, ?_, ?_, ?_, ?_, hlb_kb⟩ <;> simp [hbr_eq]
    · exfalso
      have hsum_m1 : (v10RawState C r (kb - 1)).rClosed + (v10RawState C r (kb - 1)).rTele = 1 := by
        rw [hstep_kb] at hkb_sum; unfold frozenAdvance at hkb_sum
        simp only [reduceCtorEq, ↓reduceIte, hbr_eq] at hkb_sum; omega
      have hc_m1 : v10ColState C r ((kb - 2) + 2) = .st1R := by
        rw [show (kb - 2) + 2 = (kb - 1) + 1 by omega]; exact (v10RawState_prev (kb - 1)).symm.trans hp1r
      have hstep_m1 : v10RawState C r (kb - 1) =
          frozenAdvance (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st1R (v10RawBranch C r (kb - 2)) := by
        conv_lhs => rw [hkm1_eq, v10RawState_succ]
        rw [hc_m1]
      have hm2_rc : (v10RawState C r (kb - 2)).rClosed = 0 := by unfold FrozenState.total at hkb_m2_tot0; omega
      have hm2_rt : (v10RawState C r (kb - 2)).rTele = 0 := by unfold FrozenState.total runDefect at hkb_m2_tot0; omega
      have hne3_m2 : (v10RawState C r (kb - 2)).prev ≠ .st3 := by
        rw [v10RawState_prev (kb - 2)]; exact hno3 (kb - 2) (by omega)
      rw [hc_m1] at hbr_m2
      unfold frozenBranches at hbr_m2; dsimp only at hbr_m2
      simp only [hne3_m2, reduceCtorEq, and_false, ↓reduceIte, List.mem_singleton] at hbr_m2
      have he_add : (frozenEntry (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st1R).add = 0 := by
        unfold frozenEntry; simp [frozenMulti]
      rw [hstep_m1] at hsum_m1; unfold frozenAdvance at hsum_m1
      simp only [reduceCtorEq, ↓reduceIte, hm2_rc, hm2_rt, hbr_m2, he_add] at hsum_m1
      omega
  obtain ⟨hrc_m1, hrt_m1, hh6_m1, har_m1, hp2_m1, hmg_m1, hbud_m1, huS_m1, huR_m1, hcl_m1, hlb_kb⟩ := hkb_m1_props
  have hbr_kb_eq : v10RawBranch C r kb =
      { budget := .three, addTele := 0, set60 := true, age := 0,
        busy := (frozenEntry (v10RawState C r kb) (kb + 2) .st2).busy || decide (kb + 2 < 4), atR := 0 } := by
    have hb := (v10RawBranch_spec hS (n := kb) (by omega)).1
    rw [hkb_br.2.1] at hb; unfold frozenBranches at hb; dsimp only at hb
    simp only [hkb_br.1, reduceCtorEq, and_self, ↓reduceIte] at hb
    by_cases he0 : (frozenEntry (v10RawState C r kb) (kb + 2) .st2).add = 0
    · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hEq | hEq | hEq
      · rw [hEq] at hkb_60; cases hkb_60
      · rw [hEq] at hkb_60; cases hkb_60
      · simpa [hkb_br.2.2.1] using hEq
    · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
      rw [hb] at hkb_60; cases hkb_60
  have hraw_kb1 : v10RawState C r (kb + 1) =
      frozenAdvance (v10RawState C r kb) (kb + 2) .st2 (v10RawBranch C r kb) := by
    rw [v10RawState_succ kb, hkb_br.2.1]
  have hkb1_eq : v10EffectiveState C r 2 (kb + 1) = ch2ASkip_s3Of (v10RawState C r (kb + 1)).leftBusy := by
    have hrc_kb : (v10RawState C r kb).rClosed = 0 := by rw [hstep_kb]; simp [frozenAdvance, hrc_m1]
    have hrt_kb : (v10RawState C r kb).rTele = 2 := by omega
    have hraw_fields :
        (v10RawState C r (kb + 1)).prevPrev = .st2 ∧
        (v10RawState C r (kb + 1)).prev = .st2 ∧
        (v10RawState C r (kb + 1)).merged = true ∧
        (v10RawState C r (kb + 1)).reqNext = false ∧
        (v10RawState C r (kb + 1)).rClosed = 0 ∧
        (v10RawState C r (kb + 1)).rTele = 2 ∧
        (v10RawState C r (kb + 1)).inOneX = 0 ∧
        (v10RawState C r (kb + 1)).age = 0 ∧
        (v10RawState C r (kb + 1)).atR = 0 := by
      rw [hraw_kb1]; simp [frozenAdvance, hkb_br.1, hbr_kb_eq, hrc_kb, hrt_kb, frozenNextOneX, FrozenBudget.exists]
    have heff_eq : v10EffectiveRawState C r (kb + 1) = v10RawState C r (kb + 1) := by
      unfold v10EffectiveRawState
      rcases hkb1_s : kb + 1 with _ | m
      · omega
      · rcases m with _ | k'
        · omega
        · rfl
    unfold v10EffectiveState; rw [heff_eq]
    rcases hs : v10RawState C r (kb + 1) with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
    rw [hs] at hraw_fields
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hraw_fields
    simp [frozenNormalize, ch2ASkip_s3Of]
  have hlb_kb1 : (v10RawState C r (kb + 1)).leftBusy = (v10RawState C r kb).leftBusy := by
    have hx0 : (v10RawState C r kb).inOneX = 0 := by
      by_contra hne
      have hv := v10RawState_oneXValid (C := C) (r := r) kb (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz))
      rw [hkb_br.1] at hv; cases hv
    have heb : (frozenEntry (v10RawState C r kb) (kb + 2) .st2).busy = (v10RawState C r kb).leftBusy := by
      unfold frozenEntry; simp [hx0, hkb_br.1]
    rw [hraw_kb1]; simp [frozenAdvance, hbr_kb_eq, heb, show ¬ kb + 2 < 4 by omega]
  have hpost_guard : ∀ j, kb + 1 ≤ j → j < L →
      (v10RawState C r j).rClosed + (v10RawState C r j).rTele = 2 →
      (v10RawBranch C r j).addTele = 0 → (v10RawBranch C r j).set60 = false := by
    intro j hj1 hjL _ ha0
    have hstep_atR : ∀ i, kb + 1 ≤ i → i ≤ j → (v10RawState C r i).atR.val ≠ 1 := by
      intro i hi1 hij
      induction hi1 with
      | refl =>
        have := congrArg (fun x => x.atR.val) hkb1_eq
        rw [(v10_effective_state_fields (C := C) (r := r) 2 (kb + 1)).2.2.2.1] at this
        simp [ch2ASkip_s3Of] at this; omega
      | @step t hle ih =>
        have ht_lo : kb + 1 ≤ t := hle
        have ht_hi : t + 1 ≤ j := hij
        have ht2' : (v10RawState C r (t + 1)).total = 2 := by
          have hlo1 := v10RawState_total_mono hS (show kb ≤ t + 1 by omega) (show (t + 1) + 3 ≤ intLen C r by omega)
          have hhi1 := htot_all (t + 1) (by omega); omega
        have har_t := ih (by omega)
        intro har1
        have hb_t := (v10RawBranch_spec hS (n := t) (by omega)).1
        have hne3_t : (v10RawState C r t).prev ≠ .st3 := by
          rw [v10RawState_prev t]; exact hno3 t (by omega)
        have hne3_t1 : v10ColState C r (t + 2) ≠ .st3 := hno3 (t + 1) (by omega)
        have hc0_ne : v10ColState C r (t + 2) ≠ .st0 := by
          intro hc0; rw [v10RawState_succ t] at har1; simp [frozenAdvance, hc0] at har1
        have har_b : (v10RawBranch C r t).atR.val = 1 := by
          rw [v10RawState_succ t] at har1; simpa [frozenAdvance, hc0_ne] using har1
        have hadd1 := frozenBranch_atR1_addTele_pos hb_t hc0_ne hne3_t1 hne3_t har_t har_b
        have hsum_ge2 : 2 ≤ (v10RawState C r t).rClosed + (v10RawState C r t).rTele := by
          have hmon : ∀ u, kb + 1 ≤ u → u ≤ t → 2 ≤ (v10RawState C r u).rClosed + (v10RawState C r u).rTele := by
            intro u hu1 hut
            induction hu1 with
            | refl =>
              rw [hraw_kb1]; unfold frozenAdvance; simp only [reduceCtorEq, ↓reduceIte]; omega
            | @step w hle' ih' =>
              have hw := ih' (by omega)
              rw [v10RawState_succ w]; unfold frozenAdvance
              by_cases hc0' : v10ColState C r (w + 2) = .st0
              · simp only [hc0', ↓reduceIte]; unfold FrozenState.total runDefect; omega
              · simp only [hc0', ↓reduceIte]; omega
          exact hmon t hle le_rfl
        rw [v10RawState_succ t] at ht2'
        unfold frozenAdvance FrozenState.total runDefect at ht2'
        simp only [hc0_ne, ↓reduceIte] at ht2'
        omega
    have har_j := hstep_atR j hj1 le_rfl
    by_contra h6
    have h6t : (v10RawBranch C r j).set60 = true := by cases h : (v10RawBranch C r j).set60; exact absurd h h6; rfl
    have hbr := frozenBranches_set60_addTele_zero (v10RawBranch_spec hS (n := j) (by omega)).1 ha0 h6t
    exact har_j hbr.2.2.1
  have hnd2b : ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ := by
    rintro ⟨k₁, k₂, h12, _, h0_1, h1_1, h1_2, h2_2, _, _⟩
    have hk1_ge : kb - 2 ≤ k₁ := by
      by_contra hlt
      have := v10RawState_total_mono hS (show k₁ + 1 ≤ kb - 2 by omega) (show (kb - 2) + 3 ≤ intLen C r by omega); omega
    have hk2_lt : k₂ < kb := by
      by_contra hge
      have := v10RawState_total_mono hS (show kb ≤ k₂ by omega) (show k₂ + 3 ≤ intLen C r by omega); omega
    omega
  exact ⟨kb, ⟨hkb_lt, hkb_ge2, hL_tot2, hkb_m2_tot0, hkb_br.1, hkb_br.2.1, hrc_m1, hrt_m1, hh6_m1,
    har_m1, hp2_m1, hmg_m1, hbud_m1, huS_m1, huR_m1, hcl_m1, hlb_kb, hlb_kb1, hkb1_eq, hbr_kb_eq,
    hpost_guard, hnd2b⟩⟩

private structure Ch2ASkipBridge {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (kb : ℕ) : Prop where
  hpre_tot0 : ∀ k ≤ kb - 2, (v10RawState C r k).total = 0
  hpre_tr : ∀ k < kb - 2,
    (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2))
  hpre_inv : ∀ k ≤ kb - 2, ch2A_ctrl k (v10EffectiveState C r 2 k) 0 < ch2A_N ∧
    Cap2CntInv (v10EffectiveState C r 2 k) ∧ -1 ≤ (v10EffectiveState C r 2 k).age
  hc_m1 : v10ColState C r ((kb - 2) + 2) = .st2
  hbrA : (ch2A_ctrl (kb - 2) (v10EffectiveState C r 2 (kb - 2)) 0,
      ch2ASkip_p1Cid (kb - 1) (v10EffectiveState C r 2 (kb - 2)).prev.hasR (v10RawState C r (kb - 1)).leftBusy,
      (v10RawBranch C r (kb - 2)).params (v10EffectiveState C r 2 (kb - 2)) .st2) ∈ ch2ASkip_table.edges
  hp12 : (ch2ASkip_p1Cid (kb - 1) (v10EffectiveState C r 2 (kb - 2)).prev.hasR (v10RawState C r (kb - 1)).leftBusy,
      ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy,
      ch2ASkip_rcpP1ToP2 (v10EffectiveState C r 2 (kb - 2)).prev.hasR) ∈ ch2ASkip_table.edges
  hp23_cid : let c3 := ch2ASkip_p3Cid (kb + 1) (v10RawState C r kb).leftBusy
    (ch2A_N ≤ c3 ∧ c3 < ch2A_N + ch2ASkip_N) ∨
    (c3 < ch2A_N ∧ c3 = ch2A_ctrl (kb + 1) (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) 0)
  hp23_edge : (ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy,
      ch2ASkip_p3Cid (kb + 1) (v10RawState C r kb).leftBusy,
      ch2ASkip_rcpP2ToP3) ∈ ch2ASkip_table.edges
  hpar_m1 : (v10RawBranch C r (kb - 1)).params (v10EffectiveRawState C r (kb - 1)) (v10ColState C r (kb + 1)) =
    ch2ASkip_rcpP1ToP2 (v10EffectiveState C r 2 (kb - 2)).prev.hasR
  hpar_kb : (v10RawBranch C r kb).params (v10EffectiveRawState C r kb) (v10ColState C r (kb + 2)) =
    ch2ASkip_rcpP2ToP3

private lemma ch2A_skip_bridge {kb : ℕ} (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (hkf : Ch2ASkipKbFacts C r kb) : Ch2ASkipBridge C r kb := by
  have hkb_lt := hkf.hkb_lt
  have hkb_ge2 := hkf.hkb_ge2
  have hkb_m2_tot0 := hkf.hkb_m2_tot0
  have hinit2 := ch2A_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  have hinit_cnt : Cap2CntInv (frozenInit (effectiveFirst (v10ColState C r 1))) := by
    have hne3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
    cases hc : effectiveFirst (v10ColState C r 1) <;> simp_all [frozenInit, V10ColState.is3, Cap2CntInv]
  have hinit_ag : -1 ≤ (frozenInit (effectiveFirst (v10ColState C r 1))).age := by
    simp [frozenInit]
  have hpre_tot0 : ∀ k ≤ kb - 2, (v10RawState C r k).total = 0 := fun k hk => by
    have hmon := v10RawState_total_mono hS hk (show (kb - 2) + 3 ≤ intLen C r by omega); omega
  have hpre_tr : ∀ k < kb - 2,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2)) := fun k hk =>
    v10_effective_transition_of_total hS (by omega) (by rw [hpre_tot0 k (by omega)]; omega)
      (by rw [hpre_tot0 (k + 1) (by omega)]; omega)
      (fun hsum _ => by
        have h0 := hpre_tot0 k (by omega)
        unfold FrozenState.total runDefect at h0; omega)
  have hpre_inv : ∀ k ≤ kb - 2, ch2A_ctrl k (v10EffectiveState C r 2 k) 0 < ch2A_N ∧
      Cap2CntInv (v10EffectiveState C r 2 k) ∧ -1 ≤ (v10EffectiveState C r 2 k).age := by
    intro k hk; induction k with
    | zero =>
      rw [v10_effective_init_eq (by rw [hpre_tot0 0 (by omega)]; omega)]
      exact ⟨hinit2.1, hinit_cnt, hinit_ag⟩
    | succ j ih =>
      obtain ⟨hlt, hcnt, hag⟩ := ih (by omega)
      have hst := ch2A_step_mem hlt (hno3 (j + 1) (by omega)) hcnt hag (by decide) (hpre_tr j (by omega))
      have hax0 : ch2A_nextAux j (v10EffectiveState C r 2 j) (v10EffectiveState C r 2 (j + 1))
          (v10ColState C r (j + 2)) (v10RawBranch C r j) 0 = 0 := by
        unfold ch2A_nextAux
        rw [v10_effective_state_total (by rw [hpre_tot0 (j + 1) (by omega)]; omega), hpre_tot0 (j + 1) (by omega)]
        rfl
      rw [hax0] at hst; exact ⟨hst.1, hst.2.1.1, hst.2.1.2.1⟩
  obtain ⟨hlt_m2, hcnt_m2, hag_m2⟩ := hpre_inv (kb - 2) le_rfl
  set s_m2 := v10EffectiveState C r 2 (kb - 2)
  have hs_m2_tot0 : s_m2.total = 0 := by
    rw [v10_effective_state_total (by rw [hpre_tot0 (kb - 2) le_rfl]; omega), hpre_tot0 (kb - 2) le_rfl]
  have hc_m1 : v10ColState C r ((kb - 2) + 2) = .st2 := by
    rw [show (kb - 2) + 2 = (kb - 1) + 1 by omega]; exact (v10RawState_prev (kb - 1)).symm.trans hkf.hp2_m1
  have hcomp_m2 : frozenCompatible s_m2 .st2 = true := by
    have hc := v10RawState_compatible hS (show (kb - 2) + 4 ≤ intLen C r by omega)
    rw [hc_m1] at hc
    unfold s_m2 v10EffectiveState v10EffectiveRawState
    rw [frozenNormalize_compatible]
    cases h : kb - 2 with
    | zero => rw [h] at hc; simpa [effectivePrefix] using effectivePrefix_initial_compatible (v10ColState C r 1) .st2 ▸ hc
    | succ m =>
      cases m with
      | zero => rw [h] at hc; exact (effectivePrefix_memory_compatible _ .st2).trans hc
      | succ _ => rw [h] at hc; exact hc
  have hbr_m2_eff : v10RawBranch C r (kb - 2) ∈ frozenBranches s_m2 ((kb - 2) + 2) .st2 := by
    have hb := (v10RawBranch_spec hS (n := kb - 2) (by omega)).1
    rw [hc_m1] at hb
    unfold s_m2 v10EffectiveState v10EffectiveRawState
    rw [frozenNormalize_branches 2 _ _ _ (by rw [effectivePrefix_total, hpre_tot0 (kb - 2) le_rfl]; omega)]
    cases h : kb - 2 with
    | zero => rw [h] at hb; simpa [effectivePrefix, v10RawState] using effectivePrefix_initial_branches (v10ColState C r 1) .st2 ▸ hb
    | succ m =>
      cases m with
      | zero => rw [h] at hb; exact (effectivePrefix_memory_branches _ 3 .st2).symm ▸ hb
      | succ _ => rw [h] at hb; exact hb
  have hadv_m2_eq :
      (frozenAdvance s_m2 ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2))).rClosed = 0 ∧
      (frozenAdvance s_m2 ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2))).rTele = 1 ∧
      (frozenAdvance s_m2 ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2))).has60 = false ∧
      (frozenAdvance s_m2 ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2))).atR.val = 0 ∧
      (frozenAdvance s_m2 ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2))).leftBusy = (v10RawState C r (kb - 1)).leftBusy := by
    have hraw_m1 : v10RawState C r (kb - 1) =
        frozenAdvance (v10RawState C r (kb - 2)) ((kb - 2) + 2) .st2 (v10RawBranch C r (kb - 2)) := by
      conv_lhs => rw [show kb - 1 = (kb - 2) + 1 by omega, v10RawState_succ]
      rw [hc_m1]
    have hrc0_s : s_m2.rClosed = 0 := by unfold FrozenState.total at hs_m2_tot0; omega
    have hrt0_s : s_m2.rTele = 0 := by unfold FrozenState.total runDefect at hs_m2_tot0; omega
    have hh60_s : s_m2.has60 = false := by
      unfold FrozenState.total runDefect at hs_m2_tot0
      cases h : s_m2.has60; · rfl
      · simp [h] at hs_m2_tot0
    have hrc0_r : (v10RawState C r (kb - 2)).rClosed = 0 := by
      have h0 := hpre_tot0 (kb - 2) le_rfl; unfold FrozenState.total at h0; omega
    have hrt0_r : (v10RawState C r (kb - 2)).rTele = 0 := by
      have h0 := hpre_tot0 (kb - 2) le_rfl; unfold FrozenState.total runDefect at h0; omega
    have hh60_r : (v10RawState C r (kb - 2)).has60 = false := by
      have h0 := hpre_tot0 (kb - 2) le_rfl; unfold FrozenState.total runDefect at h0
      cases h : (v10RawState C r (kb - 2)).has60; · rfl
      · simp [h] at h0
    have hrc_m1 := hkf.hrc_m1; have hrt_m1 := hkf.hrt_m1; have hh6_m1 := hkf.hh6_m1; have har_m1 := hkf.har_m1
    rw [hraw_m1] at hrc_m1 hrt_m1 hh6_m1 har_m1 ⊢
    simp only [frozenAdvance, reduceCtorEq, ↓reduceIte, hrc0_s, hrt0_s, hh60_s, hrc0_r, hrt0_r, hh60_r] at hrc_m1 hrt_m1 hh6_m1 har_m1 ⊢
    exact ⟨hrc_m1, hrt_m1, hh6_m1, har_m1, trivial⟩
  have hbrA := ch2ASkip_bridgeA_mem hlt_m2 hcnt_m2 hs_m2_tot0 hag_m2 hcomp_m2 hbr_m2_eff
    hadv_m2_eq.1 hadv_m2_eq.2.1 hadv_m2_eq.2.2.1 hadv_m2_eq.2.2.2.1
  rw [hadv_m2_eq.2.2.2.2, show kb - 2 + 1 = kb - 1 by omega] at hbrA
  have hp12 := ch2ASkip_p1_to_p2 (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy hbrA.2.1
  rw [show kb - 1 + 1 = kb by omega, show kb - 1 + 2 = kb + 1 by omega, ← hkf.hlb_kb] at hp12
  have hp23 := ch2ASkip_p2_to_p3 kb (v10RawState C r kb).leftBusy hp12.2.1
  have hpar_m1 : (v10RawBranch C r (kb - 1)).params (v10EffectiveRawState C r (kb - 1)) (v10ColState C r (kb + 1)) =
      ch2ASkip_rcpP1ToP2 s_m2.prev.hasR := by
    have hc_kb : v10ColState C r (kb + 1) = .st2 := (v10RawState_prev kb).symm.trans hkf.hkb_prev
    have hpp_m1 : (v10EffectiveRawState C r (kb - 1)).prevPrev = s_m2.prev := by
      have hpp_raw : (v10RawState C r (kb - 1)).prevPrev = (v10RawState C r (kb - 2)).prev := by
        conv_lhs => rw [show kb - 1 = (kb - 2) + 1 by omega, v10RawState_succ]
        rfl
      unfold s_m2 v10EffectiveState; rw [(frozenNormalize_fields 2 _).2.1]
      unfold v10EffectiveRawState
      rcases h : kb - 2 with _ | m
      · have h1 : kb - 1 = 1 := by omega
        rw [h1, h] at hpp_raw; rw [h1]; simp [effectivePrefix, hpp_raw]
      · rcases m with _ | m'
        · have h1 : kb - 1 = 2 := by omega
          rw [h1, h] at hpp_raw; rw [h1]; simp [effectivePrefix, hpp_raw]
        · have h1 : kb - 1 = m' + 3 := by omega
          rw [h1, h] at hpp_raw; rw [h1]; simp [effectivePrefix, hpp_raw]
    have hp_m1 : (v10EffectiveRawState C r (kb - 1)).prev = .st2 := by
      unfold v10EffectiveRawState; rw [effectivePrefix_prev_st2_iff]; exact hkf.hp2_m1
    have hm_m1 : (v10EffectiveRawState C r (kb - 1)).merged = false := by
      unfold v10EffectiveRawState; rw [(effectivePrefix_fields _ _).2.2.2.2.2.2.2]; exact hkf.hmg_m1
    rw [hc_kb]; unfold FrozenBranch.params ch2ASkip_rcpP1ToP2
    simp [hp_m1, hm_m1, hkf.hbud_m1, hkf.huS_m1, hkf.huR_m1, hkf.hcl_m1, hpp_m1,
      FrozenBudget.exists, FrozenBudget.value, V10ColState.is3, V10ColState.sOp,
      V10ColState.rOp, V10ColState.qExt, V10ColState.hasL, V10ColState.hasR]
  have hpar_kb : (v10RawBranch C r kb).params (v10EffectiveRawState C r kb) (v10ColState C r (kb + 2)) =
      ch2ASkip_rcpP2ToP3 := by
    have hkb_eff : v10EffectiveRawState C r kb = v10RawState C r kb := by
      unfold v10EffectiveRawState
      rcases h : kb with _ | m
      · omega
      · rcases m with _ | m'
        · omega
        · rfl
    have hstep_kb : v10RawState C r kb = frozenAdvance (v10RawState C r (kb - 1)) ((kb - 1) + 2)
        .st2 (v10RawBranch C r (kb - 1)) := by
      conv_lhs => rw [show kb = (kb - 1) + 1 by omega, v10RawState_succ]
      rw [show v10ColState C r ((kb - 1) + 2) = .st2 from
        (show (kb - 1) + 2 = kb + 1 by omega) ▸ (v10RawState_prev kb).symm.trans hkf.hkb_prev]
    have hpp_kb : (v10RawState C r kb).prevPrev = .st2 := by rw [hstep_kb]; exact hkf.hp2_m1
    have hm_kb : (v10RawState C r kb).merged = true := by
      rw [hstep_kb]; simp [frozenAdvance, hkf.hbud_m1, FrozenBudget.exists]
    rw [hkb_eff, hkf.hkb_c2]; unfold FrozenBranch.params ch2ASkip_rcpP2ToP3
    simp [hkf.hkb_prev, hpp_kb, hm_kb, hkf.hbr_kb_eq, FrozenBudget.exists, FrozenBudget.value,
      V10ColState.is3, V10ColState.sOp, V10ColState.rOp, V10ColState.qExt, V10ColState.hasL, V10ColState.hasR]
  exact ⟨hpre_tot0, hpre_tr, hpre_inv, hc_m1, hbrA.2.2, hp12.2.2, hp23.1, hp23.2, hpar_m1, hpar_kb⟩

/-- Branch 2a of `refute_ch2A`: skipped-`2!!` exits immediately after Hop 3 (`kb = intLen - 4`). -/
private theorem refute_ch2A_skip_last {cls : Ch2ACls} {kb : ℕ} (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls)
    (hmiss : ch2ACanon cls (intLen C r) = none)
    (hkf : Ch2ASkipKbFacts C r kb) (hbr : Ch2ASkipBridge C r kb)
    (hkb_last : kb = intLen C r - 4) : False := by
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_add : L + 3 = intLen C r := by omega
  have hkb_L : kb + 1 = L := by omega
  have hkb_ge2 := hkf.hkb_ge2
  have hL_tot2 : (v10RawState C r L).total = 2 := hkf.hL_tot2
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans htot
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith) (cleanStrip_intervalFlags hS (by omega))
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hinit2 := ch2A_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  set s_m2 := v10EffectiveState C r 2 (kb - 2)
  set c3 := ch2ASkip_p3Cid (kb + 1) (v10RawState C r kb).leftBusy
  let sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
  have hfin_br : frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n) = v10RawBranch C r kb := by
    rw [← hkb_last]; unfold frozenFinishBranch; simp [hkf.hbr_kb_eq]
  have hfin_col : effectiveLast (v10ColState C r (n + 2)) = .st2 := by
    rw [← hkb_last, hkf.hkb_c2]; rfl
  have hsF_fields : sF.prevPrev = .st2 ∧ sF.prev = .st2 ∧ sF.merged = true := by
    have hp_eff : (v10EffectiveState C r 2 n).prev = .st2 := by
      rw [← hkb_last, (v10_effective_state_fields (C := C) (r := r) 2 kb).2.2.2.2.2]; exact hkf.hkb_prev
    dsimp only [sF]; rw [hfin_col, hfin_br]
    have hnf := frozenNormalize_fields 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2) .st2 (v10RawBranch C r kb))
    refine ⟨hnf.1.trans ?_, hnf.2.1.trans ?_, hnf.2.2.1.trans ?_⟩
    · simp [frozenAdvance, hp_eff]
    · simp [frozenAdvance]
    · simp [frozenAdvance, hkf.hbr_kb_eq, FrozenBudget.exists]
  have hcls_eq : cls = ch2A_clsOf L (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) 0 := by
    have hlf_L : (v10RawState C r L).leftFree (intLen C r - 2) = !(v10RawState C r kb).leftBusy := by
      unfold FrozenState.leftFree
      rw [decide_eq_true (show 2 ≤ intLen C r - 2 by omega), Bool.true_and, ← hkb_L, hkf.hlb_kb1]
    have hrf_L : (v10RawState C r L).rightFree (intLen C r - 2) = false := by
      have hag0 : (v10RawState C r (kb + 1)).age = 0 := by
        have := congrArg FrozenState.age hkf.hkb1_eq
        rw [(v10_effective_state_fields (C := C) (r := r) 2 (kb + 1)).2.2.1] at this
        exact this
      unfold FrozenState.rightFree
      rw [← hkb_L, hag0, hkb_L, hL_tot2]; simp
    unfold ch2A_clsOf ch2ASkip_s3Of; dsimp only
    unfold Ch2AClsMatches at hcls; dsimp only at hcls
    rw [show v10RawState C r (intLen C r - 3) = v10RawState C r L from rfl] at hcls
    cases cls with
    | r01 => exfalso; have h1 := hcls.1; change (v10RawState C r L).total = 1 at h1; omega
    | mid_ov1x => exfalso; obtain ⟨_, _, hrf, _⟩ := hcls; rw [hrf_L] at hrf; cases hrf
    | L_ov1x => exfalso; obtain ⟨_, _, hrf, _⟩ := hcls; rw [hrf_L] at hrf; cases hrf
    | R_ov1x => obtain ⟨_, hlf, _, _⟩ := hcls; rw [hlf_L] at hlf; simp [FrozenState.total, runDefect, hlf]
    | LR_ov1x => obtain ⟨_, hlf, _, _⟩ := hcls; rw [hlf_L] at hlf; simp [FrozenState.total, runDefect, hlf]
    | mid_d2b => exfalso; exact hkf.hnd2b hcls.2.2.2
    | R_d2b_1tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | R_d2b_02tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | L_d2b_1tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | L_d2b_02tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_TT => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_TF => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_FT => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_FF => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
  let P_out := poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
    sF.prev.hasL sF.merged sF.prev.is3 false 0 (ch2ASkip_table.poolAt c3)
  have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true := by
    dsimp only [P_out]; rw [hsF_fields.1, hsF_fields.2.1, hsF_fields.2.2]
    rcases hbr.hp23_cid with ⟨hge3, hlt3⟩ | ⟨hlt3, hch3⟩
    · exact ch2ASkip_p3_close hge3 hlt3 (by rw [hkb_L, ← hcls_eq, hL_add]; exact hmiss)
    · rw [ch2ASkip_poolAt_ch2A hlt3, hch3, hkb_L]
      exact ch2A_close (k := L) (s := ch2ASkip_s3Of (v10RawState C r kb).leftBusy) (aux := 0)
        (by rw [← hkb_L, ← hch3]; exact hlt3) (by omega)
        (by simp [ch2ASkip_s3Of, Cap2CntInv]) (by simp [ch2ASkip_s3Of, FrozenState.total, runDefect])
        (by simp [ch2ASkip_s3Of]) (by decide) hcls_eq (by rw [hL_add]; exact hmiss)
  let ctrl : ℕ → ℕ := fun k =>
    if k ≤ kb - 2 then ch2A_ctrl k (v10EffectiveState C r 2 k) 0
    else if k = kb - 1 then ch2ASkip_p1Cid (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy
    else if k = kb then ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy
    else c3
  have hctrl_end : ctrl (n + 1) = c3 := by
    simp only [ctrl, ← hkb_last, show ¬ kb + 1 ≤ kb - 2 by omega,
      show ¬ kb + 1 = kb - 1 by omega, show ¬ kb + 1 = kb by omega, ↓reduceIte]
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
    (by simpa [cycShift_zero_eq] using hreal)
    (cap := 2) ch2ASkip_table ch2ASkip_closedOK ctrl
    (fun k hk => by
      simp only [cycShift_zero_eq] at hk ⊢
      by_cases hk1 : k < kb - 2
      · obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hbr.hpre_inv k (by omega)
        have hst := ch2A_step_mem hlt_k (hno3 (k + 1) (by omega)) hcnt_k hag_k (by decide) (hbr.hpre_tr k hk1)
        have hax0 : ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
            (v10ColState C r (k + 2)) (v10RawBranch C r k) 0 = 0 := by
          unfold ch2A_nextAux
          rw [v10_effective_state_total (by rw [hbr.hpre_tot0 (k + 1) (by omega)]; omega),
            hbr.hpre_tot0 (k + 1) (by omega)]; rfl
        have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
            (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
          frozenNormalize_params 2 _ _ _
        rw [hax0, hp_eq] at hst
        have he := ch2ASkip_edge_of_ch2A hlt_k hst.1 hst.2.2
        have hc1 : ctrl k = ch2A_ctrl k (v10EffectiveState C r 2 k) 0 := by
          simp only [ctrl, show k ≤ kb - 2 by omega, ↓reduceIte]
        have hc2 : ctrl (k + 1) = ch2A_ctrl (k + 1) (v10EffectiveState C r 2 (k + 1)) 0 := by
          simp only [ctrl, show k + 1 ≤ kb - 2 by omega, ↓reduceIte]
        rw [hc1, hc2]; exact he
      · by_cases hk2 : k = kb - 2
        · subst hk2
          have he := hbr.hbrA
          have hp_eq : (v10RawBranch C r (kb - 2)).params s_m2 .st2 =
              (v10RawBranch C r (kb - 2)).params (v10EffectiveRawState C r (kb - 2)) .st2 :=
            frozenNormalize_params 2 _ _ _
          rw [hp_eq] at he
          have hc1 : ctrl (kb - 2) = ch2A_ctrl (kb - 2) s_m2 0 := by
            dsimp only [ctrl, s_m2]; simp only [le_rfl, ↓reduceIte]
          have hc2 : ctrl (kb - 2 + 1) = ch2ASkip_p1Cid (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy := by
            rw [show kb - 2 + 1 = kb - 1 by omega]
            simp only [ctrl, show ¬ kb - 1 ≤ kb - 2 by omega, ↓reduceIte]
          rw [hc1, hc2, hbr.hc_m1]; exact he
        · have hk3 : k = kb - 1 := by omega
          subst hk3
          have hc_eq : (kb - 1) + 2 = kb + 1 := by omega
          have hc1 : ctrl (kb - 1) = ch2ASkip_p1Cid (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy := by
            simp only [ctrl, show ¬ kb - 1 ≤ kb - 2 by omega, ↓reduceIte]
          have hc2 : ctrl (kb - 1 + 1) = ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy := by
            rw [show kb - 1 + 1 = kb by omega]
            simp only [ctrl, show ¬ kb ≤ kb - 2 by omega, show ¬ kb = kb - 1 by omega, ↓reduceIte]
          rw [hc1, hc2, hc_eq, hbr.hpar_m1]; exact hbr.hp12)
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def]
      rw [hctrl_end, hfin_col, hfin_br, ← hkb_last]
      have hpar_eq : (v10RawBranch C r kb).params (v10EffectiveState C r 2 kb) .st2 = ch2ASkip_rcpP2ToP3 := by
        change (v10RawBranch C r kb).params (frozenNormalize 2 (v10EffectiveRawState C r kb)) .st2 = _
        have hpkb := hbr.hpar_kb; rw [hkf.hkb_c2] at hpkb
        rw [frozenNormalize_params]; exact hpkb
      have hckb : ctrl kb = ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy := by
        simp only [ctrl, show ¬ kb ≤ kb - 2 by omega, show ¬ kb = kb - 1 by omega, ↓reduceIte]
      rw [hckb, hpar_eq]; exact hbr.hp23_edge)
    P_out hclose
    ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
     fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
        ctrl, Nat.zero_le, ↓reduceIte, v10_effective_init_eq (htot_all 0 (by omega))]
      rw [ch2ASkip_poolAt_ch2A hinit2.1]; exact hinit2.2⟩
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def]
      rw [hctrl_end]
      exact poolLeBool_dp13_refl_loc _)

/-- Branch 2b of `refute_ch2A`: skipped-`2!!` continues past Hop 3 (`kb < intLen - 4`) into `ch2A_table`. -/
private theorem refute_ch2A_skip_cont {cls : Ch2ACls} {kb : ℕ} (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls)
    (hmiss : ch2ACanon cls (intLen C r) = none)
    (hkf : Ch2ASkipKbFacts C r kb) (hbr : Ch2ASkipBridge C r kb)
    (hkb_lt_n : kb < intLen C r - 4) : False := by
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_eq : L = n + 1 := by omega
  have hL_add : L + 3 = intLen C r := by omega
  have hkb_ge2 := hkf.hkb_ge2
  have hL_tot2 : (v10RawState C r L).total = 2 := hkf.hL_tot2
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans htot
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith) (cleanStrip_intervalFlags hS (by omega))
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hinit2 := ch2A_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  set s_m2 := v10EffectiveState C r 2 (kb - 2)
  set c3 := ch2ASkip_p3Cid (kb + 1) (v10RawState C r kb).leftBusy
  set sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
  have hkb1_tot2 : (v10RawState C r (kb + 1)).total = 2 := by
    rw [← v10_effective_state_total (cap := 2) (htot_all (kb + 1) (by omega)), hkf.hkb1_eq]; rfl
  have hpost_tr : ∀ j, kb + 1 ≤ j → j < L →
      (v10RawBranch C r j, v10EffectiveState C r 2 (j + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 j) (j + 2) (v10ColState C r (j + 2)) :=
    fun j hj1 hjL => v10_effective_transition_of_total hS (by omega)
      (htot_all j (by omega)) (htot_all (j + 1) (by omega)) (hkf.hpost_guard j hj1 hjL)
  have hp3_step : ∀ {c : V10ColState} {b : FrozenBranch} {s' : FrozenState},
      c ≠ .st3 →
      (b, s') ∈ frozenTransitions 2 (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) ((kb + 1) + 2) c →
      ch2A_ctrl (kb + 2) s' 0 < ch2A_N ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
      (c3, ch2A_ctrl (kb + 2) s' 0, b.params (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) c) ∈ ch2ASkip_table.edges := by
    intro c b s' hc htr
    rcases hbr.hp23_cid with ⟨hge3, hlt3⟩ | ⟨hlt3, hch3⟩
    · exact ch2ASkip_p3_step_to_ch2A hge3 hlt3 hc htr
    · have hlt_ch : ch2A_ctrl (kb + 1) (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) 0 < ch2A_N := by
        rw [← hch3]; exact hlt3
      have hst := ch2A_step_mem hlt_ch hc
        (by simp [ch2ASkip_s3Of, Cap2CntInv]) (by simp [ch2ASkip_s3Of]) (by decide) htr
      have hax0 : ch2A_nextAux (kb + 1) (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) s' c b 0 = 0 := by
        unfold ch2A_nextAux; simp [ch2ASkip_s3Of, FrozenState.total, runDefect]
      rw [hax0] at hst
      refine ⟨hst.1, ⟨hst.2.1.1, hst.2.1.2.1⟩, ?_⟩
      dsimp only [c3]; rw [hch3]
      exact ch2ASkip_edge_of_ch2A hlt_ch hst.1 hst.2.2
  have hpost_inv_ch2A : ∀ k, kb + 2 ≤ k → k ≤ n →
      ch2A_ctrl k (v10EffectiveState C r 2 k) 0 < ch2A_N ∧
      Cap2CntInv (v10EffectiveState C r 2 k) ∧ -1 ≤ (v10EffectiveState C r 2 k).age := by
    intro k hk1 hk2
    induction hk1 with
    | refl =>
      have htr1 := hpost_tr (kb + 1) le_rfl (by omega)
      rw [hkf.hkb1_eq, hkf.hlb_kb1] at htr1
      have hst := hp3_step (hno3 (kb + 2) (by omega)) htr1
      exact ⟨hst.1, hst.2.1.1, hst.2.1.2⟩
    | @step j hle ih =>
      have hj_lo : kb + 2 ≤ j := hle
      have hj_hi : j + 1 ≤ n := hk2
      obtain ⟨hlt, hcnt, hag⟩ := ih (by omega)
      have hst := ch2A_step_mem hlt (hno3 (j + 1) (by omega)) hcnt hag (by decide) (hpost_tr j (by omega) (by omega))
      have hj_t2 : (v10EffectiveState C r 2 j).total = 2 := by
        rw [v10_effective_state_total (htot_all j (by omega))]
        have hlo1 := v10RawState_total_mono hS (show kb + 1 ≤ j by omega) (show j + 3 ≤ intLen C r by omega)
        have hhi1 := htot_all j (by omega); omega
      have hj1_t2 : (v10EffectiveState C r 2 (j + 1)).total = 2 := by
        rw [v10_effective_state_total (htot_all (j + 1) (by omega))]
        have hlo1 := v10RawState_total_mono hS (show kb + 1 ≤ j + 1 by omega) (show (j + 1) + 3 ≤ intLen C r by omega)
        have hhi1 := htot_all (j + 1) (by omega); omega
      have hax0 : ch2A_nextAux j (v10EffectiveState C r 2 j) (v10EffectiveState C r 2 (j + 1))
          (v10ColState C r (j + 2)) (v10RawBranch C r j) 0 = 0 := by
        unfold ch2A_nextAux; simp [hj_t2, hj1_t2]
      rw [hax0] at hst; exact ⟨hst.1, hst.2.1.1, hst.2.1.2.1⟩
  have hfin_eq_L : v10EffectiveState C r 2 L =
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
        (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
    have htr_n := hpost_tr n (by omega) (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [hL_eq]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2) (v10ColState C r (n + 2)) := by
    rw [← hfin_eq_L, hL_eq]; exact hpost_tr n (by omega) (by omega)
  have hfin_props := finish_last_state_props hfin_raw
  let ctrl : ℕ → ℕ := fun k =>
    if k ≤ kb - 2 then ch2A_ctrl k (v10EffectiveState C r 2 k) 0
    else if k = kb - 1 then ch2ASkip_p1Cid (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy
    else if k = kb then ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy
    else if k = kb + 1 then c3
    else if k ≤ n then ch2A_ctrl k (v10EffectiveState C r 2 k) 0
    else ch2A_ctrl L sF 0
  have hfin_all : ch2A_ctrl L sF 0 < ch2A_N ∧ (Cap2CntInv sF ∧ -1 ≤ sF.age) ∧
      (ctrl n, ch2A_ctrl L sF 0,
        (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)).params
          (v10EffectiveState C r 2 n) (effectiveLast (v10ColState C r (n + 2)))) ∈ ch2ASkip_table.edges := by
    by_cases hkn1 : n = kb + 1
    · have hs_eq : v10EffectiveState C r 2 n = ch2ASkip_s3Of (v10RawState C r kb).leftBusy := by
        rw [hkn1, hkf.hkb1_eq, hkf.hlb_kb1]
      have htr_f : (frozenFinishBranch (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) (v10RawBranch C r n), sF) ∈
          frozenTransitions 2 (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) ((kb + 1) + 2)
            (effectiveLast (v10ColState C r (n + 2))) := by
        have h1 : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n), sF) ∈
            frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2)
              (effectiveLast (v10ColState C r (n + 2))) := hfin_props.1
        have h2 : frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2)
            (effectiveLast (v10ColState C r (n + 2))) =
            frozenTransitions 2 (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) ((kb + 1) + 2)
              (effectiveLast (v10ColState C r (n + 2))) := by
          rw [hs_eq, show n + 2 = (kb + 1) + 2 by omega]
        rw [← h2, ← hs_eq]; exact h1
      have hst := hp3_step (effectiveLast_ne_st3 (hno3 (n + 1) (by omega))) htr_f
      have hL2 : kb + 2 = L := by omega
      rw [hL2] at hst
      refine ⟨hst.1, hst.2.1, ?_⟩
      have hcn : ctrl n = c3 := by
        simp only [ctrl, hkn1, show ¬ kb + 1 ≤ kb - 2 by omega, show ¬ kb + 1 = kb - 1 by omega,
          show ¬ kb + 1 = kb by omega, ↓reduceIte]
      have hp_eq : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)).params
          (v10EffectiveState C r 2 n) (effectiveLast (v10ColState C r (n + 2))) =
          (frozenFinishBranch (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) (v10RawBranch C r n)).params
            (ch2ASkip_s3Of (v10RawState C r kb).leftBusy) (effectiveLast (v10ColState C r (n + 2))) := by
        rw [hs_eq]
      rw [hcn, hp_eq]
      exact hst.2.2
    · obtain ⟨hlt_n, hcnt_n, hag_n⟩ := hpost_inv_ch2A n (by omega) le_rfl
      have hfin_tr : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n), sF) ∈
          frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2)
            (effectiveLast (v10ColState C r (n + 2))) := hfin_props.1
      have hst := ch2A_step_mem hlt_n (effectiveLast_ne_st3 (hno3 (n + 1) (by omega)))
        hcnt_n hag_n (by decide) hfin_tr
      have hn_t2 : (v10EffectiveState C r 2 n).total = 2 := by
        rw [v10_effective_state_total (htot_all n (by omega))]
        have hlo1 := v10RawState_total_mono hS (show kb + 1 ≤ n by omega) (show n + 3 ≤ intLen C r by omega)
        have hhi1 := htot_all n (by omega); omega
      have hsF_t2 : sF.total = 2 := by
        rw [hfin_props.2.1, ← hfin_eq_L, v10_effective_state_total (htot_all L le_rfl)]; exact hL_tot2
      have hax0 : ch2A_nextAux n (v10EffectiveState C r 2 n) sF
          (effectiveLast (v10ColState C r (n + 2)))
          (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) 0 = 0 := by
        unfold ch2A_nextAux; simp [hn_t2, hsF_t2]
      rw [hax0] at hst
      have hlt_L : ch2A_ctrl L sF 0 < ch2A_N := by rw [hL_eq]; exact hst.1
      refine ⟨hlt_L, ⟨hst.2.1.1, hst.2.1.2.1⟩, ?_⟩
      have he := ch2ASkip_edge_of_ch2A hlt_n hst.1 hst.2.2
      have hcn : ctrl n = ch2A_ctrl n (v10EffectiveState C r 2 n) 0 := by
        simp only [ctrl, show ¬ n ≤ kb - 2 by omega, show ¬ n = kb - 1 by omega,
          show ¬ n = kb by omega, show ¬ n = kb + 1 by omega, le_rfl, ↓reduceIte]
      rw [hcn, hL_eq]; exact he
  have htot_sF : sF.total = 2 := by
    rw [hfin_props.2.1, ← hfin_eq_L, v10_effective_state_total (htot_all L le_rfl)]; exact hL_tot2
  have hfl_L := v10_effective_state_flanks (C := C) (r := r) (cap := 2) (n := L) (cols := L + 1) (htot_all L le_rfl)
  have hlf_sF : (!sF.leftBusy) = (v10RawState C r L).leftFree (intLen C r - 2) := by
    have h1 : (v10RawState C r L).leftFree (intLen C r - 2) = !(v10RawState C r L).leftBusy := by
      unfold FrozenState.leftFree; simp [show 2 ≤ intLen C r - 2 by omega]
    rw [h1, hfin_props.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 2 L).1]
  have hrf_sF : (decide (sF.prev = .st2) && (decide (sF.total = 0) || decide (2 ≤ sF.age))) =
      (v10RawState C r L).rightFree (intLen C r - 2) := by
    have hcols : intLen C r - 2 = L + 1 := by omega
    rw [hcols, ← hfl_L.2, hfin_eq_L]
    unfold FrozenState.rightFree
    rw [decide_eq_true (show 2 ≤ L + 1 by omega), Bool.true_and, decide_eq_decide.mpr hfin_props.2.2.2.2.1,
      hfin_props.2.1, hfin_props.2.2.2.1]
  have hcls_eq : cls = ch2A_clsOf L sF 0 := by
    unfold ch2A_clsOf; dsimp only
    rw [hrf_sF, hlf_sF, htot_sF]
    unfold Ch2AClsMatches at hcls; dsimp only at hcls
    rw [show v10RawState C r (intLen C r - 3) = v10RawState C r L from rfl] at hcls
    cases cls with
    | r01 => exfalso; have h1 := hcls.1; change (v10RawState C r L).total = 1 at h1; omega
    | mid_ov1x => obtain ⟨_, hlf, hrf, _⟩ := hcls; simp [hlf, hrf]
    | R_ov1x => obtain ⟨_, hlf, hrf, _⟩ := hcls; simp [hlf, hrf]
    | L_ov1x => obtain ⟨_, hlf, hrf, _⟩ := hcls; simp [hlf, hrf]
    | LR_ov1x => obtain ⟨_, hlf, hrf, _⟩ := hcls; simp [hlf, hrf]
    | mid_d2b => exfalso; exact hkf.hnd2b hcls.2.2.2
    | R_d2b_1tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | R_d2b_02tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | L_d2b_1tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | L_d2b_02tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_TT => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_TF => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_FT => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
    | LR_d2b_FF => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hkf.hnd2b ⟨k₁, k₂, hd⟩
  let P_out := poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
    sF.prev.hasL sF.merged sF.prev.is3 false 0 (ch2ASkip_table.poolAt (ch2A_ctrl L sF 0))
  have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true := by
    dsimp only [P_out]; rw [ch2ASkip_poolAt_ch2A hfin_all.1]
    exact ch2A_close (k := L) (s := sF) (aux := 0) hfin_all.1 (by omega)
      hfin_all.2.1.1 (by omega) hfin_all.2.1.2 (by decide) hcls_eq (by rw [hL_add]; exact hmiss)
  have hctrl_end : ctrl (n + 1) = ch2A_ctrl L sF 0 := by
    simp only [ctrl, show ¬ n + 1 ≤ kb - 2 by omega, show ¬ n + 1 = kb - 1 by omega,
      show ¬ n + 1 = kb by omega, show ¬ n + 1 = kb + 1 by omega, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
    (by simpa [cycShift_zero_eq] using hreal)
    (cap := 2) ch2ASkip_table ch2ASkip_closedOK ctrl
    (fun k hk => by
      simp only [cycShift_zero_eq] at hk ⊢
      by_cases hk1 : k < kb - 2
      · obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hbr.hpre_inv k (by omega)
        have hst := ch2A_step_mem hlt_k (hno3 (k + 1) (by omega)) hcnt_k hag_k (by decide) (hbr.hpre_tr k hk1)
        have hax0 : ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
            (v10ColState C r (k + 2)) (v10RawBranch C r k) 0 = 0 := by
          unfold ch2A_nextAux
          rw [v10_effective_state_total (by rw [hbr.hpre_tot0 (k + 1) (by omega)]; omega),
            hbr.hpre_tot0 (k + 1) (by omega)]; rfl
        have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
            (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
          frozenNormalize_params 2 _ _ _
        rw [hax0, hp_eq] at hst
        have he := ch2ASkip_edge_of_ch2A hlt_k hst.1 hst.2.2
        have hc1 : ctrl k = ch2A_ctrl k (v10EffectiveState C r 2 k) 0 := by
          simp only [ctrl, show k ≤ kb - 2 by omega, ↓reduceIte]
        have hc2 : ctrl (k + 1) = ch2A_ctrl (k + 1) (v10EffectiveState C r 2 (k + 1)) 0 := by
          simp only [ctrl, show k + 1 ≤ kb - 2 by omega, ↓reduceIte]
        rw [hc1, hc2]; exact he
      · by_cases hk2 : k = kb - 2
        · subst hk2
          have he := hbr.hbrA
          have hp_eq : (v10RawBranch C r (kb - 2)).params s_m2 .st2 =
              (v10RawBranch C r (kb - 2)).params (v10EffectiveRawState C r (kb - 2)) .st2 :=
            frozenNormalize_params 2 _ _ _
          rw [hp_eq] at he
          have hc1 : ctrl (kb - 2) = ch2A_ctrl (kb - 2) s_m2 0 := by
            dsimp only [ctrl, s_m2]; simp only [le_rfl, ↓reduceIte]
          have hc2 : ctrl (kb - 2 + 1) = ch2ASkip_p1Cid (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy := by
            rw [show kb - 2 + 1 = kb - 1 by omega]
            simp only [ctrl, show ¬ kb - 1 ≤ kb - 2 by omega, ↓reduceIte]
          rw [hc1, hc2, hbr.hc_m1]; exact he
        · by_cases hk3 : k = kb - 1
          · subst hk3
            have hc_eq : (kb - 1) + 2 = kb + 1 := by omega
            have hc1 : ctrl (kb - 1) = ch2ASkip_p1Cid (kb - 1) s_m2.prev.hasR (v10RawState C r (kb - 1)).leftBusy := by
              simp only [ctrl, show ¬ kb - 1 ≤ kb - 2 by omega, ↓reduceIte]
            have hc2 : ctrl (kb - 1 + 1) = ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy := by
              rw [show kb - 1 + 1 = kb by omega]
              simp only [ctrl, show ¬ kb ≤ kb - 2 by omega, show ¬ kb = kb - 1 by omega, ↓reduceIte]
            rw [hc1, hc2, hc_eq, hbr.hpar_m1]; exact hbr.hp12
          · by_cases hk4 : k = kb
            · rw [hk4]
              have hc1 : ctrl kb = ch2ASkip_p2Cid kb (v10RawState C r kb).leftBusy := by
                simp only [ctrl, show ¬ kb ≤ kb - 2 by omega, show ¬ kb = kb - 1 by omega, ↓reduceIte]
              have hc2 : ctrl (kb + 1) = c3 := by
                simp only [ctrl, show ¬ kb + 1 ≤ kb - 2 by omega, show ¬ kb + 1 = kb - 1 by omega,
                  show ¬ kb + 1 = kb by omega, ↓reduceIte]
              rw [hc1, hc2, hbr.hpar_kb]; exact hbr.hp23_edge
            · by_cases hk5 : k = kb + 1
              · subst hk5
                have htr1 := hpost_tr (kb + 1) le_rfl (by omega)
                rw [hkf.hkb1_eq, hkf.hlb_kb1] at htr1
                have he := (hp3_step (hno3 (kb + 2) (by omega)) htr1).2.2
                have hp_eq : (v10RawBranch C r (kb + 1)).params (ch2ASkip_s3Of (v10RawState C r kb).leftBusy)
                    (v10ColState C r (kb + 1 + 2)) =
                    (v10RawBranch C r (kb + 1)).params (v10EffectiveRawState C r (kb + 1))
                    (v10ColState C r (kb + 1 + 2)) := by
                  rw [← hkf.hlb_kb1, ← hkf.hkb1_eq]; exact frozenNormalize_params 2 _ _ _
                rw [hp_eq] at he
                have hc1 : ctrl (kb + 1) = c3 := by
                  simp only [ctrl, show ¬ kb + 1 ≤ kb - 2 by omega, show ¬ kb + 1 = kb - 1 by omega,
                    show ¬ kb + 1 = kb by omega, ↓reduceIte]
                have hc2 : ctrl (kb + 1 + 1) = ch2A_ctrl (kb + 2) (v10EffectiveState C r 2 (kb + 2)) 0 := by
                  rw [show kb + 1 + 1 = kb + 2 by omega]
                  simp only [ctrl, show ¬ kb + 2 ≤ kb - 2 by omega, show ¬ kb + 2 = kb - 1 by omega,
                    show ¬ kb + 2 = kb by omega, show ¬ kb + 2 = kb + 1 by omega, show kb + 2 ≤ n by omega, ↓reduceIte]
                rw [hc1, hc2]; exact he
              · obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hpost_inv_ch2A k (by omega) (by omega)
                have hst := ch2A_step_mem hlt_k (hno3 (k + 1) (by omega)) hcnt_k hag_k (by decide)
                  (hpost_tr k (by omega) (by omega))
                have hk_t2 : (v10EffectiveState C r 2 k).total = 2 := by
                  rw [v10_effective_state_total (htot_all k (by omega))]
                  have hlo1 := v10RawState_total_mono hS (show kb + 1 ≤ k by omega) (show k + 3 ≤ intLen C r by omega)
                  have hhi1 := htot_all k (by omega); omega
                have hk1_t2 : (v10EffectiveState C r 2 (k + 1)).total = 2 := by
                  rw [v10_effective_state_total (htot_all (k + 1) (by omega))]
                  have hlo1 := v10RawState_total_mono hS (show kb + 1 ≤ k + 1 by omega) (show (k + 1) + 3 ≤ intLen C r by omega)
                  have hhi1 := htot_all (k + 1) (by omega); omega
                have hax0 : ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
                    (v10ColState C r (k + 2)) (v10RawBranch C r k) 0 = 0 := by
                  unfold ch2A_nextAux; simp [hk_t2, hk1_t2]
                have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
                    (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
                  frozenNormalize_params 2 _ _ _
                rw [hax0, hp_eq] at hst
                have he := ch2ASkip_edge_of_ch2A hlt_k hst.1 hst.2.2
                have hc1 : ctrl k = ch2A_ctrl k (v10EffectiveState C r 2 k) 0 := by
                  simp only [ctrl, show ¬ k ≤ kb - 2 by omega, show ¬ k = kb - 1 by omega,
                    show ¬ k = kb by omega, show ¬ k = kb + 1 by omega, show k ≤ n by omega, ↓reduceIte]
                have hc2 : ctrl (k + 1) = ch2A_ctrl (k + 1) (v10EffectiveState C r 2 (k + 1)) 0 := by
                  simp only [ctrl, show ¬ k + 1 ≤ kb - 2 by omega, show ¬ k + 1 = kb - 1 by omega,
                    show ¬ k + 1 = kb by omega, show ¬ k + 1 = kb + 1 by omega, show k + 1 ≤ n by omega, ↓reduceIte]
                rw [hc1, hc2]; exact he)
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def]
      rw [hctrl_end]; exact hfin_all.2.2)
    P_out hclose
    ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
     fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
        ctrl, Nat.zero_le, ↓reduceIte, v10_effective_init_eq (htot_all 0 (by omega))]
      rw [ch2ASkip_poolAt_ch2A hinit2.1]; exact hinit2.2⟩
    (fun _ => by
      simp only [cycShift_zero_eq, hn_def]
      rw [hctrl_end]
      exact poolLeBool_dp13_refl_loc _)

/-- Refutation of `SingleIntervalRefuted.ch2A` (normal `ch2A_table` + skipped-`2!!` `ch2ASkip_table`). -/
private theorem refute_ch2A {cls : Ch2ACls} (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls)
    (hmiss : ch2ACanon cls (intLen C r) = none)
    (hno2b : (v10RawState C r (intLen C r - 3)).total = 2 →
      ¬ ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total) : False := by
  by_cases hD3 : intLen C r = 3
  · exact clean_refute_D3 hS hD3 hT hno3
  have hD4 : 4 ≤ intLen C r := by omega
  by_cases hguard_all : ∀ k < intLen C r - 3,
      (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 →
      (v10RawBranch C r k).addTele = 0 → (v10RawBranch C r k).set60 = false
  · exact refute_ch2A_normal hS hD4 hT hno3 htot hcls hmiss hguard_all
  · push Not at hguard_all
    have hbad : ∃ k < intLen C r - 3,
        (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 ∧
        (v10RawBranch C r k).addTele = 0 ∧ (v10RawBranch C r k).set60 = true := by
      obtain ⟨k, hk, hsum, ha, h6⟩ := hguard_all
      exact ⟨k, hk, hsum, ha, by cases h : (v10RawBranch C r k).set60; exact absurd h h6; rfl⟩
    obtain ⟨kb, hkf⟩ := ch2A_skip_kb_facts hS hD4 hno3 htot hno2b hbad
    have hbr := ch2A_skip_bridge hS hD4 hno3 hkf
    by_cases hkb_last : kb = intLen C r - 4
    · exact refute_ch2A_skip_last hS hD4 hT hno3 htot hcls hmiss hkf hbr hkb_last
    · exact refute_ch2A_skip_cont hS hD4 hT hno3 htot hcls hmiss hkf hbr (by have := hkf.hkb_lt; omega)

/-! ### Section 3B: `ch2B` Refutation (`ch2B_table` + `2!!`-before-`.st3` bridge) -/

private lemma uVec_add_inj_pi {θ a b : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi) (heq : uVec (θ + a) = uVec (θ + b)) : a = b := by
  have h0 : Real.cos (θ + a) = Real.cos (θ + b) := by
    simpa [uVec] using congrArg (fun p : Plane => p 0) heq
  have h1 : Real.sin (θ + a) = Real.sin (θ + b) := by
    simpa [uVec] using congrArg (fun p : Plane => p 1) heq
  have hcos : Real.cos a = Real.cos b := by
    have hca : Real.cos a = Real.cos (θ + a) * Real.cos θ + Real.sin (θ + a) * Real.sin θ := by
      have := Real.cos_sub (θ + a) θ; simpa [add_sub_cancel_left] using this
    have hcb : Real.cos b = Real.cos (θ + b) * Real.cos θ + Real.sin (θ + b) * Real.sin θ := by
      have := Real.cos_sub (θ + b) θ; simpa [add_sub_cancel_left] using this
    rw [hca, hcb, h0, h1]
  exact Real.injOn_cos ⟨ha0, hapi⟩ ⟨hb0, hbpi⟩ hcos

private lemma subSpan_eq_v10Span_of_card2 (hS : CleanStrip C r) {off sz : ℕ}
    (ctx : SubStripCtx C r off sz) (hU : ∀ i : Fin sz, ctx.U i = v10Upper C r (off + i.val + 1))
    {i : ℕ} (hi : i < sz) (hcard : (ctx.U ⟨i, hi⟩).card = 2) :
    ctx.subLeftPoint i = v10LeftPoint C r (off + i + 1) ∧
    ctx.subRightPoint i = v10RightPoint C r (off + i + 1) := by
  have hpos : (ctx.U ⟨i, hi⟩).Nonempty := Finset.card_pos.mp (by omega)
  have hpos' : (v10Upper C r (off + i + 1)).Nonempty := by rw [← hU ⟨i, hi⟩]; exact hpos
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ hpos
  obtain ⟨B, hB⟩ := v10ChosenSpan_exists hS (by omega) (by have := ctx.hM; omega) hpos'
  have hAL : ctx.subLeftPoint i = A.l := by simp [SubStripCtx.subLeftPoint, hi, hA]
  have hAR : ctx.subRightPoint i = A.s := by simp [SubStripCtx.subRightPoint, hi, hA]
  have hBL : v10LeftPoint C r (off + i + 1) = B.l := by simp [v10LeftPoint, hB]
  have hBR : v10RightPoint C r (off + i + 1) = B.s := by simp [v10RightPoint, hB]
  rw [hAL, hAR, hBL, hBR]
  have hBst := B.strict hS (by have := ctx.hM; omega)
  have hcardA : (apexUpper C r (off + i)).card = 2 := by
    rw [← v10Upper_succ, ← hU ⟨i, hi⟩]; exact hcard
  have hA_gap : Real.pi / 3 ≤ A.aL - A.aR := by
    have := A.gap; rw [hcard] at this; norm_num at this; linarith
  have hB_gap : Real.pi / 3 ≤ B.aL - B.aR := by
    have hcardA' : (apexUpper C r (off + i + 1 - 1)).card = 2 := by
      rw [Nat.add_sub_cancel]; exact hcardA
    have := B.gap; rw [hcardA'] at this; norm_num at this; linarith
  have hAs_ne_Al : A.s ≠ A.l := by
    intro h
    have hu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aR) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) := by
      have h1 := A.hs_rep; have h2 := A.hl_rep; rw [h] at h1
      exact add_left_cancel (h1.symm.trans h2)
    have hae := uVec_add_inj_pi A.hR0 (by linarith [A.hLpi, Real.pi_pos])
      (by linarith [A.hR0, Real.pi_pos]) A.hLpi hu
    linarith [Real.pi_pos]
  have hU_eqA : ctx.U ⟨i, hi⟩ = {A.s, A.l} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact A.hs; exact A.hl
    · rw [Finset.card_pair hAs_ne_Al, hcard]
  have hBs_mem : B.s ∈ ctx.U ⟨i, hi⟩ := by rw [hU ⟨i, hi⟩, v10Upper_succ]; exact B.hs
  have hBl_mem : B.l ∈ ctx.U ⟨i, hi⟩ := by rw [hU ⟨i, hi⟩, v10Upper_succ]; exact B.hl
  rw [hU_eqA, Finset.mem_insert, Finset.mem_singleton] at hBs_mem hBl_mem
  have hBs_ne_Bl : B.s ≠ B.l := by
    intro h
    have hu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + B.aR) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + B.aL) := by
      have h1 := B.hs_rep; have h2 := B.hl_rep
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [h] at h1
      exact add_left_cancel (h1.symm.trans h2)
    have hae := uVec_add_inj_pi hBst.1.le (by linarith [hBst.2.2, Real.pi_pos])
      (by linarith [hBst.1, Real.pi_pos]) hBst.2.2.le hu
    linarith [Real.pi_pos]
  rcases hBs_mem with hs_eq | hs_swap <;> rcases hBl_mem with hl_swap | hl_eq
  · exact absurd (hs_eq.trans hl_swap.symm) hBs_ne_Bl
  · exact ⟨hl_eq.symm, hs_eq.symm⟩
  · exfalso
    have hq_eq : intApex C r (off + i + 1) = ivQ C r (off + i + 1) := rfl
    have hu1 : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + B.aR) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) := by
      have h1 := B.hs_rep; have h2 := A.hl_rep
      simp only [Nat.add_sub_cancel] at h1
      rw [hs_swap, hq_eq] at h1
      exact add_left_cancel (h1.symm.trans h2)
    have hu2 : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + B.aL) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aR) := by
      have h1 := B.hl_rep; have h2 := A.hs_rep
      simp only [Nat.add_sub_cancel] at h1
      rw [hl_swap, hq_eq] at h1
      exact add_left_cancel (h1.symm.trans h2)
    have ha1 := uVec_add_inj_pi hBst.1.le (by linarith [hBst.2.2, Real.pi_pos])
      (by linarith [A.hR0, Real.pi_pos]) A.hLpi hu1
    have ha2 := uVec_add_inj_pi (by linarith [hBst.1, Real.pi_pos]) hBst.2.2.le
      A.hR0 (by linarith [A.hLpi, Real.pi_pos]) hu2
    linarith [Real.pi_pos]
  · exact absurd (hs_swap.trans hl_eq.symm) hBs_ne_Bl

private lemma frozenBranches_st3_addTele_pos {s : FrozenState} {k : ℕ} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k .st3) : 1 ≤ b.addTele := by
  have he : 1 ≤ (frozenEntry s k .st3).add := by
    rw [frozenEntry_add]; unfold frozenEntryBase; simp
  unfold frozenBranches at hb; dsimp only at hb
  simp only [reduceCtorEq, ↓reduceIte] at hb
  split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl <;> (dsimp only; omega)
  · subst hb; dsimp only; omega

private lemma frozenBranches_prev_st3_set60_false {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hp3 : s.prev = .st3) (hb : b ∈ frozenBranches s k c)
    (ha0 : b.addTele = 0) : b.set60 = false := by
  by_cases hc3 : c = .st3
  · subst hc3; have := frozenBranches_st3_addTele_pos hb; omega
  unfold frozenBranches at hb; dsimp only at hb
  by_cases hc0 : c = .st0
  · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb; subst hb; rfl
  · simp only [hc0, hc3, hp3, ↓reduceIte] at hb
    split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    · rcases hb with rfl | rfl <;> rfl
    · subst hb; rfl

private lemma frozenBranches_prev_st3_atR_zero {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hp3 : s.prev = .st3) (hb : b ∈ frozenBranches s k c) :
    (frozenAdvance s k c b).atR.val = 0 := by
  unfold frozenAdvance; dsimp only
  by_cases hc0 : c = .st0
  · simp [hc0]
  · simp only [hc0, ↓reduceIte]
    unfold frozenBranches at hb; dsimp only at hb
    simp only [hc0, ↓reduceIte] at hb
    by_cases hc3 : c = .st3
    · simp only [hc3, ↓reduceIte] at hb
      split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      · rcases hb with rfl | rfl <;> rfl
      · subst hb; rfl
    · simp only [hc3, hp3, ↓reduceIte] at hb
      split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      · rcases hb with rfl | rfl <;> rfl
      · subst hb; rfl

private lemma frozenBranches_non22_set60_false {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hc3 : c ≠ .st3) (hn22 : ¬ (s.prev = .st2 ∧ c = .st2))
    (hb : b ∈ frozenBranches s k c) : b.set60 = false := by
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl | rfl <;> rfl

private lemma frozenBranches_budget_two_set60_loc {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c) (hbd : b.budget = .two) : b.set60 = false := by
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl | rfl <;> first | rfl | cases hbd

private lemma frozenBranch_reqNext_eq_uR {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c) : b.reqNext = b.uR := by
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl | rfl <;> rfl

private lemma frozenEntry_add_le_branch {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c) :
    (frozenEntry s k c).add ≤ b.addTele := by
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl | rfl <;> (dsimp only; omega)

private lemma v10_effective_state_ge2_fields {cap n : ℕ} (hn : 2 ≤ n) :
    (v10EffectiveState C r cap n).prev = (v10RawState C r n).prev ∧
    (v10EffectiveState C r cap n).prevPrev = (v10RawState C r n).prevPrev ∧
    (v10EffectiveState C r cap n).reqNext = (v10RawState C r n).reqNext := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold v10EffectiveState v10EffectiveRawState effectivePrefix frozenNormalize
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private lemma v10_effective_state_prev_ne_st3 {cap n : ℕ}
    (h : v10ColState C r (n + 1) ≠ .st3) : (v10EffectiveState C r cap n).prev ≠ .st3 := by
  unfold v10EffectiveState v10EffectiveRawState frozenNormalize; dsimp only
  split_ifs <;> (cases n with
    | zero => simp [effectivePrefix, v10RawState_prev, effectiveFirst_ne_st3 h]
    | succ m => cases m <;> simp [effectivePrefix, v10RawState_prev, h])

/-- Post-`.st3` sub-strip synchronization for `ch2B` when `2 ≤ Rm`: proves `v10ColState ≠ .st3`
for `rm ≥ 1`, `ch2B_postAllowed = true` for `rm ≥ 2`, and the saturation guard for `rm ≥ 2`. -/
private structure Ch2BPostSync (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (Lm Rm : ℕ) where
  ctxP : SubStripCtx C r (Lm + 2) (Rm - 1)
  hsmallP : ctxP.subConc 0 (Rm - 1 + 1) < 600 * ddeg
  htotP : ∀ j < Rm - 1, (ctxP.subRawState j).total = 0
  hno3_post : ∀ rm, 1 ≤ rm → rm < Rm → v10ColState C r (Lm + rm + 2) ≠ .st3
  hcol_st2 : ∀ j < Rm - 1, (ctxP.subColState j = .st2 ↔ v10ColState C r (Lm + 2 + j + 1) = .st2)
  hcol_eq : ∀ j, 1 ≤ j → j + 1 < Rm - 1 → ctxP.subColState j = v10ColState C r (Lm + 2 + j + 1)
  hpost_allowed : ∀ rm, 2 ≤ rm → rm < Rm → ∀ (p1x : Bool),
    (p1x = true ↔ 0 < (ctxP.subRawState (rm - 2)).inOneX.val) →
    ch2B_postAllowed rm p1x (v10EffectiveState C r 2 (Lm + rm))
      (if Lm + rm < intLen C r - 4 then v10ColState C r (Lm + rm + 2)
       else effectiveLast (v10ColState C r (Lm + rm + 2)))
      (if Lm + rm < intLen C r - 4 then v10RawBranch C r (Lm + rm)
       else frozenFinishBranch (v10EffectiveState C r 2 (Lm + rm)) (v10RawBranch C r (Lm + rm))) = true
  hpost_guard : ∀ rm, 2 ≤ rm → rm < Rm →
    (v10RawState C r (Lm + rm)).rClosed + (v10RawState C r (Lm + rm)).rTele = 2 →
    (v10RawBranch C r (Lm + rm)).addTele = 0 → (v10RawBranch C r (Lm + rm)).set60 = false

private lemma ch2B_post_sync_build {lf rf : Bool} {Lm Rm : ℕ} (hS : CleanStrip C r)
    (hD : intLen C r = Lm + Rm + 3) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hch2b : Ch2BMatches C r lf rf Lm Rm) (hRm : 2 ≤ Rm) :
    Nonempty (Ch2BPostSync C r Lm Rm) := by
  let sz := Rm - 1
  let ctxP : SubStripCtx C r (Lm + 2) sz :=
    SubStripCtx.ofCleanWin (intTEff_le_five_pi_div_six hT) (off := Lm + 2) (sz := sz) (by omega)
      (fun j hj => cleanAt_of_cleanStrip hS (by omega))
  have hU_eq : ∀ i : Fin sz, ctxP.U i = v10Upper C r (Lm + 2 + i.val + 1) := fun _ => rfl
  have hsmallP : ctxP.subConc 0 (sz + 1) < 600 * ddeg :=
    subStrip_subConc_lt_of_disjoint_credit hS hT (IntCreditV9.col3 hcol3 (by omega)) (by omega) (fun _ => rfl)
  have htotP_end : (ctxP.subRawState (sz - 1)).total = 0 :=
    hch2b.2.1 sz ctxP (by omega) (by omega) (fun _ => rfl) (fun _ => rfl)
  have htotP : ∀ j < sz, (ctxP.subRawState j).total = 0 := fun j hj => by
    have := ctxP.subRawState_total_mono hsmallP (show j ≤ sz - 1 by omega) (by omega); omega
  have hno3_post : ∀ rm, 1 ≤ rm → rm < Rm → v10ColState C r (Lm + rm + 2) ≠ .st3 := by
    intro rm h1 hlt h3
    have hcard := (v10ColState_st3_iff hS (by omega : 1 ≤ Lm + rm + 2) (by omega)).mp h3
    have hle2 := ctxP.sub_col_card_le_two hsmallP ⟨rm - 1, by omega⟩
    have hU : ctxP.U ⟨rm - 1, by omega⟩ = v10Upper C r (Lm + rm + 2) := by
      change v10Upper C r (Lm + 2 + (rm - 1) + 1) = _; congr 1; omega
    rw [hU] at hle2; omega
  have hcol_st2 : ∀ j < sz, (ctxP.subColState j = .st2 ↔ v10ColState C r (Lm + 2 + j + 1) = .st2) := by
    intro j hj
    rw [ctxP.sub_colState_st2_iff hsmallP hj, v10ColState_st2_iff (Lm + 2 + j + 1)]
    rfl
  have hcol_st0 : ∀ j < sz, (ctxP.subColState j = .st0 ↔ v10ColState C r (Lm + 2 + j + 1) = .st0) := by
    intro j hj
    rw [ctxP.sub_colState_st0_iff hj, v10ColState_st0_iff]
    rfl
  have hcol_eq : ∀ j, 1 ≤ j → j + 1 < sz → ctxP.subColState j = v10ColState C r (Lm + 2 + j + 1) := by
    intro j hj1 hj2
    unfold SubStripCtx.subColState v10ColState
    simp only [show j < sz by omega, ↓reduceDIte, hj1, hj2, true_and, hU_eq ⟨j, by omega⟩,
      show Lm + 2 + j + 1 - 1 = Lm + 2 + j by omega]
  have hcol_st1L : ∀ j, 1 ≤ j → j < sz →
      (ctxP.subColState j = .st1L ↔ v10ColState C r (Lm + 2 + j + 1) = .st1L) := by
    intro j hj1 hj2
    unfold SubStripCtx.subColState v10ColState
    simp only [hj2, ↓reduceDIte, hj1, true_and, hU_eq ⟨j, hj2⟩,
      show Lm + 2 + j + 1 - 1 = Lm + 2 + j by omega]
    split_ifs <;> simp
  have hcol_st1R : ∀ j, 1 ≤ j → j + 1 < sz →
      (ctxP.subColState j = .st1R ↔ v10ColState C r (Lm + 2 + j + 1) = .st1R) := fun j hj1 hj2 => by
    rw [hcol_eq j hj1 hj2]
  have hsub_add0 : ∀ j, j + 1 < sz → (frozenEntry (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))).add = 0 := by
    intro j hj
    have hbr := ctxP.subRawBranch_spec hsmallP hj
    have ht0 : (ctxP.subRawState (j + 1)).total = 0 := htotP (j + 1) hj
    by_cases hc0 : ctxP.subColState (j + 1) = .st0
    · rw [hc0]; unfold frozenEntry; simp [frozenMulti]
    · have ha : (ctxP.subRawBranch j).addTele = 0 := by
        change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
          (ctxP.subRawBranch j)).total = 0 at ht0
        unfold frozenAdvance FrozenState.total runDefect at ht0
        simp only [hc0, ↓reduceIte] at ht0; omega
      have hle := frozenEntry_add_le_branch hbr.1
      omega
  have hsub_ext_eq : ∀ j (hj : j + 1 < sz),
      ctxP.subMergedExternal ⟨j, by omega⟩ hj = mergedExternal C r (Lm + 2 + j + 1) := by
    intro j hj; unfold SubStripCtx.subMergedExternal mergedExternal mergedSupport
    simp only [hU_eq ⟨j, by omega⟩, hU_eq ⟨j + 1, hj⟩, Nat.add_assoc]
  have h22_budget_two : ∀ rm, 2 ≤ rm → rm < Rm →
      v10ColState C r (Lm + rm + 1) = .st2 → v10ColState C r (Lm + rm + 2) = .st2 →
      (v10RawBranch C r (Lm + rm)).budget = .two ∧ (v10RawBranch C r (Lm + rm)).set60 = false := by
    intro rm hrm2 hrmR hprev2 hc2
    set j := rm - 2
    have hj1 : j + 1 < sz := by omega
    have hm_eq : Lm + rm + 1 = Lm + 2 + j + 1 := by omega
    have hm2_eq : Lm + rm + 2 = Lm + 2 + (j + 1) + 1 := by omega
    have hp2 : ctxP.subColState j = .st2 := (hcol_st2 j (by omega)).mpr (by rw [← hm_eq]; exact hprev2)
    have hc2P : ctxP.subColState (j + 1) = .st2 := (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2)
    have hbrP := ctxP.subRawBranch_spec hsmallP hj1
    have hbrV := v10RawBranch_spec hS (n := Lm + rm) (by omega)
    have ht0 : (ctxP.subRawState (j + 1)).total = 0 := htotP (j + 1) hj1
    have hadd0 := hsub_add0 j hj1
    rw [hc2P] at hadd0
    have hp_raw : (ctxP.subRawState j).prev = .st2 := (ctxP.subRawState_prev j).trans hp2
    have hbdP : (ctxP.subRawBranch j).budget = .two := by
      have hb := hbrP.1; unfold frozenBranches at hb; dsimp only at hb
      simp only [hp_raw, hc2P, reduceCtorEq, and_self, ↓reduceIte, hadd0,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hEq | hEq | hEq
      · rw [hEq]
      · exfalso
        change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
          (ctxP.subRawBranch j)).total = 0 at ht0
        unfold frozenAdvance FrozenState.total runDefect at ht0
        rw [hc2P, hEq] at ht0; simp at ht0
      · exfalso
        change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
          (ctxP.subRawBranch j)).total = 0 at ht0
        unfold frozenAdvance FrozenState.total runDefect at ht0
        rw [hc2P, hEq] at ht0; simp at ht0
    have hrtP : (ctxP.subRouteAt j).budget = .two := by rw [← hbrP.2.1]; exact hbdP
    unfold SubStripCtx.subRouteAt at hrtP
    simp only [hj1, ↓reduceDIte, hp2, hc2P, and_self, ↓reduceIte] at hrtP
    have hmrg : MergedAt C r (Lm + 2 + j + 1) := by
      by_contra hnm; simp [hnm] at hrtP
    simp only [hmrg, ↓reduceIte] at hrtP
    have hle2 : (ctxP.subMergedExternal ⟨j, by omega⟩ hj1).card ≤ 2 := by
      by_contra hgt; simp [hgt] at hrtP
    have hbdV : (v10RawBranch C r (Lm + rm)).budget = .two := by
      have h1 := congrArg V10Route.budget hbrV.2
      change (v10RawBranch C r (Lm + rm)).budget = (v10RouteAt C r (Lm + rm + 1)).budget at h1
      rw [h1]; unfold v10RouteAt
      have hprev2' : v10ColState C r (Lm + 2 + j + 1) = .st2 := by rw [← hm_eq]; exact hprev2
      have hc2' : v10ColState C r (Lm + 2 + j + 1 + 1) = .st2 := by
        rw [show Lm + 2 + j + 1 + 1 = Lm + rm + 2 by omega]; exact hc2
      rw [hm_eq]
      simp only [hprev2', hc2', and_self, hmrg, ↓reduceIte]
      rw [← hsub_ext_eq j hj1]; simp [hle2]
    exact ⟨hbdV, frozenBranches_budget_two_set60_loc hbrV.1 hbdV⟩
  refine ⟨⟨ctxP, hsmallP, htotP, hno3_post, hcol_st2, hcol_eq, ?_, ?_⟩⟩
  · intro rm hrm2 hrmR p1x hp1x
    set j := rm - 2
    have hj1 : j + 1 < sz := by omega
    have hm1_eq : Lm + rm + 1 = Lm + 2 + j + 1 := by omega
    have hm2_eq : Lm + rm + 2 = Lm + 2 + (j + 1) + 1 := by omega
    set sE := v10EffectiveState C r 2 (Lm + rm)
    set cStep := if Lm + rm < intLen C r - 4 then v10ColState C r (Lm + rm + 2)
      else effectiveLast (v10ColState C r (Lm + rm + 2))
    set bStep := if Lm + rm < intLen C r - 4 then v10RawBranch C r (Lm + rm)
      else frozenFinishBranch sE (v10RawBranch C r (Lm + rm))
    have hcStep_ne3 : cStep ≠ .st3 := by
      dsimp only [cStep]; split_ifs
      · exact hno3_post rm (by omega) hrmR
      · exact effectiveLast_ne_st3 (hno3_post rm (by omega) hrmR)
    have hcStep_st2 : cStep = .st2 ↔ v10ColState C r (Lm + rm + 2) = .st2 := by
      dsimp only [cStep]; split_ifs
      · rfl
      · exact effectiveLast_st2_iff _
    have hsE_f := v10_effective_state_ge2_fields (C := C) (r := r) (cap := 2) (n := Lm + rm) (by omega)
    have hsE_prev : sE.prev = v10ColState C r (Lm + rm + 1) :=
      hsE_f.1.trans (v10RawState_prev (Lm + rm))
    have hsE_prevPrev : sE.prevPrev = v10ColState C r (Lm + rm) := by
      rw [hsE_f.2.1, show Lm + rm = (Lm + rm - 1) + 1 by omega, v10RawState_prevPrev,
        show Lm + rm - 1 + 1 = Lm + rm by omega]
    have hsE_reqNext : sE.reqNext = (v10RawState C r (Lm + rm)).reqNext := hsE_f.2.2
    unfold ch2B_postAllowed
    rw [ite_eq_right (show ¬ rm < 2 by omega)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨hcStep_ne3, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- Conjunct 2: ¬ (p1x = true ∧ cStep = .st2)
      by_cases hp1 : p1x = true
      · right; intro hc2
        have hc2_raw := hcStep_st2.mp hc2
        have hc2P : ctxP.subColState (j + 1) = .st2 := (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2_raw)
        have hox_pos : 0 < (ctxP.subRawState j).inOneX.val := hp1x.mp hp1
        have hadd := hsub_add0 j hj1
        rw [hc2P] at hadd
        unfold frozenEntry at hadd; simp [frozenMulti, hox_pos] at hadd
      · left; cases p1x <;> simp_all
    · -- Conjunct 3: ¬ (3 ≤ rm ∧ sE.reqNext = false ∧ sE.prevPrev = .st2 ∧ sE.prev = .st1L ∧ cStep = .st2)
      by_cases h3 : 3 ≤ rm
      · by_cases hrn : sE.reqNext = true
        · left; left; left; right; exact hrn
        · by_cases hpp : sE.prevPrev = .st2
          · by_cases hp1l : sE.prev = .st1L
            · right; intro hc2
              have hc2_raw := hcStep_st2.mp hc2
              have hc2P : ctxP.subColState (j + 1) = .st2 := (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2_raw)
              have hpp_raw : v10ColState C r (Lm + rm) = .st2 := hsE_prevPrev ▸ hpp
              have hp1l_raw : v10ColState C r (Lm + rm + 1) = .st1L := hsE_prev ▸ hp1l
              have hppP : ctxP.subColState (j - 1) = .st2 :=
                (hcol_st2 (j - 1) (by omega)).mpr (by rw [show Lm + 2 + (j - 1) + 1 = Lm + rm by omega]; exact hpp_raw)
              have hp1lP : ctxP.subColState j = .st1L :=
                (hcol_st1L j (by omega) (by omega)).mpr (by rw [← hm1_eq]; exact hp1l_raw)
              have hreq_f : (v10RawState C r (Lm + rm)).reqNext = false := by
                rw [← hsE_reqNext]; cases h : sE.reqNext; rfl; exact absurd h hrn
              have hreqP_f : (ctxP.subRawState j).reqNext = false := by
                have hjm1 : j = (j - 1) + 1 := by omega
                have hbrP := ctxP.subRawBranch_spec hsmallP (n := j - 1) (by omega)
                have hbrV := v10RawBranch_spec hS (n := Lm + rm - 1) (by omega)
                have hreqV_eq : (v10RawBranch C r (Lm + rm - 1)).uR = false := by
                  have h1 : (v10RawState C r ((Lm + rm - 1) + 1)).reqNext = false := by
                    simpa [show Lm + rm - 1 + 1 = Lm + rm by omega] using hreq_f
                  rw [v10RawState_succ (Lm + rm - 1)] at h1
                  unfold frozenAdvance at h1; dsimp only at h1
                  rwa [frozenBranch_reqNext_eq_uR hbrV.1] at h1
                have hrouteV_uR : (v10RouteAt C r (Lm + rm)).uR = false := by
                  have h1 := congrArg V10Route.uR hbrV.2
                  change (v10RawBranch C r (Lm + rm - 1)).uR = (v10RouteAt C r (Lm + rm - 1 + 1)).uR at h1
                  rw [show Lm + rm - 1 + 1 = Lm + rm by omega] at h1
                  rw [← h1]; exact hreqV_eq
                have hrouteP_uR : (ctxP.subRouteAt (j - 1)).uR = false := by
                  unfold SubStripCtx.subRouteAt
                  have hj_lt : j - 1 + 1 < sz := by omega
                  rw [dite_eq_left hj_lt]
                  have hm_eq0 : Lm + 2 + (j - 1) + 1 = Lm + rm := by omega
                  have hj1_eq : j - 1 + 1 = j := by omega
                  have hj2_eq : j - 1 + 2 = j + 1 := by omega
                  have hext := hsub_ext_eq (j - 1) hj_lt
                  rw [hm_eq0] at hext
                  rw [hm_eq0]
                  simp only [hj1_eq, hj2_eq, hppP, hp1lP, hc2P, hj1, frozenMulti,
                    reduceCtorEq, and_self, and_false, false_and,
                    true_or, decide_true, ↓reduceIte]
                  unfold v10RouteAt at hrouteV_uR
                  by_cases hmrg : MergedAt C r (Lm + rm)
                  · simp only [hmrg, hpp_raw, hp1l_raw, hc2_raw, frozenMulti, reduceCtorEq,
                      and_self, and_false, false_and, true_or, decide_true,
                      ↓reduceIte] at hrouteV_uR ⊢
                    have hLP := (subSpan_eq_v10Span_of_card2 hS ctxP hU_eq (i := j + 1) hj1
                      (by rw [← ctxP.sub_colState_st2_iff hsmallP hj1]; exact hc2P)).1
                    rw [show Lm + 2 + (j + 1) + 1 = Lm + rm + 2 by omega] at hLP
                    rw [hext, hLP]; exact hrouteV_uR
                  · simp only [hmrg, ↓reduceIte]
                have hbrP_uR : (ctxP.subRawBranch (j - 1)).uR = false := by
                  have := congrArg V10Route.uR hbrP.2.1; exact this.trans hrouteP_uR
                rw [hjm1]
                change (frozenAdvance (ctxP.subRawState (j - 1)) (j - 1 + 2)
                  (ctxP.subColState (j - 1 + 1)) (ctxP.subRawBranch (j - 1))).reqNext = false
                unfold frozenAdvance; dsimp only
                rw [frozenBranch_reqNext_eq_uR hbrP.1]; exact hbrP_uR
              have hadd := hsub_add0 j hj1
              have hpP_raw : (ctxP.subRawState j).prev = .st1L := (ctxP.subRawState_prev j).trans hp1lP
              have hppP_raw : (ctxP.subRawState j).prevPrev = .st2 := by
                have hjm1 : j = (j - 1) + 1 := by omega
                rw [hjm1]
                change (frozenAdvance (ctxP.subRawState (j - 1)) (j - 1 + 2)
                  (ctxP.subColState (j - 1 + 1)) (ctxP.subRawBranch (j - 1))).prevPrev = .st2
                unfold frozenAdvance; dsimp only; rw [ctxP.subRawState_prev (j - 1), hppP]
              have harP : (ctxP.subRawState j).atR.val ≠ 2 := by
                have hat0 := (subRawState_cap0_inv ctxP hsmallP (by omega : j < sz) (htotP j (by omega))).2.2.2.2
                simp [hat0]
              rw [hc2P] at hadd; unfold frozenEntry at hadd
              simp only [hpP_raw, hppP_raw, hreqP_f, show frozenMulti .st2 = true from rfl,
                true_and, and_true] at hadd
              split_ifs at hadd
            · left; right; exact hp1l
          · left; left; right; exact hpp
      · left; left; left; left; exact h3
    · -- Conjunct 4: ¬ (sE.prev = .st2 ∧ cStep = .st2 ∧ ¬ (bStep.budget = .two ∧ bStep.set60 = false))
      by_cases hp2 : sE.prev = .st2
      · by_cases hc2 : cStep = .st2
        · right
          have hprev2_raw : v10ColState C r (Lm + rm + 1) = .st2 := hsE_prev ▸ hp2
          have hc2_raw : v10ColState C r (Lm + rm + 2) = .st2 := hcStep_st2.mp hc2
          have h22 := h22_budget_two rm hrm2 hrmR hprev2_raw hc2_raw
          have hbStep_eq : bStep = v10RawBranch C r (Lm + rm) := by
            dsimp only [bStep]; split_ifs with hlt
            · rfl
            · exact frozenFinishBranch_of_ne_st1L
                (v10RawBranch_spec hS (n := Lm + rm) (by omega)).1 (by rw [hc2_raw]; decide)
          rw [hbStep_eq]; exact h22
        · left; right; exact hc2
      · left; left; exact hp2
    · -- Conjunct 5: ¬ (3 ≤ rm ∧ sE.prevPrev = .st2 ∧ sE.prev = .st1R ∧ cStep = .st2 ∧ ¬ (bStep.budget = .two ∧ bStep.uS = true))
      by_cases h3 : 3 ≤ rm
      · by_cases hpp : sE.prevPrev = .st2
        · by_cases hp1r : sE.prev = .st1R
          · by_cases hc2 : cStep = .st2
            · right
              have hpp_raw : v10ColState C r (Lm + rm) = .st2 := hsE_prevPrev ▸ hpp
              have hp1r_raw : v10ColState C r (Lm + rm + 1) = .st1R := hsE_prev ▸ hp1r
              have hc2_raw : v10ColState C r (Lm + rm + 2) = .st2 := hcStep_st2.mp hc2
              have hppP : ctxP.subColState (j - 1) = .st2 :=
                (hcol_st2 (j - 1) (by omega)).mpr (by rw [show Lm + 2 + (j - 1) + 1 = Lm + rm by omega]; exact hpp_raw)
              have hp1rP : ctxP.subColState j = .st1R :=
                (hcol_st1R j (by omega) hj1).mpr (by rw [← hm1_eq]; exact hp1r_raw)
              have hc2P : ctxP.subColState (j + 1) = .st2 :=
                (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2_raw)
              have hbrP := ctxP.subRawBranch_spec hsmallP hj1
              have hbrV := v10RawBranch_spec hS (n := Lm + rm) (by omega)
              have ht0 : (ctxP.subRawState (j + 1)).total = 0 := htotP (j + 1) hj1
              have hadd0 := hsub_add0 j hj1
              rw [hc2P] at hadd0
              have hpP_raw : (ctxP.subRawState j).prev = .st1R := (ctxP.subRawState_prev j).trans hp1rP
              have hppP_raw : (ctxP.subRawState j).prevPrev = .st2 := by
                have hjm1 : j = (j - 1) + 1 := by omega
                rw [hjm1]
                change (frozenAdvance (ctxP.subRawState (j - 1)) (j - 1 + 2)
                  (ctxP.subColState (j - 1 + 1)) (ctxP.subRawBranch (j - 1))).prevPrev = .st2
                unfold frozenAdvance; dsimp only; rw [ctxP.subRawState_prev (j - 1), hppP]
              have hbdP : (ctxP.subRawBranch j).budget = .two ∧ (ctxP.subRawBranch j).uS = true := by
                have hb := hbrP.1; unfold frozenBranches at hb; dsimp only at hb
                simp only [hpP_raw, hppP_raw, hc2P, reduceCtorEq, and_self, false_and, ↓reduceIte, hadd0,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with hEq | hEq
                · rw [hEq]; exact ⟨rfl, rfl⟩
                · exfalso
                  change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
                    (ctxP.subRawBranch j)).total = 0 at ht0
                  unfold frozenAdvance FrozenState.total runDefect at ht0
                  rw [hc2P, hEq] at ht0; simp at ht0
              have hrtP : (ctxP.subRouteAt j).budget = .two ∧ (ctxP.subRouteAt j).uS = true := by
                rw [← hbrP.2.1]; exact hbdP
              unfold SubStripCtx.subRouteAt at hrtP
              simp only [hj1, ↓reduceDIte, hp1rP, hc2P, hppP, show 1 ≤ j by omega, and_self,
                reduceCtorEq, false_and, ↓reduceIte] at hrtP
              have hmrg : MergedAt C r (Lm + 2 + j + 1) := by
                by_contra hnm; simp [hnm] at hrtP
              simp only [hmrg, ↓reduceIte] at hrtP
              have hstar : (ctxP.subMergedExternal ⟨j, by omega⟩ hj1).card ≤ 2 ∨
                  dist (mergedApex C r (Lm + 2 + j + 1)) (ctxP.subRightPoint (j - 1)) = 1 := by
                by_contra hns; simp [hns] at hrtP
              have hRP := (subSpan_eq_v10Span_of_card2 hS ctxP hU_eq (i := j - 1) (by omega)
                (by rw [← ctxP.sub_colState_st2_iff hsmallP (by omega)]; exact hppP)).2
              rw [show Lm + 2 + (j - 1) + 1 = Lm + rm by omega] at hRP
              have hstarV : (mergedExternal C r (Lm + rm + 1)).card ≤ 2 ∨
                  dist (mergedApex C r (Lm + rm + 1)) (v10RightPoint C r (Lm + rm)) = 1 := by
                rw [← hRP, hm1_eq, ← hsub_ext_eq j hj1]; exact hstar
              have hrtV : (v10RouteAt C r (Lm + rm + 1)).budget = .two ∧
                  (v10RouteAt C r (Lm + rm + 1)).uS = true ∧
                  (v10RouteAt C r (Lm + rm + 1)).uR = false := by
                unfold v10RouteAt
                rw [hm1_eq] at *
                simp only [hmrg, show v10ColState C r (Lm + 2 + j + 1) = .st1R from hm1_eq ▸ hp1r_raw,
                  show v10ColState C r (Lm + 2 + j + 1 + 1) = .st2 by
                    rw [show Lm + 2 + j + 1 + 1 = Lm + rm + 2 by omega]; exact hc2_raw,
                  show v10ColState C r (Lm + 2 + j + 1 - 1) = .st2 by
                    rw [show Lm + 2 + j + 1 - 1 = Lm + rm by omega]; exact hpp_raw,
                  and_self, reduceCtorEq, false_and, ↓reduceIte]
                rw [show Lm + 2 + j + 1 - 1 = Lm + rm by omega]
                simp [hstarV]
              have hbrV_eq : (v10RawBranch C r (Lm + rm)).budget = .two ∧
                  (v10RawBranch C r (Lm + rm)).uS = true ∧
                  (v10RawBranch C r (Lm + rm)).uR = false := by
                have h1 := hbrV.2
                exact ⟨(congrArg V10Route.budget h1).trans hrtV.1,
                  (congrArg V10Route.uS h1).trans hrtV.2.1,
                  (congrArg V10Route.uR h1).trans hrtV.2.2⟩
              have hbStep_eq : bStep = v10RawBranch C r (Lm + rm) := by
                dsimp only [bStep]; split_ifs
                · rfl
                · simp [frozenFinishBranch, hbrV_eq.2.2]
              rw [hbStep_eq]; exact ⟨hbrV_eq.1, hbrV_eq.2.1⟩
            · left; right; exact hc2
          · left; left; right; exact hp1r
        · left; left; left; right; exact hpp
      · left; left; left; left; exact h3
  · intro rm hrm2 hrmR _ _
    by_cases h22 : (v10RawState C r (Lm + rm)).prev = .st2 ∧ v10ColState C r (Lm + rm + 2) = .st2
    · exact (h22_budget_two rm hrm2 hrmR (v10RawState_prev (Lm + rm) ▸ h22.1) h22.2).2
    · exact frozenBranches_non22_set60_false (hno3_post rm (by omega) hrmR) h22
        (v10RawBranch_spec hS (n := Lm + rm) (by omega)).1

/-- Universal saturation guard for `ch2B` across ALL `k < L = Lm + Rm`. -/
private lemma ch2B_guard_all {lf rf : Bool} {Lm Rm : ℕ} (hS : CleanStrip C r)
    (hD : intLen C r = Lm + Rm + 3) (_hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hch2b : Ch2BMatches C r lf rf Lm Rm)
    (hpost : 2 ≤ Rm → Ch2BPostSync C r Lm Rm) :
    ∀ k < Lm + Rm,
      (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 →
      (v10RawBranch C r k).addTele = 0 → (v10RawBranch C r k).set60 = false := by
  have hst3_Lm : v10ColState C r (Lm + 1) = .st3 :=
    (v10ColState_st3_iff hS (by omega : 1 ≤ Lm + 1) (by omega)).mpr (by
      have hle := v10Upper_card_le_three hS (by omega : 1 ≤ Lm + 1) (by omega)
      have hge := hcol3.2.2; rw [v10Upper_succ] at hle ⊢; omega)
  intro k hk hsum ha0
  by_cases hpre : k + 2 ≤ Lm
  · exfalso
    have h0 := hch2b.1 (by omega)
    have hmon := v10RawState_total_mono hS (show k ≤ Lm - 2 by omega) (by omega)
    have htk0 : (v10RawState C r k).total = 0 := by omega
    unfold FrozenState.total runDefect at htk0; omega
  · by_cases hstep3 : k + 1 = Lm
    · exfalso
      have hbr := (v10RawBranch_spec hS (n := k) (by omega)).1
      rw [show k + 2 = Lm + 1 by omega, hst3_Lm] at hbr
      have := frozenBranches_st3_addTele_pos hbr; omega
    · by_cases hat3 : k = Lm
      · rw [hat3] at ha0 ⊢
        have hp3 : (v10RawState C r Lm).prev = .st3 := (v10RawState_prev Lm).trans hst3_Lm
        exact frozenBranches_prev_st3_set60_false hp3 (v10RawBranch_spec hS (n := Lm) (by omega)).1 ha0
      · by_cases hrm1 : k = Lm + 1
        · rw [hrm1] at ha0 ⊢
          have hp3 : (v10RawState C r Lm).prev = .st3 := (v10RawState_prev Lm).trans hst3_Lm
          have har0 : (v10RawState C r (Lm + 1)).atR.val = 0 := by
            rw [v10RawState_succ Lm]
            exact frozenBranches_prev_st3_atR_zero hp3 (v10RawBranch_spec hS (n := Lm) (by omega)).1
          cases h6 : (v10RawBranch C r (Lm + 1)).set60
          · rfl
          · exfalso
            have h := frozenBranches_set60_addTele_zero
              (v10RawBranch_spec hS (n := Lm + 1) (by omega)).1 ha0 h6
            omega
        · have hrm2 : 2 ≤ k - Lm := by omega
          have hps := hpost (by omega)
          have hk_eq : Lm + (k - Lm) = k := by omega
          rw [← hk_eq] at hsum ha0 ⊢
          exact hps.hpost_guard (k - Lm) hrm2 (by omega) hsum ha0

/-- Shared post-`.st3` chain execution in `ch2B_table` from `k = Lm` to `k = L = Lm + Rm`. -/
private lemma ch2B_post_exec_chain {lf rf : Bool} {Lm Rm : ℕ} (_hS : CleanStrip C r)
    (hD : intLen C r = Lm + Rm + 3) (hD4 : 4 ≤ intLen C r)
    (_hch2b : Ch2BMatches C r lf rf Lm Rm)
    (hpost : 2 ≤ Rm → Ch2BPostSync C r Lm Rm)
    (htr_all : ∀ k < Lm + Rm,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2)))
    (hRm1 : 1 ≤ Rm)
    (hlt_Lm : ch2B_ctrlPost Lm 0 lf false (v10EffectiveState C r 2 Lm) < ch2B_N)
    (hcnt_Lm : Cap2CntInv (v10EffectiveState C r 2 Lm))
    (hag_Lm : -1 ≤ (v10EffectiveState C r 2 Lm).age) :
    let n := intLen C r - 4
    let sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
      (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
    ∃ p1xSeq : ℕ → Bool,
      p1xSeq 0 = false ∧
      (∀ rm < Rm,
        let k := Lm + rm
        let s := v10EffectiveState C r 2 k
        let c := if k < n then v10ColState C r (k + 2) else effectiveLast (v10ColState C r (k + 2))
        let b := if k < n then v10RawBranch C r k else frozenFinishBranch s (v10RawBranch C r k)
        let s' := if k < n then v10EffectiveState C r 2 (k + 1) else sF
        ch2B_ctrlPost Lm rm lf (p1xSeq rm) s < ch2B_N ∧
        ch2B_ctrlPost Lm (rm + 1) lf (p1xSeq (rm + 1)) s' < ch2B_N ∧
        (ch2B_ctrlPost Lm rm lf (p1xSeq rm) s, ch2B_ctrlPost Lm (rm + 1) lf (p1xSeq (rm + 1)) s',
          b.params s c) ∈ ch2B_table.edges) ∧
      (ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF < ch2B_N ∧ Cap2CntInv sF ∧ -1 ≤ sF.age) := by
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hL_eq : L = Lm + Rm := by omega
  have hn_eq : n = Lm + Rm - 1 := by omega
  set sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
  have hfin_eq_L : v10EffectiveState C r 2 L =
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
        (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
    have htr_n := htr_all n (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [show L = n + 1 by omega]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2) (v10ColState C r (n + 2)) := by
    rw [← hfin_eq_L, show L = n + 1 by omega]; exact htr_all n (by omega)
  have hfin_props := finish_last_state_props hfin_raw
  obtain ⟨p1xSeq, hp1x0, hp1xS⟩ : ∃ p1xSeq : ℕ → Bool, p1xSeq 0 = false ∧
      ∀ rm, p1xSeq (rm + 1) =
        ch2B_nextP1x rm (p1xSeq rm) (v10EffectiveState C r 2 (Lm + rm))
          (if Lm + rm < n then v10ColState C r (Lm + rm + 2)
           else effectiveLast (v10ColState C r (Lm + rm + 2))) :=
    ⟨Nat.rec false fun rm acc =>
      ch2B_nextP1x rm acc (v10EffectiveState C r 2 (Lm + rm))
        (if Lm + rm < n then v10ColState C r (Lm + rm + 2)
         else effectiveLast (v10ColState C r (Lm + rm + 2))), rfl, fun _ => rfl⟩
  have hp1x_sync : ∀ (hRm2 : 2 ≤ Rm) (rm : ℕ), 2 ≤ rm → rm < Rm →
      (p1xSeq rm = true ↔ 0 < ((hpost hRm2).ctxP.subRawState (rm - 2)).inOneX.val) := by
    intro hRm2 rm hrm2 hrmR
    induction hrm2 with
    | refl =>
      rw [hp1xS 1]; unfold ch2B_nextP1x
      simp only [show (1 : ℕ) ≤ 1 by omega, ↓reduceIte, Bool.false_eq_true]
      simp [SubStripCtx.subRawState, frozenInit]
    | @step m hle ih =>
      have hm_lo : 2 ≤ m := hle
      have hm_lt : m < Rm := by omega
      have hih := ih hm_lt
      set hps := hpost hRm2
      have hkn : Lm + m < n := by omega
      rw [hp1xS m]; unfold ch2B_nextP1x
      simp only [show ¬ m ≤ 1 by omega, hkn, ↓reduceIte]
      have hprev_eq : ((v10EffectiveState C r 2 (Lm + m)).prev = .st2) ↔
          (hps.ctxP.subRawState (m - 2)).prev = .st2 := by
        rw [(v10_effective_state_fields (C := C) (r := r) 2 (Lm + m)).2.2.2.2.2, v10RawState_prev,
          hps.ctxP.subRawState_prev (m - 2), hps.hcol_st2 (m - 2) (by omega),
          show Lm + 2 + (m - 2) + 1 = Lm + m + 1 by omega]
      have hc_eq : v10ColState C r (Lm + m + 2) = hps.ctxP.subColState (m - 1) := by
        have h1 : Lm + 2 + (m - 1) + 1 = Lm + m + 2 := by omega
        rw [← h1, hps.hcol_eq (m - 1) (by omega) (by omega)]
      have hstep_ox : ((hps.ctxP.subRawState (m + 1 - 2)).inOneX.val) =
          (frozenNextOneX (hps.ctxP.subRawState (m - 2)) (m - 2 + 2) (hps.ctxP.subColState (m - 1))).val := by
        rw [show m + 1 - 2 = (m - 2) + 1 by omega]
        change (frozenAdvance (hps.ctxP.subRawState (m - 2)) (m - 2 + 2)
          (hps.ctxP.subColState (m - 2 + 1)) (hps.ctxP.subRawBranch (m - 2))).inOneX.val = _
        unfold frozenAdvance; dsimp only; rw [show m - 2 + 1 = m - 1 by omega]
      change _ ↔ 0 < (hps.ctxP.subRawState (m + 1 - 2)).inOneX.val
      rw [hstep_ox, hc_eq]
      unfold frozenNextOneX
      by_cases h1x : hps.ctxP.subColState (m - 1) = .st1X
      · have hfm : frozenMulti (hps.ctxP.subRawState (m - 2)).prev = true ↔
            (hps.ctxP.subRawState (m - 2)).prev = .st2 := by
          have hne3 : (hps.ctxP.subRawState (m - 2)).prev ≠ .st3 := by
            rw [hps.ctxP.subRawState_prev]; exact hps.ctxP.sub_colState_ne_st3 hps.hsmallP (m - 2)
          cases hp : (hps.ctxP.subRawState (m - 2)).prev <;> simp_all [frozenMulti]
        simp only [h1x, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, hprev_eq, hih]
        by_cases hfm' : frozenMulti (hps.ctxP.subRawState (m - 2)).prev = true
        · simp only [hfm', ↓reduceIte]
          have hst2 := hfm.mp hfm'
          constructor
          · intro _; split_ifs <;> decide
          · intro _; exact Or.inl hst2
        · simp only [hfm']
          have hnst2 : (hps.ctxP.subRawState (m - 2)).prev ≠ .st2 := mt hfm.mpr hfm'
          simp [hnst2]
      · simp [h1x]
  have hinv_post : ∀ rm ≤ Rm,
      let k := Lm + rm
      let s := if k < L then v10EffectiveState C r 2 k else sF
      ch2B_ctrlPost Lm rm lf (p1xSeq rm) s < ch2B_N ∧ Cap2CntInv s ∧ -1 ≤ s.age := by
    intro rm hrm; induction rm with
    | zero =>
      simp only [Nat.add_zero, show Lm < L by omega, ↓reduceIte, hp1x0]
      exact ⟨hlt_Lm, hcnt_Lm, hag_Lm⟩
    | @succ m ih =>
      obtain ⟨hlt_m, hcnt_m, hag_m⟩ := ih (by omega)
      have hmL : Lm + m < L := by omega
      simp only [hmL, ↓reduceIte] at hlt_m hcnt_m hag_m
      have hallow : ch2B_postAllowed m (p1xSeq m) (v10EffectiveState C r 2 (Lm + m))
          (if Lm + m < n then v10ColState C r (Lm + m + 2) else effectiveLast (v10ColState C r (Lm + m + 2)))
          (if Lm + m < n then v10RawBranch C r (Lm + m) else frozenFinishBranch (v10EffectiveState C r 2 (Lm + m)) (v10RawBranch C r (Lm + m))) = true := by
        by_cases hm2 : m < 2
        · unfold ch2B_postAllowed; simp [hm2]
        · have hRm2 : 2 ≤ Rm := by omega
          exact (hpost hRm2).hpost_allowed m (by omega) (by omega) (p1xSeq m) (hp1x_sync hRm2 m (by omega) (by omega))
      have hne3 : m ≠ 0 → (if Lm + m < n then v10ColState C r (Lm + m + 2) else effectiveLast (v10ColState C r (Lm + m + 2))) ≠ .st3 := by
        intro hm0; have hRm2 : 2 ≤ Rm := by omega
        split_ifs
        · exact (hpost hRm2).hno3_post m (by omega) (by omega)
        · exact effectiveLast_ne_st3 ((hpost hRm2).hno3_post m (by omega) (by omega))
      by_cases hkn : Lm + m < n
      · have htr_m := htr_all (Lm + m) (by omega)
        have hst := ch2B_step_post hlt_m hne3 hcnt_m hag_m (by simpa only [hkn, ↓reduceIte] using htr_m) hallow
        have hp1x_eq : ch2B_nextP1x m (p1xSeq m) (v10EffectiveState C r 2 (Lm + m)) (v10ColState C r (Lm + m + 2)) = p1xSeq (m + 1) := by
          rw [hp1xS m]; simp only [hkn, ↓reduceIte]
        simp only [hkn, ↓reduceIte, hp1x_eq] at hst
        dsimp only
        rw [ite_eq_left (show Lm + (m + 1) < L by omega), show Lm + (m + 1) = Lm + m + 1 by omega]
        exact ⟨hst.1, hst.2.1.1, hst.2.1.2⟩
      · have hmeq : Lm + m = n := by omega
        have htr_f : (frozenFinishBranch (v10EffectiveState C r 2 (Lm + m)) (v10RawBranch C r (Lm + m)), sF) ∈
            frozenTransitions 2 (v10EffectiveState C r 2 (Lm + m)) (Lm + m + 2)
              (effectiveLast (v10ColState C r (Lm + m + 2))) := by
          rw [hmeq]; exact hfin_props.1
        have hst := ch2B_step_post hlt_m hne3 hcnt_m hag_m (by simpa only [hkn, ↓reduceIte] using htr_f) hallow
        have hp1x_eq : ch2B_nextP1x m (p1xSeq m) (v10EffectiveState C r 2 (Lm + m)) (effectiveLast (v10ColState C r (Lm + m + 2))) = p1xSeq (m + 1) := by
          rw [hp1xS m]; simp only [hkn, ↓reduceIte]
        simp only [hkn, ↓reduceIte, hp1x_eq] at hst
        dsimp only
        rw [ite_eq_right (show ¬ Lm + (m + 1) < L by omega)]
        exact ⟨hst.1, hst.2.1.1, hst.2.1.2⟩
  refine ⟨p1xSeq, hp1x0, ?_, ?_⟩
  · intro rm hrm
    obtain ⟨hlt_m, hcnt_m, hag_m⟩ := hinv_post rm (by omega)
    simp only [show Lm + rm < L by omega, ↓reduceIte] at hlt_m hcnt_m hag_m
    have hallow : ch2B_postAllowed rm (p1xSeq rm) (v10EffectiveState C r 2 (Lm + rm))
        (if Lm + rm < n then v10ColState C r (Lm + rm + 2) else effectiveLast (v10ColState C r (Lm + rm + 2)))
        (if Lm + rm < n then v10RawBranch C r (Lm + rm) else frozenFinishBranch (v10EffectiveState C r 2 (Lm + rm)) (v10RawBranch C r (Lm + rm))) = true := by
      by_cases hm2 : rm < 2
      · unfold ch2B_postAllowed; simp [hm2]
      · have hRm2 : 2 ≤ Rm := by omega
        exact (hpost hRm2).hpost_allowed rm (by omega) hrm (p1xSeq rm) (hp1x_sync hRm2 rm (by omega) hrm)
    have hne3 : rm ≠ 0 → (if Lm + rm < n then v10ColState C r (Lm + rm + 2) else effectiveLast (v10ColState C r (Lm + rm + 2))) ≠ .st3 := by
      intro hm0; have hRm2 : 2 ≤ Rm := by omega
      split_ifs
      · exact (hpost hRm2).hno3_post rm (by omega) hrm
      · exact effectiveLast_ne_st3 ((hpost hRm2).hno3_post rm (by omega) hrm)
    by_cases hkn : Lm + rm < n
    · have hst := ch2B_step_post hlt_m hne3 hcnt_m hag_m
        (by simpa only [hkn, ↓reduceIte] using htr_all (Lm + rm) (by omega)) hallow
      have hp1x_eq : ch2B_nextP1x rm (p1xSeq rm) (v10EffectiveState C r 2 (Lm + rm)) (v10ColState C r (Lm + rm + 2)) = p1xSeq (rm + 1) := by
        rw [hp1xS rm]; simp only [hkn, ↓reduceIte]
      simp only [hkn, ↓reduceIte, hp1x_eq] at hst
      simp only [hkn, ↓reduceIte]; exact ⟨hlt_m, hst.1, hst.2.2⟩
    · have hmeq : Lm + rm = n := by omega
      have htr_f : (frozenFinishBranch (v10EffectiveState C r 2 (Lm + rm)) (v10RawBranch C r (Lm + rm)), sF) ∈
          frozenTransitions 2 (v10EffectiveState C r 2 (Lm + rm)) (Lm + rm + 2)
            (effectiveLast (v10ColState C r (Lm + rm + 2))) := by
        rw [hmeq]; exact hfin_props.1
      have hst := ch2B_step_post hlt_m hne3 hcnt_m hag_m (by simpa only [hkn, ↓reduceIte] using htr_f) hallow
      have hp1x_eq : ch2B_nextP1x rm (p1xSeq rm) (v10EffectiveState C r 2 (Lm + rm)) (effectiveLast (v10ColState C r (Lm + rm + 2))) = p1xSeq (rm + 1) := by
        rw [hp1xS rm]; simp only [hkn, ↓reduceIte]
      simp only [hkn, ↓reduceIte, hp1x_eq] at hst
      simp only [hkn, ↓reduceIte]; exact ⟨hlt_m, hst.1, hst.2.2⟩
  · have h := hinv_post Rm le_rfl
    simp only [show ¬ Lm + Rm < L by omega, ↓reduceIte] at h; exact h

/-- Refutation of `SingleIntervalRefuted.ch2B` (normal `ch2B_table` + `2!!`-before-`.st3` bridge). -/
private theorem refute_ch2B {lf rf : Bool} {Lm Rm : ℕ} (hS : CleanStrip C r)
    (hD : intLen C r = Lm + Rm + 3) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
    (hch2b : Ch2BMatches C r lf rf Lm Rm) (hmiss : ch2BCanon lf rf Lm Rm = none) : False := by
  have hne0 : ¬ (Lm = 0 ∧ Rm = 0) := by
    rintro ⟨rfl, rfl⟩
    have hlf : lf = false := by simpa using hch2b.2.2.2.1
    have hrf : rf = false := by simpa using hch2b.2.2.2.2
    rw [hlf, hrf] at hmiss; exact absurd hmiss (by decide)
  have hD4 : 4 ≤ intLen C r := by omega
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_eq : L = Lm + Rm := by omega
  have hL_n1 : L = n + 1 := by omega
  have hst3_Lm : v10ColState C r (Lm + 1) = .st3 :=
    (v10ColState_st3_iff hS (by omega : 1 ≤ Lm + 1) (by omega)).mpr (by
      have hle := v10Upper_card_le_three hS (by omega : 1 ≤ Lm + 1) (by omega)
      have hge := hcol3.2.2; rw [v10Upper_succ] at hle ⊢; omega)
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans hch2b.2.2.1
  have hpost : 2 ≤ Rm → Ch2BPostSync C r Lm Rm := fun hRm2 =>
    Classical.choice (ch2B_post_sync_build hS hD hT hcol3 hch2b hRm2)
  have hguard_all := ch2B_guard_all hS hD hT hcol3 hch2b hpost
  have htr_all : ∀ k < Lm + Rm,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2)) :=
    fun k hk => v10_effective_transition_of_total hS (by omega)
      (htot_all k (by omega)) (htot_all (k + 1) (by omega)) (hguard_all k hk)
  set sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
  have hfin_eq_L : v10EffectiveState C r 2 L =
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
        (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
    have htr_n := htr_all n (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [hL_n1]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2) (v10ColState C r (n + 2)) := by
    rw [← hfin_eq_L, hL_n1]; exact htr_all n (by omega)
  have hfin_props := finish_last_state_props hfin_raw
  have hrf_sF : rf = (decide (2 ≤ Rm) && decide (sF.prev = .st2)) := by
    rw [hch2b.2.2.2.2]
    have hprev_iff : sF.prev = .st2 ↔ v10ColState C r (intLen C r - 2) = .st2 := by
      rw [hfin_props.2.2.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 2 L).2.2.2.2.2,
        v10RawState_prev L, show L + 1 = intLen C r - 2 by omega]
    rw [decide_eq_decide.mpr hprev_iff]
  have hinit_b := ch2B_init_dom (effectiveFirst (v10ColState C r 1)) (effectiveFirst_ne_st1L _)
  have hinit_cnt : Cap2CntInv (frozenInit (effectiveFirst (v10ColState C r 1))) := by
    cases effectiveFirst (v10ColState C r 1) <;> simp [frozenInit, V10ColState.is3, Cap2CntInv]
  have hinit_ag : -1 ≤ (frozenInit (effectiveFirst (v10ColState C r 1))).age := by
    cases effectiveFirst (v10ColState C r 1) <;> simp [frozenInit]
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith) (cleanStrip_intervalFlags hS (by omega))
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hpre_inv : ∀ (hLm1 : 1 ≤ Lm), ∀ k, k ≤ Lm - 1 →
      (k = Lm - 1 → 2 ≤ Lm → (v10RawState C r (Lm - 1)).total ≤ 1) →
      ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k) < ch2B_N ∧
      Cap2CntInv (v10EffectiveState C r 2 k) ∧ -1 ≤ (v10EffectiveState C r 2 k).age := by
    intro hLm1 k hk hlast_le1; induction k with
    | zero =>
      have hne3 : effectiveFirst (v10ColState C r 1) ≠ .st3 := effectiveFirst_ne_st3 (hfirst 0 (by omega))
      have h0 := hinit_b.1; simp only [hne3, ↓reduceIte] at h0
      rw [v10_effective_init_eq (htot_all 0 (by omega))]
      exact ⟨h0, hinit_cnt, hinit_ag⟩
    | succ j ih =>
      obtain ⟨hlt, hcnt, hag⟩ := ih (by omega) (fun h => by omega)
      have hj_t0 : (v10EffectiveState C r 2 j).total = 0 := by
        rw [v10_effective_state_total (htot_all j (by omega))]
        have h0 := hch2b.1 (by omega)
        have hmon := v10RawState_total_mono hS (show j ≤ Lm - 2 by omega) (by omega); omega
      have hj1_le1 : (v10EffectiveState C r 2 (j + 1)).total ≤ 1 := by
        rw [v10_effective_state_total (htot_all (j + 1) (by omega))]
        by_cases hlast : j + 1 = Lm - 1
        · rw [hlast]; exact hlast_le1 hlast (by omega)
        · have h0 := hch2b.1 (by omega)
          have hmon := v10RawState_total_mono hS (show j + 1 ≤ Lm - 2 by omega) (by omega); omega
      have hst := ch2B_step_pre_cont hlt (by omega) (hfirst (j + 1) (by omega)) hcnt hj_t0 hag
        (htr_all j (by omega)) hj1_le1
      exact ⟨hst.1, hst.2.1.1, hst.2.1.2⟩
  -- Case split: `2!!`-before-`.st3` vs normal `ch2B_table`
  by_cases h2b_pre : 2 ≤ Lm ∧ 1 < (v10RawState C r (Lm - 1)).total
  · -- **`2!!`-before-`.st3` branch (`ch2B_twoBang_extTable`)**
    obtain ⟨hLm2, hgt1_raw⟩ := h2b_pre
    obtain ⟨hlt_m2, hcnt_m2, hag_m2⟩ := hpre_inv (by omega) (Lm - 2) (by omega) (fun h => by omega)
    set s_m2 := v10EffectiveState C r 2 (Lm - 2)
    set s_m1 := v10EffectiveState C r 2 (Lm - 1)
    have hs_m2_t0 : s_m2.total = 0 := by
      rw [v10_effective_state_total (htot_all (Lm - 2) (by omega))]; exact hch2b.1 hLm2
    have hs_m2_p3 : s_m2.prev ≠ .st3 :=
      v10_effective_state_prev_ne_st3 (hfirst (Lm - 2) (by omega))
    have hs_m1_gt1 : 1 < s_m1.total := by
      rw [v10_effective_state_total (htot_all (Lm - 1) (by omega))]; exact hgt1_raw
    have hlf_eq : (decide (2 ≤ Lm - 1 + 1) && !s_m1.leftBusy && decide (s_m1.inOneX.val ≠ 1)) = lf := by
      rw [hch2b.2.2.2.1, show Lm - 1 + 1 = Lm by omega]
      have hf := v10_effective_state_fields (C := C) (r := r) 2 (Lm - 1)
      rw [hf.1, hf.2.1]
    set cid := ch2B_ctrlPre (Lm - 1) s_m2
    have hcid_eq : ch2B_ctrlPre (Lm - 2 + 1) s_m2 = cid := by congr 1; omega
    have hcid_lt : cid < ch2B_N := hcid_eq ▸ hlt_m2
    have hcid_lt' : ch2B_ctrlPre (Lm - 1) s_m2 < ch2B_N := hcid_lt
    have hLm_ne3 : v10ColState C r Lm ≠ .st3 := by
      rw [show Lm = Lm - 1 + 1 by omega]; exact hfirst (Lm - 1) (by omega)
    have htr1 : (v10RawBranch C r (Lm - 2), s_m1) ∈
        frozenTransitions 2 s_m2 (Lm - 1 + 1) (v10ColState C r Lm) := by
      have h := htr_all (Lm - 2) (by omega)
      simpa only [show Lm - 2 + 1 = Lm - 1 by omega, show Lm - 2 + 2 = Lm by omega,
        show Lm - 1 + 1 = Lm by omega] using h
    by_cases hRm0 : Rm = 0
    · -- `Rm = 0`: the `.st3` step IS the final finish step (`Lm - 1 = n`)
      have hn_m1 : Lm - 1 = n := by omega
      have htr2 : (frozenFinishBranch s_m1 (v10RawBranch C r (Lm - 1)), sF) ∈
          frozenTransitions 2 s_m1 (Lm - 1 + 2) .st3 := by
        have h1 : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n), sF) ∈
            frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2)
              (effectiveLast (v10ColState C r (n + 2))) := hfin_props.1
        rw [← hn_m1] at h1
        have hst3' : effectiveLast (v10ColState C r (Lm - 1 + 2)) = .st3 := by
          rw [show Lm - 1 + 2 = Lm + 1 by omega, hst3_Lm]; rfl
        rw [hst3'] at h1
        exact h1
      have hbr2 := ch2B_twoBang_step_bridge hcid_lt' (by omega) hs_m2_p3 hLm_ne3
        hcnt_m2 hs_m2_t0 hag_m2 htr1 hs_m1_gt1 htr2
      rw [hlf_eq, show Lm - 1 + 1 = Lm by omega] at hbr2
      set cid2 := ch2B_ctrlPost Lm 0 lf false sF
      set r1 := (v10RawBranch C r (Lm - 2)).params s_m2 (v10ColState C r Lm)
      set r2 := (frozenFinishBranch s_m1 (v10RawBranch C r (Lm - 1))).params s_m1 .st3
      set T := ch2B_twoBang_extTable cid cid2 r1 r2
      have hTok : T.closedOK = true := ch2B_twoBang_extTable_closedOK hcid_lt hbr2.1 hbr2.2.2
      let ctrl : ℕ → ℕ := fun k =>
        if k ≤ Lm - 2 then ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k)
        else if k = Lm - 1 then ch2B_N
        else cid2
      let P_out := poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
        sF.prev.hasL sF.merged sF.prev.is3 false 0 (T.poolAt cid2)
      have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true := by
        dsimp only [P_out]; rw [ch2B_twoBang_extTable_poolAt_lt hbr2.1]
        exact ch2B_close (lm := Lm) (rm := 0) (lf := lf) (rf := rf) (p1x := false) (s := sF)
          hbr2.1 (hRm0 ▸ hne0) hbr2.2.1.1 hbr2.2.1.2 (hRm0 ▸ hrf_sF) (hRm0 ▸ hmiss)
      have hctrl_end : ctrl (n + 1) = cid2 := by
        simp only [ctrl, show ¬ n + 1 ≤ Lm - 2 by omega, show ¬ n + 1 = Lm - 1 by omega, ↓reduceIte]
      have hinit_ne3 : effectiveFirst (v10ColState C r 1) ≠ .st3 := effectiveFirst_ne_st3 (hfirst 0 (by omega))
      have hinit_lt : ch2B_ctrlPre 1 (frozenInit (effectiveFirst (v10ColState C r 1))) < ch2B_N := by
        have := hinit_b.1; simpa only [hinit_ne3, ↓reduceIte] using this
      have hinit_pool : poolLeBool DP10.leBool
          (ch2B_table.poolAt (ch2B_ctrlPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
          (poolInitRunFromFrontier false false (effectiveFirst (v10ColState C r 1)).hasL
            (effectiveFirst (v10ColState C r 1)).qExt
            (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
        have := hinit_b.2; simpa only [hinit_ne3, ↓reduceIte] using this
      exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
        (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
        rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
        (by simpa [cycShift_zero_eq] using hreal)
        (cap := 2) T hTok ctrl
        (fun k hk => by
          simp only [cycShift_zero_eq] at hk ⊢
          by_cases hk1 : k < Lm - 2
          · obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hpre_inv (by omega) k (by omega) (fun h => by omega)
            have ht0_k : (v10EffectiveState C r 2 k).total = 0 := by
              rw [v10_effective_state_total (htot_all k (by omega))]
              have h0 := hch2b.1 hLm2
              have hmon := v10RawState_total_mono hS (show k ≤ Lm - 2 by omega) (by omega); omega
            have ht1_k1 : (v10EffectiveState C r 2 (k + 1)).total ≤ 1 := by
              rw [v10_effective_state_total (htot_all (k + 1) (by omega))]
              have h0 := hch2b.1 hLm2
              have hmon := v10RawState_total_mono hS (show k + 1 ≤ Lm - 2 by omega) (by omega); omega
            have he := (ch2B_step_pre_cont hlt_k (by omega) (hfirst (k + 1) (by omega)) hcnt_k ht0_k hag_k
              (htr_all k (by omega)) ht1_k1).2.2
            have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
                (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
              frozenNormalize_params 2 _ _ _
            rw [hp_eq] at he
            have hc1 : ctrl k = ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k) := by
              simp only [ctrl, show k ≤ Lm - 2 by omega, ↓reduceIte]
            have hc2 : ctrl (k + 1) = ch2B_ctrlPre (k + 1 + 1) (v10EffectiveState C r 2 (k + 1)) := by
              simp only [ctrl, show k + 1 ≤ Lm - 2 by omega, ↓reduceIte]
            rw [hc1, hc2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
          · have hk2 : k = Lm - 2 := by omega
            subst hk2
            have hc1 : ctrl (Lm - 2) = cid := by
              simp only [ctrl, le_rfl, ↓reduceIte]; exact hcid_eq
            have hc2 : ctrl (Lm - 2 + 1) = ch2B_N := by
              rw [show Lm - 2 + 1 = Lm - 1 by omega]
              simp only [ctrl, show ¬ Lm - 1 ≤ Lm - 2 by omega, ↓reduceIte]
            have hp_eq : (v10RawBranch C r (Lm - 2)).params (v10EffectiveRawState C r (Lm - 2)) (v10ColState C r (Lm - 2 + 2)) = r1 := by
              rw [show Lm - 2 + 2 = Lm by omega]
              exact (frozenNormalize_params 2 _ _ _).symm
            rw [hc1, hc2, hp_eq]; exact List.mem_cons_self)
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          have hcn : ctrl n = ch2B_N := by
            simp only [ctrl, ← hn_m1, show ¬ Lm - 1 ≤ Lm - 2 by omega, ↓reduceIte]
          have hp_eq : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)).params
              (v10EffectiveState C r 2 n) (effectiveLast (v10ColState C r (n + 2))) = r2 := by
            rw [← hn_m1, show Lm - 1 + 2 = Lm + 1 by omega, hst3_Lm]; rfl
          rw [hcn, hctrl_end, hp_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        P_out hclose
        ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
         fun _ => by
          simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
            ctrl, Nat.zero_le, ↓reduceIte, v10_effective_init_eq (htot_all 0 (by omega))]
          rw [ch2B_twoBang_extTable_poolAt_lt hinit_lt]; exact hinit_pool⟩
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          rw [hctrl_end]; exact poolLeBool_dp13_refl_loc _)
    · -- `1 ≤ Rm`: `2!!` + `.st3` lands at `v10EffectiveState C r 2 Lm`, then `ch2B_post_exec_chain`
      have hRm1 : 1 ≤ Rm := by omega
      have htr2 : (v10RawBranch C r (Lm - 1), v10EffectiveState C r 2 Lm) ∈
          frozenTransitions 2 s_m1 (Lm - 1 + 2) .st3 := by
        have h := htr_all (Lm - 1) (by omega)
        simpa only [show Lm - 1 + 1 = Lm by omega, show Lm - 1 + 2 = Lm + 1 by omega, hst3_Lm] using h
      have hbr2 := ch2B_twoBang_step_bridge hcid_lt' (by omega) hs_m2_p3 hLm_ne3
        hcnt_m2 hs_m2_t0 hag_m2 htr1 hs_m1_gt1 htr2
      rw [hlf_eq, show Lm - 1 + 1 = Lm by omega] at hbr2
      set cid2 := ch2B_ctrlPost Lm 0 lf false (v10EffectiveState C r 2 Lm)
      set r1 := (v10RawBranch C r (Lm - 2)).params s_m2 (v10ColState C r Lm)
      set r2 := (v10RawBranch C r (Lm - 1)).params s_m1 .st3
      set T := ch2B_twoBang_extTable cid cid2 r1 r2
      have hTok : T.closedOK = true := ch2B_twoBang_extTable_closedOK hcid_lt hbr2.1 hbr2.2.2
      obtain ⟨p1xSeq, hp1x0, hpost_edges, hpost_fin⟩ :=
        ch2B_post_exec_chain hS hD hD4 hch2b hpost htr_all hRm1 hbr2.1 hbr2.2.1.1 hbr2.2.1.2
      let ctrl : ℕ → ℕ := fun k =>
        if k ≤ Lm - 2 then ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k)
        else if k = Lm - 1 then ch2B_N
        else if k ≤ n then ch2B_ctrlPost Lm (k - Lm) lf (p1xSeq (k - Lm)) (v10EffectiveState C r 2 k)
        else ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF
      let P_out := poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
        sF.prev.hasL sF.merged sF.prev.is3 false 0 (T.poolAt (ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF))
      have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true := by
        dsimp only [P_out]; rw [ch2B_twoBang_extTable_poolAt_lt hpost_fin.1]
        exact ch2B_close (lm := Lm) (rm := Rm) (lf := lf) (rf := rf) (p1x := p1xSeq Rm) (s := sF)
          hpost_fin.1 hne0 hpost_fin.2.1 hpost_fin.2.2 hrf_sF hmiss
      have hctrl_end : ctrl (n + 1) = ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF := by
        simp only [ctrl, show ¬ n + 1 ≤ Lm - 2 by omega, show ¬ n + 1 = Lm - 1 by omega,
          show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      have hinit_ne3 : effectiveFirst (v10ColState C r 1) ≠ .st3 := effectiveFirst_ne_st3 (hfirst 0 (by omega))
      have hinit_lt : ch2B_ctrlPre 1 (frozenInit (effectiveFirst (v10ColState C r 1))) < ch2B_N := by
        have := hinit_b.1; simpa only [hinit_ne3, ↓reduceIte] using this
      have hinit_pool : poolLeBool DP10.leBool
          (ch2B_table.poolAt (ch2B_ctrlPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
          (poolInitRunFromFrontier false false (effectiveFirst (v10ColState C r 1)).hasL
            (effectiveFirst (v10ColState C r 1)).qExt
            (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
        have := hinit_b.2; simpa only [hinit_ne3, ↓reduceIte] using this
      exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
        (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
        rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
        (by simpa [cycShift_zero_eq] using hreal)
        (cap := 2) T hTok ctrl
        (fun k hk => by
          simp only [cycShift_zero_eq] at hk ⊢
          by_cases hk1 : k < Lm - 2
          · obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hpre_inv (by omega) k (by omega) (fun h => by omega)
            have ht0_k : (v10EffectiveState C r 2 k).total = 0 := by
              rw [v10_effective_state_total (htot_all k (by omega))]
              have h0 := hch2b.1 hLm2
              have hmon := v10RawState_total_mono hS (show k ≤ Lm - 2 by omega) (by omega); omega
            have ht1_k1 : (v10EffectiveState C r 2 (k + 1)).total ≤ 1 := by
              rw [v10_effective_state_total (htot_all (k + 1) (by omega))]
              have h0 := hch2b.1 hLm2
              have hmon := v10RawState_total_mono hS (show k + 1 ≤ Lm - 2 by omega) (by omega); omega
            have he := (ch2B_step_pre_cont hlt_k (by omega) (hfirst (k + 1) (by omega)) hcnt_k ht0_k hag_k
              (htr_all k (by omega)) ht1_k1).2.2
            have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
                (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
              frozenNormalize_params 2 _ _ _
            rw [hp_eq] at he
            have hc1 : ctrl k = ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k) := by
              simp only [ctrl, show k ≤ Lm - 2 by omega, ↓reduceIte]
            have hc2 : ctrl (k + 1) = ch2B_ctrlPre (k + 1 + 1) (v10EffectiveState C r 2 (k + 1)) := by
              simp only [ctrl, show k + 1 ≤ Lm - 2 by omega, ↓reduceIte]
            rw [hc1, hc2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
          · by_cases hk2 : k = Lm - 2
            · subst hk2
              have hc1 : ctrl (Lm - 2) = cid := by simp only [ctrl, le_rfl, ↓reduceIte]; exact hcid_eq
              have hc2 : ctrl (Lm - 2 + 1) = ch2B_N := by
                rw [show Lm - 2 + 1 = Lm - 1 by omega]
                simp only [ctrl, show ¬ Lm - 1 ≤ Lm - 2 by omega, ↓reduceIte]
              have hp_eq : (v10RawBranch C r (Lm - 2)).params (v10EffectiveRawState C r (Lm - 2)) (v10ColState C r (Lm - 2 + 2)) = r1 := by
                rw [show Lm - 2 + 2 = Lm by omega]; exact (frozenNormalize_params 2 _ _ _).symm
              rw [hc1, hc2, hp_eq]; exact List.mem_cons_self
            · by_cases hk3 : k = Lm - 1
              · subst hk3
                have hc1 : ctrl (Lm - 1) = ch2B_N := by
                  simp only [ctrl, show ¬ Lm - 1 ≤ Lm - 2 by omega, ↓reduceIte]
                have hc2 : ctrl (Lm - 1 + 1) = cid2 := by
                  rw [show Lm - 1 + 1 = Lm by omega]
                  simp only [ctrl, show ¬ Lm ≤ Lm - 2 by omega, show ¬ Lm = Lm - 1 by omega,
                    show Lm ≤ n by omega, Nat.sub_self, hp1x0, ↓reduceIte]
                  rfl
                have hp_eq : (v10RawBranch C r (Lm - 1)).params (v10EffectiveRawState C r (Lm - 1)) (v10ColState C r (Lm - 1 + 2)) = r2 := by
                  rw [show Lm - 1 + 2 = Lm + 1 by omega, hst3_Lm]
                  exact (frozenNormalize_params 2 _ _ _).symm
                rw [hc1, hc2, hp_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · have he := (hpost_edges (k - Lm) (by omega)).2.2
                have hkl : Lm + (k - Lm) = k := by omega
                simp only [hkl, hn_def, show k < n by omega, ↓reduceIte] at he
                have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
                    (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
                  frozenNormalize_params 2 _ _ _
                rw [hp_eq] at he
                have hc1 : ctrl k = ch2B_ctrlPost Lm (k - Lm) lf (p1xSeq (k - Lm)) (v10EffectiveState C r 2 k) := by
                  simp only [ctrl, show ¬ k ≤ Lm - 2 by omega, show ¬ k = Lm - 1 by omega,
                    show k ≤ n by omega, ↓reduceIte]
                have hc2 : ctrl (k + 1) = ch2B_ctrlPost Lm (k - Lm + 1) lf (p1xSeq (k - Lm + 1)) (v10EffectiveState C r 2 (k + 1)) := by
                  simp only [ctrl, show ¬ k + 1 ≤ Lm - 2 by omega, show ¬ k + 1 = Lm - 1 by omega,
                    show k + 1 ≤ n by omega, show k + 1 - Lm = k - Lm + 1 by omega, ↓reduceIte]
                rw [hc1, hc2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          have he := (hpost_edges (Rm - 1) (by omega)).2.2
          have hkl : Lm + (Rm - 1) = n := by omega
          simp only [hkl, hn_def, lt_self_iff_false, show Rm - 1 + 1 = Rm by omega, ↓reduceIte] at he
          change (ch2B_ctrlPost Lm (Rm - 1) lf (p1xSeq (Rm - 1)) (v10EffectiveState C r 2 n),
            ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF,
            (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)).params
              (v10EffectiveState C r 2 n) (effectiveLast (v10ColState C r (n + 2)))) ∈ ch2B_table.edges at he
          have hcn : ctrl n = ch2B_ctrlPost Lm (Rm - 1) lf (p1xSeq (Rm - 1)) (v10EffectiveState C r 2 n) := by
            simp only [ctrl, show ¬ n ≤ Lm - 2 by omega, show ¬ n = Lm - 1 by omega,
              le_rfl, show n - Lm = Rm - 1 by omega, ↓reduceIte]
          rw [hcn, hctrl_end]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
        P_out hclose
        ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
         fun _ => by
          simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
            ctrl, Nat.zero_le, ↓reduceIte, v10_effective_init_eq (htot_all 0 (by omega))]
          rw [ch2B_twoBang_extTable_poolAt_lt hinit_lt]; exact hinit_pool⟩
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          rw [hctrl_end]; exact poolLeBool_dp13_refl_loc _)
  · -- **Normal `ch2B` branch (`ch2B_table`)**
    have hlast_le1 : 2 ≤ Lm → (v10RawState C r (Lm - 1)).total ≤ 1 := by
      intro hLm2; by_contra hgt; exact h2b_pre ⟨hLm2, by omega⟩
    by_cases hRm0 : Rm = 0
    · -- `Rm = 0`, so `1 ≤ Lm` and `Lm - 1 = n`
      have hLm1 : 1 ≤ Lm := by omega
      have hn_m1 : Lm - 1 = n := by omega
      obtain ⟨hlt_n, hcnt_n, hag_n⟩ := hpre_inv hLm1 n (by omega) (fun _ => hlast_le1)
      have htr_f : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n), sF) ∈
          frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 1 + 1) .st3 := by
        have h1 : (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n), sF) ∈
            frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2)
              (effectiveLast (v10ColState C r (n + 2))) := hfin_props.1
        have hst3' : effectiveLast (v10ColState C r (n + 2)) = .st3 := by
          rw [show n + 2 = Lm + 1 by omega, hst3_Lm]; rfl
        rw [hst3'] at h1; exact h1
      have hst_end := ch2B_step_pre_to_post hlt_n (by omega) hcnt_n hag_n htr_f
      have hlf_eq : (decide (2 ≤ n + 1) && !(v10EffectiveState C r 2 n).leftBusy &&
          decide ((v10EffectiveState C r 2 n).inOneX.val ≠ 1)) = lf := by
        rw [hch2b.2.2.2.1, show n + 1 = Lm by omega, hn_m1]
        have hf := v10_effective_state_fields (C := C) (r := r) 2 n
        rw [hf.1, hf.2.1]
      rw [hlf_eq, show n + 1 = Lm by omega] at hst_end
      let ctrl : ℕ → ℕ := fun k =>
        if k ≤ n then ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k)
        else ch2B_ctrlPost Lm 0 lf false sF
      let P_out := poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
        sF.prev.hasL sF.merged sF.prev.is3 false 0 (ch2B_table.poolAt (ch2B_ctrlPost Lm 0 lf false sF))
      have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true :=
        ch2B_close (lm := Lm) (rm := 0) (lf := lf) (rf := rf) (p1x := false) (s := sF)
          hst_end.1 (hRm0 ▸ hne0) hst_end.2.1.1 hst_end.2.1.2 (hRm0 ▸ hrf_sF) (hRm0 ▸ hmiss)
      have hctrl_end : ctrl (n + 1) = ch2B_ctrlPost Lm 0 lf false sF := by
        simp only [ctrl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      have hinit_ne3 : effectiveFirst (v10ColState C r 1) ≠ .st3 := effectiveFirst_ne_st3 (hfirst 0 (by omega))
      have hinit_pool : poolLeBool DP10.leBool
          (ch2B_table.poolAt (ch2B_ctrlPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
          (poolInitRunFromFrontier false false (effectiveFirst (v10ColState C r 1)).hasL
            (effectiveFirst (v10ColState C r 1)).qExt
            (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
        have := hinit_b.2; simpa only [hinit_ne3, ↓reduceIte] using this
      exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
        (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
        rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
        (by simpa [cycShift_zero_eq] using hreal)
        (cap := 2) ch2B_table ch2B_closedOK ctrl
        (fun k hk => by
          simp only [cycShift_zero_eq] at hk ⊢
          obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hpre_inv hLm1 k (by omega) (fun _ => hlast_le1)
          have ht0_k : (v10EffectiveState C r 2 k).total = 0 := by
            rw [v10_effective_state_total (htot_all k (by omega))]
            have h0 := hch2b.1 (by omega)
            have hmon := v10RawState_total_mono hS (show k ≤ Lm - 2 by omega) (by omega); omega
          have ht1_k1 : (v10EffectiveState C r 2 (k + 1)).total ≤ 1 := by
            rw [v10_effective_state_total (htot_all (k + 1) (by omega))]
            by_cases hlast : k + 1 = Lm - 1
            · rw [hlast]; exact hlast_le1 (by omega)
            · have h0 := hch2b.1 (by omega)
              have hmon := v10RawState_total_mono hS (show k + 1 ≤ Lm - 2 by omega) (by omega); omega
          have he := (ch2B_step_pre_cont hlt_k (by omega) (hfirst (k + 1) (by omega)) hcnt_k ht0_k hag_k
            (htr_all k (by omega)) ht1_k1).2.2
          have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
              (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
            frozenNormalize_params 2 _ _ _
          rw [hp_eq] at he
          have hc1 : ctrl k = ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k) := by
            simp only [ctrl, show k ≤ n by omega, ↓reduceIte]
          have hc2 : ctrl (k + 1) = ch2B_ctrlPre (k + 1 + 1) (v10EffectiveState C r 2 (k + 1)) := by
            simp only [ctrl, show k + 1 ≤ n by omega, ↓reduceIte]
          rw [hc1, hc2]; exact he)
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          have hcn : ctrl n = ch2B_ctrlPre (n + 1) (v10EffectiveState C r 2 n) := by
            simp only [ctrl, le_rfl, ↓reduceIte]
          have hc_st3 : effectiveLast (v10ColState C r (n + 2)) = .st3 := by
            rw [show n + 2 = Lm + 1 by omega, hst3_Lm]; rfl
          rw [hcn, hctrl_end, show n + 1 = Lm by omega, hc_st3]; exact hst_end.2.2)
        P_out hclose
        ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
         fun _ => by
          simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD,
            ctrl, Nat.zero_le, ↓reduceIte, v10_effective_init_eq (htot_all 0 (by omega))]
          exact hinit_pool⟩
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          rw [hctrl_end]; exact poolLeBool_dp13_refl_loc _)
    · -- `1 ≤ Rm`: reach `Lm` (either directly if `Lm = 0` or via `ch2B_step_pre_to_post`), then `ch2B_post_exec_chain`
      have hRm1 : 1 ≤ Rm := by omega
      have hLm_state : ch2B_ctrlPost Lm 0 lf false (v10EffectiveState C r 2 Lm) < ch2B_N ∧
          Cap2CntInv (v10EffectiveState C r 2 Lm) ∧ -1 ≤ (v10EffectiveState C r 2 Lm).age ∧
          (1 ≤ Lm →
            (ch2B_ctrlPre Lm (v10EffectiveState C r 2 (Lm - 1)),
             ch2B_ctrlPost Lm 0 lf false (v10EffectiveState C r 2 Lm),
             (v10RawBranch C r (Lm - 1)).params (v10EffectiveState C r 2 (Lm - 1)) .st3) ∈ ch2B_table.edges) := by
        by_cases hLm0 : Lm = 0
        · subst hLm0
          have hlf0 : lf = false := by simpa using hch2b.2.2.2.1
          have h1st3 : effectiveFirst (v10ColState C r 1) = .st3 := by rw [hst3_Lm]; rfl
          have h0 := hinit_b.1; simp only [h1st3, ↓reduceIte] at h0
          rw [v10_effective_init_eq (htot_all 0 (by omega)), hlf0, h1st3]
          exact ⟨h0, by rw [← h1st3]; exact hinit_cnt, by rw [← h1st3]; exact hinit_ag, fun h => by omega⟩
        · have hLm1 : 1 ≤ Lm := by omega
          obtain ⟨hlt_m1, hcnt_m1, hag_m1⟩ := hpre_inv hLm1 (Lm - 1) le_rfl (fun _ => hlast_le1)
          rw [show Lm - 1 + 1 = Lm by omega] at hlt_m1
          have htr_st3 : (v10RawBranch C r (Lm - 1), v10EffectiveState C r 2 Lm) ∈
              frozenTransitions 2 (v10EffectiveState C r 2 (Lm - 1)) (Lm + 1) .st3 := by
            have h := htr_all (Lm - 1) (by omega)
            simpa only [show Lm - 1 + 1 = Lm by omega, show Lm - 1 + 2 = Lm + 1 by omega, hst3_Lm] using h
          have hst := ch2B_step_pre_to_post hlt_m1 hLm1 hcnt_m1 hag_m1 htr_st3
          have hlf_eq : (decide (2 ≤ Lm) && !(v10EffectiveState C r 2 (Lm - 1)).leftBusy &&
              decide ((v10EffectiveState C r 2 (Lm - 1)).inOneX.val ≠ 1)) = lf := by
            rw [hch2b.2.2.2.1]
            have hf := v10_effective_state_fields (C := C) (r := r) 2 (Lm - 1)
            rw [hf.1, hf.2.1]
          rw [hlf_eq] at hst
          exact ⟨hst.1, hst.2.1.1, hst.2.1.2, fun _ => hst.2.2⟩
      obtain ⟨p1xSeq, hp1x0, hpost_edges, hpost_fin⟩ :=
        ch2B_post_exec_chain hS hD hD4 hch2b hpost htr_all hRm1 hLm_state.1 hLm_state.2.1 hLm_state.2.2.1
      let ctrl : ℕ → ℕ := fun k =>
        if k < Lm then ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k)
        else if k ≤ n then ch2B_ctrlPost Lm (k - Lm) lf (p1xSeq (k - Lm)) (v10EffectiveState C r 2 k)
        else ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF
      let P_out := poolExtractRunToFrontier true sF.prevPrev.hasR sF.prev.hasR
        sF.prev.hasL sF.merged sF.prev.is3 false 0 (ch2B_table.poolAt (ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF))
      have hclose : closeJuncPoolNonNeg (.std P_out) true 0 = true :=
        ch2B_close (lm := Lm) (rm := Rm) (lf := lf) (rf := rf) (p1x := p1xSeq Rm) (s := sF)
          hpost_fin.1 hne0 hpost_fin.2.1 hpost_fin.2.2 hrf_sF hmiss
      have hctrl_end : ctrl (n + 1) = ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF := by
        simp only [ctrl, show ¬ n + 1 < Lm by omega, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
      exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
        (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
        rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simpa [cycShift_zero_eq] using (show 3 ≤ intLen C r by omega))
        (by simpa [cycShift_zero_eq] using hreal)
        (cap := 2) ch2B_table ch2B_closedOK ctrl
        (fun k hk => by
          simp only [cycShift_zero_eq] at hk ⊢
          by_cases hk1 : k + 1 < Lm
          · obtain ⟨hlt_k, hcnt_k, hag_k⟩ := hpre_inv (by omega) k (by omega) (fun _ => hlast_le1)
            have ht0_k : (v10EffectiveState C r 2 k).total = 0 := by
              rw [v10_effective_state_total (htot_all k (by omega))]
              have h0 := hch2b.1 (by omega)
              have hmon := v10RawState_total_mono hS (show k ≤ Lm - 2 by omega) (by omega); omega
            have ht1_k1 : (v10EffectiveState C r 2 (k + 1)).total ≤ 1 := by
              rw [v10_effective_state_total (htot_all (k + 1) (by omega))]
              by_cases hlast : k + 1 = Lm - 1
              · rw [hlast]; exact hlast_le1 (by omega)
              · have h0 := hch2b.1 (by omega)
                have hmon := v10RawState_total_mono hS (show k + 1 ≤ Lm - 2 by omega) (by omega); omega
            have he := (ch2B_step_pre_cont hlt_k (by omega) (hfirst (k + 1) (by omega)) hcnt_k ht0_k hag_k
              (htr_all k (by omega)) ht1_k1).2.2
            have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
                (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
              frozenNormalize_params 2 _ _ _
            rw [hp_eq] at he
            have hc1 : ctrl k = ch2B_ctrlPre (k + 1) (v10EffectiveState C r 2 k) := by
              simp only [ctrl, show k < Lm by omega, ↓reduceIte]
            have hc2 : ctrl (k + 1) = ch2B_ctrlPre (k + 1 + 1) (v10EffectiveState C r 2 (k + 1)) := by
              simp only [ctrl, hk1, ↓reduceIte]
            rw [hc1, hc2]; exact he
          · by_cases hk2 : k + 1 = Lm
            · have hk_eq : k = Lm - 1 := by omega
              subst hk_eq
              have he := hLm_state.2.2.2 (by omega)
              have hp_eq : (v10RawBranch C r (Lm - 1)).params (v10EffectiveState C r 2 (Lm - 1)) .st3 =
                  (v10RawBranch C r (Lm - 1)).params (v10EffectiveRawState C r (Lm - 1)) .st3 :=
                frozenNormalize_params 2 _ _ _
              rw [hp_eq] at he
              have hc1 : ctrl (Lm - 1) = ch2B_ctrlPre Lm (v10EffectiveState C r 2 (Lm - 1)) := by
                simp only [ctrl, show Lm - 1 < Lm by omega, show Lm - 1 + 1 = Lm by omega, ↓reduceIte]
              have hc2 : ctrl (Lm - 1 + 1) = ch2B_ctrlPost Lm 0 lf false (v10EffectiveState C r 2 Lm) := by
                rw [show Lm - 1 + 1 = Lm by omega]
                simp only [ctrl, lt_self_iff_false, show Lm ≤ n by omega, Nat.sub_self, hp1x0, ↓reduceIte]
              have hc3 : v10ColState C r (Lm - 1 + 2) = .st3 := by
                rw [show Lm - 1 + 2 = Lm + 1 by omega]; exact hst3_Lm
              rw [hc1, hc2, hc3]; exact he
            · have he := (hpost_edges (k - Lm) (by omega)).2.2
              have hkl : Lm + (k - Lm) = k := by omega
              simp only [hkl, hn_def, show k < n by omega, ↓reduceIte] at he
              have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
                  (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
                frozenNormalize_params 2 _ _ _
              rw [hp_eq] at he
              have hc1 : ctrl k = ch2B_ctrlPost Lm (k - Lm) lf (p1xSeq (k - Lm)) (v10EffectiveState C r 2 k) := by
                simp only [ctrl, show ¬ k < Lm by omega, show k ≤ n by omega, ↓reduceIte]
              have hc2 : ctrl (k + 1) = ch2B_ctrlPost Lm (k - Lm + 1) lf (p1xSeq (k - Lm + 1)) (v10EffectiveState C r 2 (k + 1)) := by
                simp only [ctrl, show ¬ k + 1 < Lm by omega, show k + 1 ≤ n by omega,
                  show k + 1 - Lm = k - Lm + 1 by omega, ↓reduceIte]
              rw [hc1, hc2]; exact he)
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          have he := (hpost_edges (Rm - 1) (by omega)).2.2
          have hkl : Lm + (Rm - 1) = n := by omega
          simp only [hkl, hn_def, lt_self_iff_false, show Rm - 1 + 1 = Rm by omega, ↓reduceIte] at he
          change (ch2B_ctrlPost Lm (Rm - 1) lf (p1xSeq (Rm - 1)) (v10EffectiveState C r 2 n),
            ch2B_ctrlPost Lm Rm lf (p1xSeq Rm) sF,
            (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)).params
              (v10EffectiveState C r 2 n) (effectiveLast (v10ColState C r (n + 2)))) ∈ ch2B_table.edges at he
          have hcn : ctrl n = ch2B_ctrlPost Lm (Rm - 1) lf (p1xSeq (Rm - 1)) (v10EffectiveState C r 2 n) := by
            simp only [ctrl, show ¬ n < Lm by omega, le_rfl, show n - Lm = Rm - 1 by omega, ↓reduceIte]
          rw [hcn, hctrl_end]; exact he)
        P_out hclose
        ⟨fun h3 => by simp [cycShift_zero_eq] at h3; omega,
         fun _ => by
          simp only [cycShift_zero_eq, singleRule, singleGeom, show (initStartPool 0 true).2 = false from rfl]
          by_cases hLm0 : Lm = 0
          · subst hLm0
            have hlf0 : lf = false := by simpa using hch2b.2.2.2.1
            have h1st3 : effectiveFirst (v10ColState C r 1) = .st3 := by rw [hst3_Lm]; rfl
            have hc0 : ctrl 0 = ch2B_ctrlPost 0 0 false false (frozenInit .st3) := by
              simp only [ctrl, lt_self_iff_false, Nat.zero_le, Nat.sub_self, hp1x0, hlf0, ↓reduceIte,
                v10_effective_init_eq (htot_all 0 (by omega)), h1st3]
            have hp0 := hinit_b.2; simp only [h1st3, ↓reduceIte] at hp0
            rw [hc0]; simpa only [h1st3] using hp0
          · have h1ne3 : effectiveFirst (v10ColState C r 1) ≠ .st3 := effectiveFirst_ne_st3 (hfirst 0 (by omega))
            have hc0 : ctrl 0 = ch2B_ctrlPre 1 (frozenInit (effectiveFirst (v10ColState C r 1))) := by
              simp only [ctrl, show 0 < Lm by omega, ↓reduceIte, v10_effective_init_eq (htot_all 0 (by omega))]
            have hp0 := hinit_b.2; simp only [h1ne3, ↓reduceIte] at hp0
            rw [hc0]; exact hp0⟩
        (fun _ => by
          simp only [cycShift_zero_eq, hn_def]
          rw [hctrl_end]; exact poolLeBool_dp13_refl_loc _)

end CleanStripRefutations

/-! ## Section 4: Single-Defect & Double-Defect Endpoint Refutations (`endH2`, `endH3`, `doubleEnd`) -/

section EndpointRefutations

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

set_option maxRecDepth 20000 in
private lemma doubleEnd_D4_close (t0 tL : Bool) :
    let init := initStartPool 0 t0
    closeJuncPoolNonNeg (.std
      (poolStepPlain13 0 tL true false
        (poolStepPlain13 1 true true false
          (poolStepPlain13 0 true t0 false
            (poolStepPlain13 1 t0 init.2 (init.2 && t0)
              (poolPrepNonM1 init.2 t0 true 0 init.1)))))) tL 0 = true := by
  cases t0 <;> cases tL <;> exact Eq.refl true

private lemma subConc_le_cleanConc {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hend : off + sz + 1 ≤ intLen C r - 1)
    (hτ : ∀ j : Fin (sz + 1), ctx.τ j = intConc C r (off + j.val))
    (hcl : ∀ j : Fin (sz + 1), CleanAt C r (off + j.val)) :
    ctx.subConc 0 (sz + 1) ≤ cleanConc C r := by
  let f : Fin (sz + 1) ↪ Fin (intLen C r - 1) :=
    ⟨fun j => ⟨off + j.val, by omega⟩, fun a b h => Fin.ext (by simp at h; omega)⟩
  have hcred : ConcCredit C r (Finset.univ.map f) (ctx.subConc 0 (sz + 1)) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact (deg4TriTri_iff_cleanAt (f j)).mpr (hcl j)
    · rw [Finset.sum_map]
      unfold SubStripCtx.subConc
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.zero_add, Nat.zero_le, j.isLt, and_self, ↓reduceIte, hτ j]; rfl
  exact concCredit_le_cleanConc hcred

private lemma sub_inOneX_zero_of_st2 {off sz : ℕ} (ctx : SubStripCtx C r off sz) {n : ℕ}
    (h2 : ctx.subColState n = .st2) : (ctx.subRawState n).inOneX.val = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    change (frozenAdvance (ctx.subRawState m) (m + 2) (ctx.subColState (m + 1))
      (ctx.subRawBranch m)).inOneX.val = 0
    unfold frozenAdvance frozenNextOneX; simp [h2]

private lemma frozenBranches_init_busy {c0 c1 : V10ColState} {b : FrozenBranch}
    (hc0 : c0 ≠ .st3) (hc1 : c1 ≠ .st3)
    (hb : b ∈ frozenBranches (frozenInit c0) 2 c1)
    (h6 : b.set60 = false) (ha : c1 ≠ .st0 → b.addTele = 0) :
    b.busy = decide (c0 ≠ .st2) := by
  cases c0 <;> cases c1 <;>
    simp only [frozenBranches, frozenEntry, frozenInit, V10ColState.is3, frozenMulti,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte,
      Fin.val_zero, lt_self_iff_false, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hb hc0 hc1 ha ⊢
  all_goals first
    | exact absurd rfl hc0
    | exact absurd rfl hc1
    | (rcases hb with rfl | rfl | rfl <;> first
        | rfl
        | (exact absurd h6 (by decide))
        | (have := ha (by decide); dsimp only at this; omega))

private lemma sub_leftBusy_step1_of_total0 {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 2 ≤ sz)
    (ht1 : (ctx.subRawState 1).total = 0) :
    (ctx.subRawState 1).leftBusy = decide (ctx.subColState 0 ≠ .st2) := by
  have hbr := ctx.subRawBranch_spec hsmall (n := 0) (by omega)
  have ha0 : ctx.subColState 1 ≠ .st0 → (ctx.subRawBranch 0).addTele = 0 := by
    intro hc0
    change (frozenAdvance (ctx.subRawState 0) 2 (ctx.subColState 1) (ctx.subRawBranch 0)).total = 0 at ht1
    unfold frozenAdvance FrozenState.total runDefect at ht1
    simp only [hc0, ↓reduceIte] at ht1; omega
  change (frozenAdvance (ctx.subRawState 0) 2 (ctx.subColState 1) (ctx.subRawBranch 0)).leftBusy = _
  unfold frozenAdvance; dsimp only
  exact frozenBranches_init_busy (ctx.sub_colState_ne_st3 hsmall 0)
    (ctx.sub_colState_ne_st3 hsmall 1) hbr.1 hbr.2.2 ha0

private lemma sub_isPipe2Step_iff {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk : k + 1 < sz) :
    ctx.SubIsPipe2Step k ↔
      ((subNormState ctx 1 k).prev = .st2 ∧ ctx.subColState (k + 1) = .st2 ∧
       (ctx.subRawBranch k).budget = .absent ∧ (subNormState ctx 1 k).inOneX.val = 0) := by
  have hnf := frozenNormalize_fields 1 (ctx.subRawState k)
  have hp : (subNormState ctx 1 k).prev = ctx.subColState k := hnf.2.1.trans (ctx.subRawState_prev k)
  have hox : (subNormState ctx 1 k).inOneX = (ctx.subRawState k).inOneX := hnf.2.2.2.2.2.1
  have hbr := ctx.subRawBranch_spec hsmall hk
  have habs : (ctx.subRawBranch k).budget = .absent ↔ ¬ MergedAt C r (off + k + 1) := by
    have he := congrArg (fun r => r.budget.exists) hbr.2.1
    change (ctx.subRawBranch k).budget.exists = (ctx.subRouteAt k).budget.exists at he
    have hex := ctx.subRouteAt_exists_iff hk
    cases hb : (ctx.subRawBranch k).budget <;> simp_all [FrozenBudget.exists]
  unfold SubStripCtx.SubIsPipe2Step
  rw [hp, hox, habs]
  constructor
  · rintro ⟨_, h1, h2, hnm⟩
    exact ⟨h1, h2, hnm, sub_inOneX_zero_of_st2 ctx h1⟩
  · rintro ⟨h1, h2, hnm, _⟩
    exact ⟨hk, h1, h2, hnm⟩

private lemma sub_end_p2_unique {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k₁ k₂ : ℕ}
    (hk1 : k₁ + 1 < sz) (hk2 : k₂ + 1 < sz)
    (h10 : (ctx.subRawState k₁).total = 0) (h11 : (ctx.subRawState (k₁ + 1)).total = 1)
    (h20 : (ctx.subRawState k₂).total = 0) (h21 : (ctx.subRawState (k₂ + 1)).total = 1) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := ctx.subRawState_total_mono hsmall (show k₁ + 1 ≤ k₂ by omega) (by omega); omega
  · have := ctx.subRawState_total_mono hsmall (show k₂ + 1 ≤ k₁ by omega) (by omega); omega

private lemma sub_norm1_total {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {n : ℕ} (hn : n < sz) :
    (subNormState ctx 1 n).total = (ctx.subRawState n).total :=
  frozenNormalize_total 1 _ (ctx.sub_raw_total_le_one hsmall hn)

private lemma subNormState_fields {off sz : ℕ} (ctx : SubStripCtx C r off sz) (cap n : ℕ) :
    (subNormState ctx cap n).prevPrev = (ctx.subRawState n).prevPrev ∧
    (subNormState ctx cap n).prev = (ctx.subRawState n).prev ∧
    (subNormState ctx cap n).merged = (ctx.subRawState n).merged ∧
    (subNormState ctx cap n).reqNext = (ctx.subRawState n).reqNext ∧
    (subNormState ctx cap n).leftBusy = (ctx.subRawState n).leftBusy ∧
    (subNormState ctx cap n).inOneX = (ctx.subRawState n).inOneX ∧
    (subNormState ctx cap n).age = (ctx.subRawState n).age ∧
    (subNormState ctx cap n).atR = (ctx.subRawState n).atR :=
  frozenNormalize_fields cap (ctx.subRawState n)

private lemma sub_norm1_of_total0 {off sz : ℕ} (ctx : SubStripCtx C r off sz) {n : ℕ}
    (ht0 : (ctx.subRawState n).total = 0) :
    subNormState ctx 1 n = ctx.subRawState n := by
  unfold subNormState frozenNormalize
  have hrc : (ctx.subRawState n).rClosed = 0 := by unfold FrozenState.total at ht0; omega
  have hrt : (ctx.subRawState n).rTele = 0 := by unfold FrozenState.total runDefect at ht0; omega
  simp [hrc, hrt]

private lemma endKind_a5_ant_geom {k : EndKind} (hk : k = .a5 ∨ k = .ant)
    (hfam : IntervalNodeFamily C r k.familyTag) :
    3 ≤ intLen C r ∧
    (unitNbs M.X (ivP C r 1)).card ≤ 4 + (if k.t0 then 1 else 0) ∧
    (∀ j, 2 ≤ j → j < intLen C r → (unitNbs M.X (ivP C r j)).card = 4) ∧
    (∀ j, 1 ≤ j → j < intLen C r → isTriEdge M.X C (intVert C r j)) ∧
    ((600 : ℝ) * ddeg + cleanConc C r ≤ intTEff C r) := by
  have hge := family_intTEff_ge_cleanConc hfam
  rcases hk with rfl | rfl
  · cases hfam with
    | A5 hlen c hc h5 htri =>
      refine ⟨hlen, ?_, ?_, ?_, ?_⟩
      · have h1 := h5.1; rw [hc] at h1; exact Nat.le_of_eq h1
      · intro j hj1 hj2
        have hne : (⟨j - 1, by omega⟩ : Fin (intLen C r - 1)) ≠ c := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h4 := h5.2 ⟨j - 1, by omega⟩ hne
        simpa only [show j - 1 + 1 = j by omega] using h4
      · intro j _ hj2; exact htri ⟨j, hj2⟩
      · simp only [EndKind.familyTag, FamilyTag.baseW] at hge; push_cast at hge; linarith
  · cases hfam with
    | Ant hlen e he hdeg4 hnt =>
      refine ⟨hlen, ?_, ?_, ?_, ?_⟩
      · have h4 := hdeg4 ⟨0, by omega⟩; exact Nat.le_of_eq h4
      · intro j hj1 hj2
        have h4 := hdeg4 ⟨j - 1, by omega⟩
        simpa only [show j - 1 + 1 = j by omega] using h4
      · intro j hj1 hj2
        have hne : (⟨j, hj2⟩ : Fin (intLen C r)) ≠ e := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        exact hnt.2 ⟨j, hj2⟩ hne
      · simp only [EndKind.familyTag, FamilyTag.baseW] at hge; push_cast at hge; linarith

private lemma endKind_m5e_mnte_geom {k : EndKind} (hk : k = .m5e ∨ k = .mnte)
    (hfam : IntervalNodeFamily C r k.familyTag) :
    3 ≤ intLen C r ∧
    (∀ j, 1 ≤ j → j + 1 < intLen C r → (unitNbs M.X (ivP C r j)).card = 4) ∧
    (∀ j, j + 1 < intLen C r → isTriEdge M.X C (intVert C r j)) ∧
    EndDefectAt C r (intLen C r - 1) ∧
    (k.tL = true ↔ isTriEdge M.X C (intVert C r (intLen C r - 1))) ∧
    ((600 : ℝ) * ddeg + cleanConc C r ≤ intTEff C r) := by
  have hge := family_intTEff_ge_cleanConc hfam
  rcases hk with rfl | rfl
  · cases hfam with
    | m5e hlen c hc h5 htri =>
      refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        have hne : (⟨j - 1, by omega⟩ : Fin (intLen C r - 1)) ≠ c := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h4 := h5.2 ⟨j - 1, by omega⟩ hne
        simpa only [show j - 1 + 1 = j by omega] using h4
      · intro j hj; exact htri ⟨j, by omega⟩
      · right
        refine ⟨htri ⟨intLen C r - 1, by omega⟩, ?_⟩
        have h1 := h5.1
        rw [show c.val + 1 = intLen C r - 1 by omega] at h1
        exact Nat.le_of_eq h1
      · simp only [EndKind.tL, true_iff]; exact htri ⟨intLen C r - 1, by omega⟩
      · simp only [EndKind.familyTag, FamilyTag.baseW] at hge; push_cast at hge; linarith
  · cases hfam with
    | mnte hlen e he hdeg4 hnt =>
      refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        have h4 := hdeg4 ⟨j - 1, by omega⟩
        simpa only [show j - 1 + 1 = j by omega] using h4
      · intro j hj
        have hne : (⟨j, by omega⟩ : Fin (intLen C r)) ≠ e := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        exact hnt.2 ⟨j, by omega⟩ hne
      · left
        have h4 := hdeg4 ⟨intLen C r - 2, by omega⟩
        rw [show intLen C r - 2 + 1 = intLen C r - 1 by omega] at h4
        exact Nat.le_of_eq h4
      · simp only [EndKind.tL, Bool.false_eq_true, false_iff]
        have h1 := hnt.1; rw [he] at h1; exact h1
      · simp only [EndKind.familyTag, FamilyTag.baseW] at hge; push_cast at hge; linarith

/-- Shared execution of `endA5_table` / `endAnt_table` for `A5`/`Ant` (`sz ≥ 2`) and `doubleEnd` (`sz ≥ 2`). -/
private lemma endA_table_run {et0 : Bool} {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 2 ≤ sz) :
    let T := if et0 then endA5_table else endAnt_table
    let N := if et0 then endA5_N else endAnt_N
    let ctrlOf := if et0 then endA5_ctrl else endAnt_ctrl
    ∃ (p2Seq : ℕ → Bool),
      p2Seq 0 = false ∧
      (∀ k < sz,
        (p2Seq k = true ↔
          ∃ k₀, k₀ < k ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
            ctx.SubIsPipe2Step k₀)) ∧
      T.closedOK = true ∧
      poolLeBool DP10.leBool (T.poolAt (ctrlOf 0 (stripLB (subNormState ctx 1 0)) (p2Seq 0)))
        (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
          (poolStepPlain13 1 et0 false false (initStartPool 0 et0).1)) = true ∧
      (∀ k < sz - 1,
        ctrlOf k (stripLB (subNormState ctx 1 k)) (p2Seq k) < N ∧
        (ctrlOf k (stripLB (subNormState ctx 1 k)) (p2Seq k),
         ctrlOf (k + 1) (stripLB (subNormState ctx 1 (k + 1))) (p2Seq (k + 1)),
         (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
      ctrlOf (sz - 1) (stripLB (subNormState ctx 1 (sz - 1))) (p2Seq (sz - 1)) < N := by
  let nextP2 : FrozenState → FrozenState → V10ColState → FrozenBranch → Bool → Bool :=
    if et0 then endA5_nextP2 else endAnt_nextP2
  obtain ⟨p2Seq, hp2_0, hp2_S⟩ : ∃ p2Seq : ℕ → Bool, p2Seq 0 = false ∧
      ∀ k, p2Seq (k + 1) =
        nextP2 (subNormState ctx 1 k) (subNormState ctx 1 (k + 1)) (ctx.subColState (k + 1))
          (ctx.subRawBranch k) (p2Seq k) :=
    ⟨Nat.rec false fun k acc =>
      nextP2 (subNormState ctx 1 k) (subNormState ctx 1 (k + 1)) (ctx.subColState (k + 1))
        (ctx.subRawBranch k) acc, rfl, fun _ => rfl⟩
  have hp2_spec : ∀ k < sz,
      (p2Seq k = true ↔
        ∃ k₀, k₀ < k ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀) := by
    intro k hk; induction k with
    | zero => simp [hp2_0]
    | succ m ih =>
      have hih := ih (by omega)
      have htot_m := sub_norm1_total ctx hsmall (by omega : m < sz)
      have htot_m1 := sub_norm1_total ctx hsmall hk
      have hle_m := ctx.sub_raw_total_le_one hsmall (by omega : m < sz)
      have hle_m1 := ctx.sub_raw_total_le_one hsmall hk
      have hmono := ctx.subRawState_total_mono hsmall (Nat.le_succ m) hk
      rw [hp2_S m]
      have hnext_eq : nextP2 (subNormState ctx 1 m) (subNormState ctx 1 (m + 1)) (ctx.subColState (m + 1))
          (ctx.subRawBranch m) (p2Seq m) =
          if (ctx.subRawState (m + 1)).total = 0 then false
          else if (ctx.subRawState m).total = 0 ∧ (ctx.subRawState (m + 1)).total = 1 then
            decide ((subNormState ctx 1 m).prev = .st2) && decide (ctx.subColState (m + 1) = .st2) &&
            decide ((ctx.subRawBranch m).budget = .absent) && decide ((subNormState ctx 1 m).inOneX.val = 0)
          else p2Seq m := by
        dsimp only [nextP2]; cases et0 <;> simp [endA5_nextP2, endAnt_nextP2, htot_m, htot_m1]
      rw [hnext_eq]
      by_cases ht1 : (ctx.subRawState (m + 1)).total = 0
      · simp only [ht1, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
        intro k₀ ⟨hk0, _, h1, _⟩
        have := ctx.subRawState_total_mono hsmall (show k₀ + 1 ≤ m + 1 by omega) hk; omega
      · have h1 : (ctx.subRawState (m + 1)).total = 1 := by omega
        by_cases ht0 : (ctx.subRawState m).total = 0
        · simp only [ht1, ↓reduceIte]
          simp only [ht0, h1, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          rw [and_assoc, and_assoc, ← sub_isPipe2Step_iff ctx hsmall hk]
          constructor
          · intro hp; exact ⟨m, Nat.lt_succ_self m, ht0, h1, hp⟩
          · rintro ⟨k₀, hk0, h0', h1', hp⟩
            have heq := sub_end_p2_unique ctx hsmall (by omega) hk h0' h1' ht0 h1
            rwa [← heq]
        · simp only [ht1, ht0, false_and, ↓reduceIte, hih]
          have hm1 : (ctx.subRawState m).total = 1 := by omega
          constructor
          · rintro ⟨k₀, hk0, h0', h1', hp⟩; exact ⟨k₀, by omega, h0', h1', hp⟩
          · rintro ⟨k₀, hk0, h0', h1', hp⟩
            have hne : k₀ ≠ m := fun heq => by rw [heq] at h0'; omega
            exact ⟨k₀, by omega, h0', h1', hp⟩
  have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
  have hne3_0 := ctx.sub_colState_ne_st3 hsmall 0
  have hinit0 := subNormState_init ctx hsmall 1
  cases et0
  · dsimp only
    have hinit := endAnt_init_dom (ctx.subColState 0) hne1L hne3_0
    have hlt_all : ∀ k < sz, endAnt_ctrl k (stripLB (subNormState ctx 1 k)) (p2Seq k) < endAnt_N := by
      intro k hk; induction k with
      | zero => rw [hinit0, hp2_0]; exact hinit.1
      | succ m ih =>
        have hlt_m := ih (by omega)
        have hinv := subNormState_cap1_inv ctx hsmall (by omega : m < sz)
        have htr := subNormState_transition ctx hsmall hk (ctx.sub_raw_total_le_one hsmall hk)
        have hst := endAnt_step_mem hlt_m (ctx.sub_colState_ne_st3 hsmall (m + 1))
          hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
        have hp_eq : endAnt_nextP2 (subNormState ctx 1 m) (subNormState ctx 1 (m + 1))
            (ctx.subColState (m + 1)) (ctx.subRawBranch m) (p2Seq m) = p2Seq (m + 1) := (hp2_S m).symm
        rw [hp_eq] at hst; exact hst.1
    refine ⟨p2Seq, hp2_0, hp2_spec, endAnt_closedOK, by rw [hinit0, hp2_0]; exact hinit.2, ?_, hlt_all (sz - 1) (by omega)⟩
    intro k hk
    have hlt_k := hlt_all k (by omega)
    have hinv := subNormState_cap1_inv ctx hsmall (by omega : k < sz)
    have htr := subNormState_transition ctx hsmall (cap := 1) (n := k) (by omega)
      (ctx.sub_raw_total_le_one hsmall (by omega))
    have hst := endAnt_step_mem hlt_k (ctx.sub_colState_ne_st3 hsmall (k + 1))
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
    have hp_eq : endAnt_nextP2 (subNormState ctx 1 k) (subNormState ctx 1 (k + 1))
        (ctx.subColState (k + 1)) (ctx.subRawBranch k) (p2Seq k) = p2Seq (k + 1) := (hp2_S k).symm
    have hp_params : (ctx.subRawBranch k).params (subNormState ctx 1 k) (ctx.subColState (k + 1)) =
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1)) :=
      frozenNormalize_params 1 _ _ _
    rw [hp_eq, hp_params] at hst
    exact ⟨hlt_k, hst.2.2⟩
  · dsimp only
    have hinit := endA5_init_dom (ctx.subColState 0) hne1L hne3_0
    have hlt_all : ∀ k < sz, endA5_ctrl k (stripLB (subNormState ctx 1 k)) (p2Seq k) < endA5_N := by
      intro k hk; induction k with
      | zero => rw [hinit0, hp2_0]; exact hinit.1
      | succ m ih =>
        have hlt_m := ih (by omega)
        have hinv := subNormState_cap1_inv ctx hsmall (by omega : m < sz)
        have htr := subNormState_transition ctx hsmall hk (ctx.sub_raw_total_le_one hsmall hk)
        have hst := endA5_step_mem hlt_m (ctx.sub_colState_ne_st3 hsmall (m + 1))
          hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
        have hp_eq : endA5_nextP2 (subNormState ctx 1 m) (subNormState ctx 1 (m + 1))
            (ctx.subColState (m + 1)) (ctx.subRawBranch m) (p2Seq m) = p2Seq (m + 1) := (hp2_S m).symm
        rw [hp_eq] at hst; exact hst.1
    refine ⟨p2Seq, hp2_0, hp2_spec, endA5_closedOK, by rw [hinit0, hp2_0]; exact hinit.2, ?_, hlt_all (sz - 1) (by omega)⟩
    intro k hk
    have hlt_k := hlt_all k (by omega)
    have hinv := subNormState_cap1_inv ctx hsmall (by omega : k < sz)
    have htr := subNormState_transition ctx hsmall (cap := 1) (n := k) (by omega)
      (ctx.sub_raw_total_le_one hsmall (by omega))
    have hst := endA5_step_mem hlt_k (ctx.sub_colState_ne_st3 hsmall (k + 1))
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
    have hp_eq : endA5_nextP2 (subNormState ctx 1 k) (subNormState ctx 1 (k + 1))
        (ctx.subColState (k + 1)) (ctx.subRawBranch k) (p2Seq k) = p2Seq (k + 1) := (hp2_S k).symm
    have hp_params : (ctx.subRawBranch k).params (subNormState ctx 1 k) (ctx.subColState (k + 1)) =
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1)) :=
      frozenNormalize_params 1 _ _ _
    rw [hp_eq, hp_params] at hst
    exact ⟨hlt_k, hst.2.2⟩

/-- Refutation of `SingleIntervalRefuted.endH2` for `.a5` (`et0 = true`) and `.ant` (`et0 = false`). -/
private lemma refute_endH2_a5_ant {et0 fl : Bool} {n : ℕ}
    (hfam : IntervalNodeFamily C r (if et0 then EndKind.a5 else EndKind.ant).familyTag)
    (hD : intLen C r = (if et0 then EndKind.a5 else EndKind.ant).lenOf n)
    (hT : intTEff C r < ((900 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false (if et0 then EndKind.a5 else EndKind.ant).t0
      (if et0 then EndKind.a5 else EndKind.ant).tL)
    (hsub : EndH2Matches C r (if et0 then EndKind.a5 else EndKind.ant) fl n)
    (hmiss : endH2Canon (if et0 then EndKind.a5 else EndKind.ant) fl n = none) : False := by
  have hd := ddeg_pos
  have hT_hi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by push_cast at hT ⊢; linarith
  set ek : EndKind := if et0 then .a5 else .ant
  have hek_or : ek = .a5 ∨ ek = .ant := by dsimp [ek]; cases et0 <;> simp
  have ht0_eq : ek.t0 = et0 := by dsimp [ek]; cases et0 <;> rfl
  have htL_eq : ek.tL = true := by dsimp [ek]; cases et0 <;> rfl
  have hlen_eq : ek.lenOf n = n := by dsimp [ek]; cases et0 <;> rfl
  have hoff_eq : ek.subOff = 1 := by dsimp [ek]; cases et0 <;> rfl
  have hsz_def : ek.subSz n = n - 3 := by dsimp [ek]; cases et0 <;> rfl
  obtain ⟨hD3, hdeg1, hdeg_clean, htri, hge⟩ := endKind_a5_ant_geom hek_or hfam
  rw [ht0_eq] at hdeg1
  have hD_n : intLen C r = n := hD.trans hlen_eq
  have hD4 : 4 ≤ intLen C r := by
    by_contra hlt
    have h3 : intLen C r = 3 := by omega
    have hfl0 := hsub.1 h3
    have hn3 : n = 3 := by omega
    rw [hfl0, hn3] at hmiss
    dsimp [ek] at hmiss; cases et0 <;> simp [endH2Canon, endH2Table, v10Lookup] at hmiss
  obtain ⟨ctx0, hEctx0, htot0', hfl0'⟩ := hsub.2 hD4
  have hsz_eq : n - 3 = intLen C r - 3 := by omega
  have hTlo : 0 ≤ intTEff C r := by have := cleanConc_nonneg C r; linarith
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hT_hi
    (by rwa [ht0_eq, htL_eq] at hflags)
  -- Cast `ctx0 : SubStripCtx C r ek.subOff (ek.subSz n)` to `off = 1, sz = n - 3`.
  have hcast_ctx : ∃ ctx : SubStripCtx C r 1 (n - 3),
      (∀ j : Fin (n - 3 + 1), ctx.τ j = intConc C r (1 + j.val)) ∧
      (∀ i : Fin (n - 3), ctx.U i = v10Upper C r (1 + i.val + 1)) ∧
      (ctx.subRawState (n - 3 - 1)).total = 0 ∧
      fl = (ctx.subRawState (n - 3 - 1)).rightFree (n - 3) := by
    dsimp only [ek] at ctx0 hEctx0 htot0' hfl0'
    cases et0 <;> exact ⟨ctx0, hEctx0.1, hEctx0.2, htot0', hfl0'⟩
  obtain ⟨ctx, hτ, hU, htot0, hfl_eq⟩ := hcast_ctx
  have hsmall : ctx.subConc 0 (n - 3 + 1) < 600 * ddeg := by
    have hcc := subConc_le_cleanConc ctx (by omega) hτ
      (fun j => ⟨hdeg_clean (1 + j.val + 1) (by omega) (by omega),
        htri (1 + j.val + 1) (by omega) (by omega), htri (1 + j.val) (by omega) (by omega)⟩)
    push_cast at hT; linarith
  by_cases hD4eq : intLen C r = 4
  · have hsz1 : n - 3 = 1 := by omega
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
    have hne1R := sub_colState_last_ne_st1R ctx (by omega)
    rw [show n - 3 - 1 = 0 by omega] at hne1R
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have heffL : OuterClassifyGeom.effectiveLast (ctx.subColState 0) = ctx.subColState 0 := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne1R
    have his3 : (ctx.subColState 0).is3 = false := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne3
    let P0 := poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
      (poolStepPlain13 1 et0 false false (initStartPool 0 et0).1)
    let P_out := poolExtractRunToFrontier false false (ctx.subColState 0).hasR (ctx.subColState 0).hasL false false false 0 P0
    have hgo := a5_ant_v10_refute_single hg (single_windowChordFree et0 true) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl et0 rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg1 hdeg_clean htri P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, { pools := [P0], edges := [] }, fun _ => 0, hsmall, hU, rfl,
          poolLeBool_dp10_refl _, fun j hj => by omega, ?_⟩
        simp only [show ¬ 2 ≤ n - 3 by omega, decide_false, show n - 3 - 1 = 0 by omega,
          SubStripCtx.subRawState, frozenInit, V10ColState.hasR]
        exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out, P0]
        cases et0
        · have hcl := ant_D4_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl
        · have hcl := a5_D4_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl)
  · have hsz2 : 2 ≤ n - 3 := by omega
    obtain ⟨p2Seq, _, _, hTok, hinit, hedges, hlt_end⟩ := endA_table_run (et0 := et0) ctx hsmall hsz2
    have hinv_end := subRawState_cap0_inv ctx hsmall (by omega : n - 3 - 1 < n - 3) htot0
    have hnorm_end := sub_norm1_of_total0 ctx htot0
    have his3 : (ctx.subRawState (n - 3 - 1)).prev.is3 = false := by
      have hne3 := ctx.sub_colState_ne_st3 hsmall (n - 3 - 1)
      rw [ctx.subRawState_prev]; cases hc : ctx.subColState (n - 3 - 1) <;> first | rfl | exact absurd hc hne3
    have hmiss' : endH2Canon ek fl ((n - 3 - 1) + 4) = none := by
      rw [show n - 3 - 1 + 4 = n by omega]; exact hmiss
    have hfl' : fl = (subNormState ctx 1 (n - 3 - 1)).rightFree ((n - 3 - 1) + 1) := by
      rw [hnorm_end, show n - 3 - 1 + 1 = n - 3 by omega]; exact hfl_eq
    have hrc0 : (subNormState ctx 1 (n - 3 - 1)).rClosed = 0 := by rw [hnorm_end]; exact hinv_end.1
    have hrt0 : (subNormState ctx 1 (n - 3 - 1)).rTele = 0 := by rw [hnorm_end]; exact hinv_end.2.1
    have hh60 : (subNormState ctx 1 (n - 3 - 1)).has60 = false := by rw [hnorm_end]; exact hinv_end.2.2.1
    have hag0 : -1 ≤ (subNormState ctx 1 (n - 3 - 1)).age := by rw [hnorm_end, hinv_end.2.2.2.1]; omega
    let T := if et0 then endA5_table else endAnt_table
    let ctrl : ℕ → ℕ := fun j => (if et0 then endA5_ctrl else endAnt_ctrl) j (stripLB (subNormState ctx 1 j)) (p2Seq j)
    let P_out := poolExtractRunToFrontier true (ctx.subRawState (n - 3 - 1)).prevPrev.hasR
      (ctx.subRawState (n - 3 - 1)).prev.hasR (ctx.subRawState (n - 3 - 1)).prev.hasL
      (ctx.subRawState (n - 3 - 1)).merged false false 0 (T.poolAt (ctrl (n - 3 - 1)))
    have hgo := a5_ant_v10_refute_single hg (single_windowChordFree et0 true) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl et0 rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg1 hdeg_clean htri P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, T, ctrl, hsmall, hU, hTok, hinit, fun j hj => (hedges j hj).2, ?_⟩
        simp only [decide_eq_true hsz2]; exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out, T, ctrl]
        cases et0
        · simp only [Bool.false_eq_true, ↓reduceIte] at hlt_end ⊢
          dsimp only [ek] at hmiss'
          have hcl := endAnt_close_h2 hlt_end (by omega) hrc0 hrt0 hh60 hag0 hfl' hmiss'
          rw [hnorm_end]; rw [hnorm_end, his3] at hcl; exact hcl
        · simp only [↓reduceIte] at hlt_end ⊢
          dsimp only [ek] at hmiss'
          have hcl := endA5_close_h2 hlt_end (by omega) hrc0 hrt0 hh60 hag0 hfl' hmiss'
          rw [hnorm_end]; rw [hnorm_end, his3] at hcl; exact hcl)

/-- Refutation of `SingleIntervalRefuted.endH2` for `.m5e` (`etL = true`) and `.mnte` (`etL = false`). -/
private lemma refute_endH2_m5e_mnte {etL fl : Bool} {n : ℕ}
    (hfam : IntervalNodeFamily C r (if etL then EndKind.m5e else EndKind.mnte).familyTag)
    (hD : intLen C r = (if etL then EndKind.m5e else EndKind.mnte).lenOf n)
    (hT : intTEff C r < ((900 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false (if etL then EndKind.m5e else EndKind.mnte).t0
      (if etL then EndKind.m5e else EndKind.mnte).tL)
    (hsub : EndH2Matches C r (if etL then EndKind.m5e else EndKind.mnte) fl n)
    (hmiss : endH2Canon (if etL then EndKind.m5e else EndKind.mnte) fl n = none) : False := by
  have hd := ddeg_pos
  have hT_hi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by push_cast at hT ⊢; linarith
  set ek : EndKind := if etL then .m5e else .mnte
  have hek_or : ek = .m5e ∨ ek = .mnte := by dsimp [ek]; cases etL <;> simp
  have ht0_eq : ek.t0 = true := by dsimp [ek]; cases etL <;> rfl
  have htL_eq : ek.tL = etL := by dsimp [ek]; cases etL <;> rfl
  have hlen_eq : ek.lenOf n = n + 2 := by dsimp [ek]; cases etL <;> rfl
  obtain ⟨hD3, hdeg_clean, htri, hdefect, hetL, hge⟩ := endKind_m5e_mnte_geom hek_or hfam
  rw [htL_eq] at hetL
  have hD_n : intLen C r = n + 2 := hD.trans hlen_eq
  have hD4 : 4 ≤ intLen C r := by
    by_contra hlt
    have h3 : intLen C r = 3 := by omega
    have hfl0 := hsub.1 h3
    have hn1 : n = 1 := by omega
    rw [hfl0, hn1] at hmiss
    dsimp [ek] at hmiss; cases etL <;> simp [endH2Canon, endH2Table, v10Lookup] at hmiss
  obtain ⟨ctx0, hEctx0, htot0', hfl0'⟩ := hsub.2 hD4
  have hsz_eq : n - 1 = intLen C r - 3 := by omega
  have hTlo : 0 ≤ intTEff C r := by have := cleanConc_nonneg C r; linarith
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hT_hi
    (by rwa [ht0_eq, htL_eq] at hflags)
  have hcast_ctx : ∃ ctx : SubStripCtx C r 0 (n - 1),
      (∀ j : Fin (n - 1 + 1), ctx.τ j = intConc C r j.val) ∧
      (∀ i : Fin (n - 1), ctx.U i = v10Upper C r (i.val + 1)) ∧
      (ctx.subRawState (n - 1 - 1)).total = 0 ∧
      fl = (ctx.subRawState (n - 1 - 1)).leftFree (n - 1) := by
    dsimp only [ek] at ctx0 hEctx0 htot0' hfl0'
    cases etL <;> exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
      fun i => by simpa [EndKind.subOff] using hEctx0.2 i, htot0', hfl0'⟩
  obtain ⟨ctx, hτ, hU, htot0, hfl_eq⟩ := hcast_ctx
  have hsmall : ctx.subConc 0 (n - 1 + 1) < 600 * ddeg := by
    have hcc := subConc_le_cleanConc ctx (by omega)
      (fun j => by rw [Nat.zero_add]; exact hτ j)
      (fun j => by
        rw [Nat.zero_add]
        exact ⟨hdeg_clean (j.val + 1) (by omega) (by omega),
          htri (j.val + 1) (by omega), htri j.val (by omega)⟩)
    push_cast at hT; linarith
  by_cases hD4eq : intLen C r = 4
  · have hsz1 : n - 1 = 1 := by omega
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
    have hne1R := sub_colState_last_ne_st1R ctx (by omega)
    rw [show n - 1 - 1 = 0 by omega] at hne1R
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have heffL : OuterClassifyGeom.effectiveLast (ctx.subColState 0) = ctx.subColState 0 := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne1R
    have his3 : (ctx.subColState 0).is3 = false := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne3
    let P0 := poolInitRunFromFrontier false false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
      (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)
    let P_out := poolStepPlain13 0 etL true false
      (poolExtractRunToFrontier false false (ctx.subColState 0).hasR (ctx.subColState 0).hasL false false false 1 P0)
    have hgo := end_defect_v10_refute_single hg (single_windowChordFree true etL) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg_clean htri hdefect etL hetL P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, { pools := [P0], edges := [] }, fun _ => 0, hsmall, hU, rfl,
          poolLeBool_dp10_refl _, fun j hj => by omega, ?_⟩
        simp only [show ¬ 2 ≤ n - 1 by omega, decide_false, show n - 1 - 1 = 0 by omega,
          SubStripCtx.subRawState, frozenInit, V10ColState.hasR]
        exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out, P0]
        cases etL
        · have hcl := mnte_D3_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl
        · have hcl := m5e_D3_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl)
  · have hsz2 : 2 ≤ n - 1 := by omega
    have htot_all : ∀ j < n - 1, (ctx.subRawState j).total = 0 := fun j hj => by
      have := ctx.subRawState_total_mono hsmall (show j ≤ n - 1 - 1 by omega) (by omega); omega
    have hinit := clean0_init_dom (ctx.subColState 0) (sub_colState_zero_ne_st1L ctx (by omega))
      (ctx.sub_colState_ne_st3 hsmall 0)
    have hlt_all : ∀ j < n - 1, clean0_ctrl j (ctx.subRawState j) < clean0_N := by
      intro j hj; induction j with
      | zero => exact hinit.1
      | succ m ih =>
        have hinv := subRawState_cap0_inv ctx hsmall (by omega : m < n - 1) (htot_all m (by omega))
        have htr := subNormState_transition ctx hsmall (cap := 0) (n := m) hj
          (Nat.le_of_eq (htot_all (m + 1) hj))
        rw [subNormState_cap0_eq ctx (htot_all m (by omega)), subNormState_cap0_eq ctx (htot_all (m + 1) hj)] at htr
        exact (clean0_step_mem (ih (by omega)) (ctx.sub_colState_ne_st3 hsmall (m + 1)) hinv htr).1
    have hinv_end := subRawState_cap0_inv ctx hsmall (by omega : n - 1 - 1 < n - 1) htot0
    have his3 : (ctx.subRawState (n - 1 - 1)).prev.is3 = false := by
      have hne3 := ctx.sub_colState_ne_st3 hsmall (n - 1 - 1)
      rw [ctx.subRawState_prev]; cases hc : ctx.subColState (n - 1 - 1) <;> first | rfl | exact absurd hc hne3
    have hmiss' : endH2Canon ek fl ((n - 1 - 1) + 2) = none := by
      rw [show n - 1 - 1 + 2 = n by omega]; exact hmiss
    have hfl' : fl = (ctx.subRawState (n - 1 - 1)).leftFree ((n - 1 - 1) + 1) := by
      rw [show n - 1 - 1 + 1 = n - 1 by omega]; exact hfl_eq
    let P_out := poolStepPlain13 0 etL true false
      (poolExtractRunToFrontier true (ctx.subRawState (n - 1 - 1)).prevPrev.hasR
        (ctx.subRawState (n - 1 - 1)).prev.hasR (ctx.subRawState (n - 1 - 1)).prev.hasL
        (ctx.subRawState (n - 1 - 1)).merged false false 1
        (clean0_table.poolAt (clean0_ctrl (n - 1 - 1) (ctx.subRawState (n - 1 - 1)))))
    have hgo := end_defect_v10_refute_single hg (single_windowChordFree true etL) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg_clean htri hdefect etL hetL P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, clean0_table, fun j => clean0_ctrl j (ctx.subRawState j),
          hsmall, hU, clean0_closedOK, hinit.2, fun j hj => ?_, ?_⟩
        · have hinv := subRawState_cap0_inv ctx hsmall (by omega : j < n - 1) (htot_all j (by omega))
          have htr := subNormState_transition ctx hsmall (cap := 0) (n := j) (by omega)
            (Nat.le_of_eq (htot_all (j + 1) (by omega)))
          rw [subNormState_cap0_eq ctx (htot_all j (by omega)), subNormState_cap0_eq ctx (htot_all (j + 1) (by omega))] at htr
          exact (clean0_step_mem (hlt_all j (by omega)) (ctx.sub_colState_ne_st3 hsmall (j + 1)) hinv htr).2.2
        · simp only [decide_eq_true hsz2]; exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out]
        cases etL
        · dsimp only [ek] at hmiss'
          simpa only [his3] using clean0_close_mnte_h2 (hlt_all (n - 1 - 1) (by omega)) (by omega) hinv_end hfl' hmiss'
        · dsimp only [ek] at hmiss'
          simpa only [his3] using clean0_close_m5e_h2 (hlt_all (n - 1 - 1) (by omega)) (by omega) hinv_end hfl' hmiss')

/-- Refutation of `SingleIntervalRefuted.endH2` across all four `EndKind`s. -/
private theorem refute_endH2 {k : EndKind} {fl : Bool} {n : ℕ}
    (hfam : IntervalNodeFamily C r k.familyTag)
    (hD : intLen C r = k.lenOf n) (hT : intTEff C r < ((900 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false k.t0 k.tL)
    (hsub : EndH2Matches C r k fl n) (hmiss : endH2Canon k fl n = none) : False := by
  cases k with
  | a5 => exact refute_endH2_a5_ant (et0 := true) hfam hD hT hflags hsub hmiss
  | ant => exact refute_endH2_a5_ant (et0 := false) hfam hD hT hflags hsub hmiss
  | m5e => exact refute_endH2_m5e_mnte (etL := true) hfam hD hT hflags hsub hmiss
  | mnte => exact refute_endH2_m5e_mnte (etL := false) hfam hD hT hflags hsub hmiss

/-- Refutation of `SingleIntervalRefuted.endH3` for `.a5` (`et0 = true`) and `.ant` (`et0 = false`). -/
private lemma refute_endH3_a5_ant {et0 : Bool} {cls : H3Cls} {n : ℕ}
    (hfam : IntervalNodeFamily C r (if et0 then EndKind.a5 else EndKind.ant).familyTag)
    (hD : intLen C r = (if et0 then EndKind.a5 else EndKind.ant).lenOf n)
    (hThi : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false (if et0 then EndKind.a5 else EndKind.ant).t0
      (if et0 then EndKind.a5 else EndKind.ant).tL)
    (hsub : 4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r (if et0 then EndKind.a5 else EndKind.ant).subOff
        ((if et0 then EndKind.a5 else EndKind.ant).subSz n),
        EndSubCtx C r (if et0 then EndKind.a5 else EndKind.ant) n ctx ∧
        EndH3ClsMatches C r (if et0 then EndKind.a5 else EndKind.ant) n ctx cls)
    (hmissSet : endH3SetCanon (if et0 then EndKind.a5 else EndKind.ant) n = none)
    (hmissCls : endH3ClsCanon (if et0 then EndKind.a5 else EndKind.ant) cls n = none) : False := by
  have hd := ddeg_pos
  have hT_hi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by push_cast at hThi ⊢; linarith
  set ek : EndKind := if et0 then .a5 else .ant
  have hek_or : ek = .a5 ∨ ek = .ant := by dsimp [ek]; cases et0 <;> simp
  have ht0_eq : ek.t0 = et0 := by dsimp [ek]; cases et0 <;> rfl
  have htL_eq : ek.tL = true := by dsimp [ek]; cases et0 <;> rfl
  have hlen_eq : ek.lenOf n = n := by dsimp [ek]; cases et0 <;> rfl
  obtain ⟨hD3, hdeg1, hdeg_clean, htri, hge⟩ := endKind_a5_ant_geom hek_or hfam
  rw [ht0_eq] at hdeg1
  have hD_n : intLen C r = n := hD.trans hlen_eq
  have hD4 : 4 ≤ intLen C r := by
    by_contra hlt
    have hn3 : n = 3 := by omega
    rw [hn3] at hmissSet
    dsimp [ek] at hmissSet; cases et0 <;> simp [endH3SetCanon, endH3SetTable, v10Lookup] at hmissSet
  obtain ⟨ctx0, hEctx0, hcls0⟩ := hsub hD4
  have hsz_eq : n - 3 = intLen C r - 3 := by omega
  have hTlo : 0 ≤ intTEff C r := by have := cleanConc_nonneg C r; linarith
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hT_hi
    (by rwa [ht0_eq, htL_eq] at hflags)
  have hcast_ctx : ∃ ctx : SubStripCtx C r 1 (n - 3),
      (∀ j : Fin (n - 3 + 1), ctx.τ j = intConc C r (1 + j.val)) ∧
      (∀ i : Fin (n - 3), ctx.U i = v10Upper C r (1 + i.val + 1)) ∧
      EndH3ClsMatches C r .a5 n ctx cls := by
    dsimp only [ek] at ctx0 hEctx0 hcls0
    cases et0
    · exact ⟨ctx0, hEctx0.1, hEctx0.2, hcls0⟩
    · exact ⟨ctx0, hEctx0.1, hEctx0.2, hcls0⟩
  obtain ⟨ctx, hτ, hU, hcls⟩ := hcast_ctx
  have hsmall : ctx.subConc 0 (n - 3 + 1) < 600 * ddeg := by
    have hcc := subConc_le_cleanConc ctx (by omega) hτ
      (fun j => ⟨hdeg_clean (1 + j.val + 1) (by omega) (by omega),
        htri (1 + j.val + 1) (by omega) (by omega), htri (1 + j.val) (by omega) (by omega)⟩)
    push_cast at hThi; linarith
  by_cases hD4eq : intLen C r = 4
  · have hsz1 : n - 3 = 1 := by omega
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
    have hne1R := sub_colState_last_ne_st1R ctx (by omega)
    rw [show n - 3 - 1 = 0 by omega] at hne1R
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have heffL : OuterClassifyGeom.effectiveLast (ctx.subColState 0) = ctx.subColState 0 := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne1R
    have his3 : (ctx.subColState 0).is3 = false := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne3
    let P0 := poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
      (poolStepPlain13 1 et0 false false (initStartPool 0 et0).1)
    let P_out := poolExtractRunToFrontier false false (ctx.subColState 0).hasR (ctx.subColState 0).hasL false false false 0 P0
    have hgo := a5_ant_v10_refute_single hg (single_windowChordFree et0 true) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl et0 rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg1 hdeg_clean htri P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, { pools := [P0], edges := [] }, fun _ => 0, hsmall, hU, rfl,
          poolLeBool_dp10_refl _, fun j hj => by omega, ?_⟩
        simp only [show ¬ 2 ≤ n - 3 by omega, decide_false, show n - 3 - 1 = 0 by omega,
          SubStripCtx.subRawState, frozenInit, V10ColState.hasR]
        exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out, P0]
        cases et0
        · have hcl := ant_D4_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl
        · have hcl := a5_D4_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl)
  · have hsz2 : 2 ≤ n - 3 := by omega
    obtain ⟨p2Seq, _, hp2_spec, hTok, hinit, hedges, hlt_end⟩ := endA_table_run (et0 := et0) ctx hsmall hsz2
    have hinv_end := subNormState_cap1_inv ctx hsmall (by omega : n - 3 - 1 < n - 3)
    have hnf_end := subNormState_fields ctx 1 (n - 3 - 1)
    have htot_end := sub_norm1_total ctx hsmall (by omega : n - 3 - 1 < n - 3)
    have hprev_end : (subNormState ctx 1 (n - 3 - 1)).prev = ctx.subColState (n - 3 - 1) :=
      hnf_end.2.1.trans (ctx.subRawState_prev (n - 3 - 1))
    have his3 : (subNormState ctx 1 (n - 3 - 1)).prev.is3 = false := by
      have hne3 := ctx.sub_colState_ne_st3 hsmall (n - 3 - 1)
      rw [hprev_end]; cases hc : ctx.subColState (n - 3 - 1) <;> first | rfl | exact absurd hc hne3
    have hrf_eq : (decide ((subNormState ctx 1 (n - 3 - 1)).prev = .st2) &&
        (decide ((subNormState ctx 1 (n - 3 - 1)).total = 0) || decide (2 ≤ (subNormState ctx 1 (n - 3 - 1)).age))) =
        (ctx.subRawState (n - 3 - 1)).rightFree (n - 3) := by
      unfold FrozenState.rightFree
      rw [decide_eq_true hsz2, Bool.true_and, htot_end, hnf_end.2.1, hnf_end.2.2.2.2.2.2.1]
    have hp2_end := hp2_spec (n - 3 - 1) (by omega)
    have hp2_iff : p2Seq (n - 3 - 1) = true ↔
        ∃ k₀, k₀ + 1 < n - 3 ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀ :=
      hp2_end.trans ⟨fun ⟨k₀, hlt, h0, h1, hp⟩ => ⟨k₀, by omega, h0, h1, hp⟩,
        fun ⟨k₀, hlt, h0, h1, hp⟩ => ⟨k₀, by omega, h0, h1, hp⟩⟩
    have hcls_a5 : cls = endA5_clsOf (subNormState ctx 1 (n - 3 - 1)) (p2Seq (n - 3 - 1)) := by
      unfold endA5_clsOf; dsimp only
      rw [hrf_eq, htot_end, hprev_end, hnf_end.2.2.2.2.2.2.1]
      unfold EndH3ClsMatches at hcls; dsimp only [EndKind.subOff, EndKind.subSz] at hcls
      cases cls with
      | r0 =>
        rcases hcls with h0 | ⟨h1, hrf, hntau⟩
        · simp [h0]
        · simp only [h1, hrf, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨k₀, hk0, h0', h1', hp⟩ := hp2_iff.mp h.1.1.2
            exact hntau ⟨k₀, hk0, h0', h1', hp, h.1.2, hsz2, h.2⟩
          · rfl
      | free_bf =>
        obtain ⟨h1, hrf, hbf⟩ := hcls; simp [h1, hrf, hp2_iff.mpr hbf]
      | free_1x =>
        obtain ⟨h1, hrf, hnbf⟩ := hcls
        have hp_f : p2Seq (n - 3 - 1) = false := by cases h : p2Seq (n - 3 - 1); rfl; exact absurd (hp2_iff.mp h) hnbf
        simp [h1, hrf, hp_f]
      | tau_bf =>
        obtain ⟨h1, hrf, ⟨k₀, hk0, h0', h1', hp, hag1, _, hst2⟩⟩ := hcls
        have hp_t : p2Seq (n - 3 - 1) = true := hp2_iff.mpr ⟨k₀, hk0, h0', h1', hp⟩
        simp [h1, hrf, hp_t, hag1, hst2]
    have hmissSet' : endH3SetCanon ek ((n - 3 - 1) + 4) = none := by
      rw [show n - 3 - 1 + 4 = n by omega]; exact hmissSet
    have hmissCls' : endH3ClsCanon ek cls ((n - 3 - 1) + 4) = none := by
      rw [show n - 3 - 1 + 4 = n by omega]; exact hmissCls
    let T := if et0 then endA5_table else endAnt_table
    let ctrl : ℕ → ℕ := fun j => (if et0 then endA5_ctrl else endAnt_ctrl) j (stripLB (subNormState ctx 1 j)) (p2Seq j)
    let P_out := poolExtractRunToFrontier true (subNormState ctx 1 (n - 3 - 1)).prevPrev.hasR
      (subNormState ctx 1 (n - 3 - 1)).prev.hasR (subNormState ctx 1 (n - 3 - 1)).prev.hasL
      (subNormState ctx 1 (n - 3 - 1)).merged false false 0 (T.poolAt (ctrl (n - 3 - 1)))
    have hgo := a5_ant_v10_refute_single hg (single_windowChordFree et0 true) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl et0 rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg1 hdeg_clean htri P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, T, ctrl, hsmall, hU, hTok, hinit, fun j hj => (hedges j hj).2, ?_⟩
        dsimp only [P_out]
        simp only [decide_eq_true hsz2, hnf_end.1, hnf_end.2.1, hnf_end.2.2.1]
        exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out, T, ctrl]
        cases et0
        · simp only [Bool.false_eq_true, ↓reduceIte] at hlt_end ⊢
          dsimp only [ek] at hmissSet' hmissCls'
          have hcl := endAnt_close_h3 hlt_end (Nat.le_sub_of_add_le hsz2) hinv_end.1 hinv_end.2.1 hinv_end.2.2.1 hinv_end.2.2.2
            hcls_a5 hmissSet' hmissCls'
          rw [his3] at hcl; exact hcl
        · simp only [↓reduceIte] at hlt_end ⊢
          dsimp only [ek] at hmissSet' hmissCls'
          have hcl := endA5_close_h3 hlt_end (Nat.le_sub_of_add_le hsz2) hinv_end.1 hinv_end.2.1 hinv_end.2.2.1 hinv_end.2.2.2
            hcls_a5 hmissSet' hmissCls'
          rw [his3] at hcl; exact hcl)

/-- Refutation of `SingleIntervalRefuted.endH3` for `.m5e` (`etL = true`) and `.mnte` (`etL = false`). -/
private lemma refute_endH3_m5e_mnte {etL : Bool} {cls : H3Cls} {n : ℕ}
    (hfam : IntervalNodeFamily C r (if etL then EndKind.m5e else EndKind.mnte).familyTag)
    (hD : intLen C r = (if etL then EndKind.m5e else EndKind.mnte).lenOf n)
    (hThi : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false (if etL then EndKind.m5e else EndKind.mnte).t0
      (if etL then EndKind.m5e else EndKind.mnte).tL)
    (hsub : 4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r (if etL then EndKind.m5e else EndKind.mnte).subOff
        ((if etL then EndKind.m5e else EndKind.mnte).subSz n),
        EndSubCtx C r (if etL then EndKind.m5e else EndKind.mnte) n ctx ∧
        EndH3ClsMatches C r (if etL then EndKind.m5e else EndKind.mnte) n ctx cls)
    (hmissSet : endH3SetCanon (if etL then EndKind.m5e else EndKind.mnte) n = none)
    (hmissCls : endH3ClsCanon (if etL then EndKind.m5e else EndKind.mnte) cls n = none) : False := by
  have hd := ddeg_pos
  have hT_hi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by push_cast at hThi ⊢; linarith
  set ek : EndKind := if etL then .m5e else .mnte
  have hek_or : ek = .m5e ∨ ek = .mnte := by dsimp [ek]; cases etL <;> simp
  have ht0_eq : ek.t0 = true := by dsimp [ek]; cases etL <;> rfl
  have htL_eq : ek.tL = etL := by dsimp [ek]; cases etL <;> rfl
  have hlen_eq : ek.lenOf n = n + 2 := by dsimp [ek]; cases etL <;> rfl
  obtain ⟨hD3, hdeg_clean, htri, hdefect, hetL, hge⟩ := endKind_m5e_mnte_geom hek_or hfam
  rw [htL_eq] at hetL
  have hD_n : intLen C r = n + 2 := hD.trans hlen_eq
  have hD4 : 4 ≤ intLen C r := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    rw [hn1] at hmissSet
    dsimp [ek] at hmissSet; cases etL <;> simp [endH3SetCanon, endH3SetTable, v10Lookup] at hmissSet
  obtain ⟨ctx0, hEctx0, hcls0⟩ := hsub hD4
  have hsz_eq : n - 1 = intLen C r - 3 := by omega
  have hTlo : 0 ≤ intTEff C r := by have := cleanConc_nonneg C r; linarith
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hT_hi
    (by rwa [ht0_eq, htL_eq] at hflags)
  have hcast_ctx : ∃ ctx : SubStripCtx C r 0 (n - 1),
      (∀ j : Fin (n - 1 + 1), ctx.τ j = intConc C r j.val) ∧
      (∀ i : Fin (n - 1), ctx.U i = v10Upper C r (i.val + 1)) ∧
      EndH3ClsMatches C r .m5e n ctx cls := by
    dsimp only [ek] at ctx0 hEctx0 hcls0
    cases etL
    · exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
        fun i => by simpa [EndKind.subOff] using hEctx0.2 i, hcls0⟩
    · exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
        fun i => by simpa [EndKind.subOff] using hEctx0.2 i, hcls0⟩
  obtain ⟨ctx, hτ, hU, hcls⟩ := hcast_ctx
  have hsmall : ctx.subConc 0 (n - 1 + 1) < 600 * ddeg := by
    have hcc := subConc_le_cleanConc ctx (by omega)
      (fun j => by rw [Nat.zero_add]; exact hτ j)
      (fun j => by
        rw [Nat.zero_add]
        exact ⟨hdeg_clean (j.val + 1) (by omega) (by omega),
          htri (j.val + 1) (by omega), htri j.val (by omega)⟩)
    push_cast at hThi; linarith
  by_cases hD4eq : intLen C r = 4
  · have hsz1 : n - 1 = 1 := by omega
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
    have hne1R := sub_colState_last_ne_st1R ctx (by omega)
    rw [show n - 1 - 1 = 0 by omega] at hne1R
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have heffL : OuterClassifyGeom.effectiveLast (ctx.subColState 0) = ctx.subColState 0 := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne1R
    have his3 : (ctx.subColState 0).is3 = false := by
      cases hc : ctx.subColState 0 <;> first | rfl | exact absurd hc hne3
    let P0 := poolInitRunFromFrontier false false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
      (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)
    let P_out := poolStepPlain13 0 etL true false
      (poolExtractRunToFrontier false false (ctx.subColState 0).hasR (ctx.subColState 0).hasL false false false 1 P0)
    have hgo := end_defect_v10_refute_single hg (single_windowChordFree true etL) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg_clean htri hdefect etL hetL P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, { pools := [P0], edges := [] }, fun _ => 0, hsmall, hU, rfl,
          poolLeBool_dp10_refl _, fun j hj => by omega, ?_⟩
        simp only [show ¬ 2 ≤ n - 1 by omega, decide_false, show n - 1 - 1 = 0 by omega,
          SubStripCtx.subRawState, frozenInit, V10ColState.hasR]
        exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out, P0]
        cases etL
        · have hcl := mnte_D3_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl
        · have hcl := m5e_D3_close (ctx.subColState 0) hne1L hne3
          dsimp only at hcl; rw [heffL, his3] at hcl; exact hcl)
  · have hsz2 : 2 ≤ n - 1 := by omega
    obtain ⟨p2Seq, hp2_0, hp2_S⟩ : ∃ p2Seq : ℕ → Bool, p2Seq 0 = false ∧
        ∀ j, p2Seq (j + 1) =
          clean1_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
            (ctx.subRawBranch j) (p2Seq j) :=
      ⟨Nat.rec false fun j acc =>
        clean1_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
          (ctx.subRawBranch j) acc, rfl, fun _ => rfl⟩
    obtain ⟨ok12Seq, hok_0, hok_S⟩ : ∃ ok12Seq : ℕ → Bool, ok12Seq 0 = false ∧
        ∀ j, ok12Seq (j + 1) =
          clean1_nextOk12 j (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
            (ctx.subRawBranch j) (ok12Seq j) :=
      ⟨Nat.rec false fun j acc =>
        clean1_nextOk12 j (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
          (ctx.subRawBranch j) acc, rfl, fun _ => rfl⟩
    have hseq_spec : ∀ j < n - 1,
        (p2Seq j = true ↔
          ∃ k₀, k₀ < j ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
            ctx.SubIsPipe2Step k₀) ∧
        (ok12Seq j = true ↔
          ∃ k₀, k₀ < j ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
            ctx.SubIsPipe2Step k₀ ∧ k₀ = 1 ∧ ctx.subColState 0 = .st2) := by
      intro j hj; induction j with
      | zero => simp [hp2_0, hok_0]
      | succ m ih =>
        obtain ⟨ihp, iho⟩ := ih (by omega)
        have htot_m := sub_norm1_total ctx hsmall (by omega : m < n - 1)
        have htot_m1 := sub_norm1_total ctx hsmall hj
        have hle_m := ctx.sub_raw_total_le_one hsmall (by omega : m < n - 1)
        have hle_m1 := ctx.sub_raw_total_le_one hsmall hj
        have hmono := ctx.subRawState_total_mono hsmall (Nat.le_succ m) hj
        rw [hp2_S m, hok_S m]; unfold clean1_nextP2 clean1_nextOk12
        rw [htot_m, htot_m1]
        by_cases ht1 : (ctx.subRawState (m + 1)).total = 0
        · simp only [ht1, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
          refine ⟨fun k₀ ⟨hk0, _, h1, _⟩ => ?_, fun k₀ ⟨hk0, _, h1, _⟩ => ?_⟩
          · have := ctx.subRawState_total_mono hsmall (show k₀ + 1 ≤ m + 1 by omega) hj; omega
          · have := ctx.subRawState_total_mono hsmall (show k₀ + 1 ≤ m + 1 by omega) hj; omega
        · have h1 : (ctx.subRawState (m + 1)).total = 1 := by omega
          by_cases ht0 : (ctx.subRawState m).total = 0
          · simp only [ht1, ↓reduceIte]
            simp only [ht0, h1, and_self, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq]
            constructor
            · rw [and_assoc, and_assoc, ← sub_isPipe2Step_iff ctx hsmall hj]
              exact ⟨fun hp => ⟨m, Nat.lt_succ_self m, ht0, h1, hp⟩,
                fun ⟨k₀, hk0, h0', h1', hp⟩ => by
                  have heq := sub_end_p2_unique ctx hsmall (by omega) hj h0' h1' ht0 h1
                  rwa [← heq]⟩
            · have hlb_iff : m = 1 → ((subNormState ctx 1 m).leftBusy = false ↔ ctx.subColState 0 = .st2) := by
                intro hm1; subst hm1
                rw [(subNormState_fields ctx 1 1).2.2.2.2.1, sub_leftBusy_step1_of_total0 ctx hsmall hsz2 ht0]
                simp
              constructor
              · rintro ⟨⟨⟨⟨⟨hm1, hlb⟩, hp⟩, hc⟩, hb⟩, hox⟩
                have hpipe := (sub_isPipe2Step_iff ctx hsmall hj).mpr ⟨hp, hc, hb, hox⟩
                exact ⟨m, Nat.lt_succ_self m, ht0, h1, hpipe, hm1, (hlb_iff hm1).mp hlb⟩
              · rintro ⟨k₀, hk0, h0', h1', hp, hk1, h0st2⟩
                have heq := sub_end_p2_unique ctx hsmall (by omega) hj h0' h1' ht0 h1
                subst heq
                obtain ⟨a, b, c, d⟩ := (sub_isPipe2Step_iff ctx hsmall hj).mp hp
                exact ⟨⟨⟨⟨⟨hk1, (hlb_iff hk1).mpr h0st2⟩, a⟩, b⟩, c⟩, d⟩
          · simp only [ht1, ht0, false_and, ↓reduceIte, ihp, iho]
            constructor
            · exact ⟨fun ⟨k₀, hk0, h0', h1', hp⟩ => ⟨k₀, by omega, h0', h1', hp⟩,
                fun ⟨k₀, hk0, h0', h1', hp⟩ => ⟨k₀, by
                  have hne : k₀ ≠ m := fun heq => by rw [heq] at h0'; omega
                  omega, h0', h1', hp⟩⟩
            · exact ⟨fun ⟨k₀, hk0, h0', h1', hp, hm1, h0st2⟩ => ⟨k₀, by omega, h0', h1', hp, hm1, h0st2⟩,
                fun ⟨k₀, hk0, h0', h1', hp, hm1, h0st2⟩ => ⟨k₀, by
                  have hne : k₀ ≠ m := fun heq => by rw [heq] at h0'; omega
                  omega, h0', h1', hp, hm1, h0st2⟩⟩
    have hinit := clean1_init_dom (ctx.subColState 0) (sub_colState_zero_ne_st1L ctx (by omega))
      (ctx.sub_colState_ne_st3 hsmall 0)
    have hinit0 := subNormState_init ctx hsmall 1
    have hlt_all : ∀ j < n - 1, clean1_ctrl j (subNormState ctx 1 j) (p2Seq j) (ok12Seq j) < clean1_N := by
      intro j hj; induction j with
      | zero => rw [hinit0, hp2_0, hok_0]; exact hinit.1
      | succ m ih =>
        have hinv := subNormState_cap1_inv ctx hsmall (by omega : m < n - 1)
        have htr := subNormState_transition ctx hsmall hj (ctx.sub_raw_total_le_one hsmall hj)
        have hst := clean1_step_mem (ih (by omega)) (ctx.sub_colState_ne_st3 hsmall (m + 1))
          hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
        rw [← hp2_S m, ← hok_S m] at hst; exact hst.1
    have hinv_end := subNormState_cap1_inv ctx hsmall (by omega : n - 1 - 1 < n - 1)
    have hnf_end := subNormState_fields ctx 1 (n - 1 - 1)
    have htot_end := sub_norm1_total ctx hsmall (by omega : n - 1 - 1 < n - 1)
    have his3 : (subNormState ctx 1 (n - 1 - 1)).prev.is3 = false := by
      have hne3 := ctx.sub_colState_ne_st3 hsmall (n - 1 - 1)
      rw [hnf_end.2.1, ctx.subRawState_prev]
      cases hc : ctx.subColState (n - 1 - 1) <;> first | rfl | exact absurd hc hne3
    have hlf_eq : (!(subNormState ctx 1 (n - 1 - 1)).leftBusy) = (ctx.subRawState (n - 1 - 1)).leftFree (n - 1) := by
      unfold FrozenState.leftFree; rw [decide_eq_true hsz2, Bool.true_and, hnf_end.2.2.2.2.1]
    obtain ⟨hp2_end, hok_end⟩ := hseq_spec (n - 1 - 1) (by omega)
    have hp2_iff : p2Seq (n - 1 - 1) = true ↔
        ∃ k₀, k₀ + 1 < n - 1 ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀ :=
      hp2_end.trans ⟨fun ⟨k₀, hlt, a, b, c⟩ => ⟨k₀, Nat.add_lt_of_lt_sub hlt, a, b, c⟩,
        fun ⟨k₀, hlt, a, b, c⟩ => ⟨k₀, Nat.lt_sub_of_add_lt hlt, a, b, c⟩⟩
    have hok_iff : (p2Seq (n - 1 - 1) && ok12Seq (n - 1 - 1)) = true ↔
        ∃ k₀, k₀ + 1 < n - 1 ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀ ∧ k₀ = 1 ∧ 3 ≤ n - 1 ∧ ctx.subColState 0 = .st2 := by
      rw [Bool.and_eq_true, hp2_iff, hok_end]
      constructor
      · rintro ⟨_, k₀, hlt, a, b, c, hm1, hst2⟩
        have hlt' := Nat.add_lt_of_lt_sub hlt
        exact ⟨k₀, hlt', a, b, c, hm1, by subst hm1; exact Nat.succ_le_of_lt hlt', hst2⟩
      · rintro ⟨k₀, hlt, a, b, c, hm1, _, hst2⟩
        exact ⟨⟨k₀, hlt, a, b, c⟩, ⟨k₀, Nat.lt_sub_of_add_lt hlt, a, b, c, hm1, hst2⟩⟩
    have hcls_eq : cls = clean1_endH3ClsOf (subNormState ctx 1 (n - 1 - 1)) (p2Seq (n - 1 - 1)) (ok12Seq (n - 1 - 1)) := by
      unfold clean1_endH3ClsOf; rw [htot_end, hlf_eq]
      unfold EndH3ClsMatches at hcls; dsimp only [EndKind.subOff, EndKind.subSz] at hcls
      cases cls with
      | r0 =>
        rcases hcls with h0 | ⟨h1, hlf, hntau⟩
        · simp [h0]
        · have hnot : (p2Seq (n - 1 - 1) && ok12Seq (n - 1 - 1)) = false := by
            cases h : (p2Seq (n - 1 - 1) && ok12Seq (n - 1 - 1)); rfl; exact absurd (hok_iff.mp h) hntau
          simp [h1, hlf, hnot]
      | free_bf =>
        obtain ⟨h1, hlf, hbf⟩ := hcls; simp [h1, hlf, hp2_iff.mpr hbf]
      | free_1x =>
        obtain ⟨h1, hlf, hnbf⟩ := hcls
        have hp_f : p2Seq (n - 1 - 1) = false := by cases h : p2Seq (n - 1 - 1); rfl; exact absurd (hp2_iff.mp h) hnbf
        simp [h1, hlf, hp_f]
      | tau_bf =>
        obtain ⟨h1, hlf, htau⟩ := hcls; simp [h1, hlf, hok_iff.mpr htau]
    have hmissSet' : endH3SetCanon ek ((n - 1 - 1) + 2) = none := by
      rw [show n - 1 - 1 + 2 = n by omega]; exact hmissSet
    have hmissCls' : endH3ClsCanon ek cls ((n - 1 - 1) + 2) = none := by
      rw [show n - 1 - 1 + 2 = n by omega]; exact hmissCls
    let P_out := poolStepPlain13 0 etL true false
      (poolExtractRunToFrontier true (subNormState ctx 1 (n - 1 - 1)).prevPrev.hasR
        (subNormState ctx 1 (n - 1 - 1)).prev.hasR (subNormState ctx 1 (n - 1 - 1)).prev.hasL
        (subNormState ctx 1 (n - 1 - 1)).merged false false 1
        (clean1_table.poolAt (clean1_ctrl (n - 1 - 1) (subNormState ctx 1 (n - 1 - 1))
          (p2Seq (n - 1 - 1)) (ok12Seq (n - 1 - 1)))))
    have hgo := end_defect_v10_refute_single hg (single_windowChordFree true etL) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl
    dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
    rw [cycShift_zero_eq C r] at hgo
    exact hgo hD3 hdeg_clean htri hdefect etL hetL P_out
      (fun h3 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, clean1_table, fun j => clean1_ctrl j (subNormState ctx 1 j) (p2Seq j) (ok12Seq j),
          hsmall, hU, clean1_closedOK,
          by dsimp only; rw [hinit0, hp2_0, hok_0, show (initStartPool 0 true).2 = false from rfl]; exact hinit.2,
          fun j hj => ?_, ?_⟩
        · have hj_lt : j < n - 1 := Nat.lt_of_lt_of_le hj (Nat.sub_le _ _)
          have hj1_lt : j + 1 < n - 1 := Nat.add_lt_of_lt_sub hj
          have hinv := subNormState_cap1_inv ctx hsmall hj_lt
          have htr := subNormState_transition ctx hsmall (cap := 1) (n := j) hj1_lt
            (ctx.sub_raw_total_le_one hsmall hj1_lt)
          have hst := clean1_step_mem (hlt_all j hj_lt) (ctx.sub_colState_ne_st3 hsmall (j + 1))
            hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
          have hp_params : (ctx.subRawBranch j).params (subNormState ctx 1 j) (ctx.subColState (j + 1)) =
              (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1)) :=
            frozenNormalize_params 1 _ _ _
          rw [← hp2_S j, ← hok_S j, hp_params] at hst
          exact hst.2.2
        · dsimp only [P_out]
          simp only [decide_eq_true hsz2, hnf_end.1, hnf_end.2.1, hnf_end.2.2.1]
          exact poolLeBool_dp13_refl_loc _)
      (by
        dsimp only [P_out]
        cases etL
        · dsimp only [ek] at hmissSet' hmissCls'
          have hcl := clean1_close_mnte_h3
            (hlt_all (n - 1 - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hsz2) Nat.zero_lt_one))
            (Nat.le_sub_of_add_le hsz2)
            hinv_end.1 hinv_end.2.1 hinv_end.2.2.1 hinv_end.2.2.2 hcls_eq hmissSet' hmissCls'
          rw [his3] at hcl; exact hcl
        · dsimp only [ek] at hmissSet' hmissCls'
          have hcl := clean1_close_m5e_h3
            (hlt_all (n - 1 - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hsz2) Nat.zero_lt_one))
            (Nat.le_sub_of_add_le hsz2)
            hinv_end.1 hinv_end.2.1 hinv_end.2.2.1 hinv_end.2.2.2 hcls_eq hmissSet' hmissCls'
          rw [his3] at hcl; exact hcl)

/-- Refutation of `SingleIntervalRefuted.endH3` across all four `EndKind`s. -/
private theorem refute_endH3 {k : EndKind} {cls : H3Cls} {n : ℕ}
    (hfam : IntervalNodeFamily C r k.familyTag)
    (hD : intLen C r = k.lenOf n)
    (_hTlo : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) (hThi : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false k.t0 k.tL)
    (hsub : 4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧ EndH3ClsMatches C r k n ctx cls)
    (hmissSet : endH3SetCanon k n = none) (hmissCls : endH3ClsCanon k cls n = none) : False := by
  cases k with
  | a5 => exact refute_endH3_a5_ant (et0 := true) hfam hD hThi hflags hsub hmissSet hmissCls
  | ant => exact refute_endH3_a5_ant (et0 := false) hfam hD hThi hflags hsub hmissSet hmissCls
  | m5e => exact refute_endH3_m5e_mnte (etL := true) hfam hD hThi hflags hsub hmissSet hmissCls
  | mnte => exact refute_endH3_m5e_mnte (etL := false) hfam hD hThi hflags hsub hmissSet hmissCls

private lemma doubleEnd_family_doubleDefect (hDE : DoubleEnd C r)
    (hThi : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg) :
    IntervalNodeFamily C r .doubleDefect := by
  obtain ⟨tag, hfam⟩ := classify_interval_family C r
  have hlen := hDE.hlen
  have hleft := hDE.hleft
  have hright := hDE.hright
  have hd := ddeg_pos
  cases hfam with
  | triD1 h _ | m1Edge h _ | E5_5 h _ _ _ _ | Ent_5 h _ _ _ _ | E5_nt h _ _ _ _ => omega
  | cleanStrip _ hdeg4 htri =>
    rcases hleft with ⟨_, h5⟩ | ⟨hnt, _⟩
    · have h4 := hdeg4 ⟨0, by omega⟩; simp only [Nat.zero_add] at h4; omega
    · exact absurd (htri ⟨0, by omega⟩) hnt
  | A5 _ c hc h5 htri =>
    rcases hright with ⟨_, h5r⟩ | ⟨hnt, _⟩
    · have hne : (⟨intLen C r - 2, by omega⟩ : Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨intLen C r - 2, by omega⟩ hne; dsimp only at h4
      rw [show intLen C r - 2 + 1 = intLen C r - 1 by omega] at h4; omega
    · exact absurd (htri ⟨intLen C r - 1, by omega⟩) hnt
  | Ant _ e he hdeg4 hnt =>
    rcases hright with ⟨_, h5r⟩ | ⟨hntr, _⟩
    · have h4 := hdeg4 ⟨intLen C r - 2, by omega⟩; dsimp only at h4
      rw [show intLen C r - 2 + 1 = intLen C r - 1 by omega] at h4; omega
    · have hne : (⟨intLen C r - 1, by omega⟩ : Fin (intLen C r)) ≠ e := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact absurd (hnt.2 ⟨intLen C r - 1, by omega⟩ hne) hntr
  | m5e _ c hc h5 htri =>
    rcases hleft with ⟨_, h5l⟩ | ⟨hnt, _⟩
    · have hne : (⟨0, by omega⟩ : Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨0, by omega⟩ hne; simp only [Nat.zero_add] at h4; omega
    · exact absurd (htri ⟨0, by omega⟩) hnt
  | mnte _ e he hdeg4 hnt =>
    rcases hleft with ⟨_, h5l⟩ | ⟨hntl, _⟩
    · have h4 := hdeg4 ⟨0, by omega⟩; simp only [Nat.zero_add] at h4; omega
    · have hne : (⟨0, by omega⟩ : Fin (intLen C r)) ≠ e := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact absurd (hnt.2 ⟨0, by omega⟩ hne) hntl
  | m5i _ c hc0 _ h5 htri =>
    rcases hleft with ⟨_, h5l⟩ | ⟨hnt, _⟩
    · have hne : (⟨0, by omega⟩ : Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨0, by omega⟩ hne; simp only [Nat.zero_add] at h4; omega
    · exact absurd (htri ⟨0, by omega⟩) hnt
  | mnti _ e he0 _ hdeg4 hnt =>
    rcases hleft with ⟨_, h5l⟩ | ⟨hntl, _⟩
    · have h4 := hdeg4 ⟨0, by omega⟩; simp only [Nat.zero_add] at h4; omega
    · have hne : (⟨0, by omega⟩ : Fin (intLen C r)) ≠ e := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact absurd (hnt.2 ⟨0, by omega⟩ hne) hntl
  | doubleDefect hlen' hsum => exact .doubleDefect hlen' hsum
  | highDefect hlen' hsum =>
    exfalso
    have hge := family_intTEff_ge_cleanConc (.highDefect hlen' hsum)
    have hcc := cleanConc_nonneg C r
    simp only [FamilyTag.baseW] at hge; push_cast at hge hThi; linarith

/-- Refutation of `SingleIntervalRefuted.doubleEnd` across all four `(t0, tL)` pairs. -/
private theorem refute_doubleEnd {t0 tL : Bool} {k : ℕ} (hDE : DoubleEnd C r)
    (hD : intLen C r = k + 3) (hThi : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL) (hmiss : doubleEndCanon t0 tL k = none) : False := by
  have hd := ddeg_pos
  have hk0 : k ≠ 0 := by
    rintro rfl; cases t0 <;> cases tL <;> simp [doubleEndCanon, doubleEndTable, v10Lookup] at hmiss
  have hk2 : k ≠ 2 := by
    rintro rfl; cases t0 <;> cases tL <;> simp [doubleEndCanon, doubleEndTable, v10Lookup] at hmiss
  have hTlo : 0 ≤ intTEff C r := by have := hDE.hT; push_cast at this; linarith
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hThi.le hflags
  have hdeg1 : (unitNbs M.X (ivP C r 1)).card ≤ 4 + (if t0 then 1 else 0) := by
    have ht0_iff : t0 = true ↔ isTriEdge M.X C (intVert C r 0) := by
      simpa only [intVert_zero] using hflags.ht0
    rcases hDE.hleft with ⟨ht, h5⟩ | ⟨hnt, h4⟩
    · rw [ht0_iff.mpr ht]; change (unitNbs M.X (C.poly.v (intVert C r 1))).card ≤ 5; omega
    · have hf : t0 = false := by cases ht : t0; rfl; exact absurd (ht0_iff.mp ht) hnt
      rw [hf]; change (unitNbs M.X (C.poly.v (intVert C r 1))).card ≤ 4; omega
  have hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C r → (unitNbs M.X (ivP C r j)).card = 4 :=
    fun j hj1 hj2 => hDE.hdeg j hj1 (by omega)
  have htri : ∀ j, 1 ≤ j → j + 1 < intLen C r → isTriEdge M.X C (intVert C r j) :=
    fun j hj1 hj2 => hDE.htri j hj1 (by omega)
  have hdefect : EndDefectAt C r (intLen C r - 1) := by
    rcases hDE.hright with ⟨ht, h5⟩ | ⟨_, h4⟩
    · exact Or.inr ⟨ht, Nat.le_of_eq h5⟩
    · exact Or.inl (Nat.le_of_eq h4)
  have hetL : tL = true ↔ isTriEdge M.X C (intVert C r (intLen C r - 1)) := by
    rw [← intLastEdge_eq]; exact hflags.htL
  have hgo := double_defect_v10_refute_single hg (single_windowChordFree t0 tL) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl t0 tL rfl
  dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
  rw [cycShift_zero_eq C r] at hgo
  by_cases hk1 : k = 1
  · subst hk1
    let init := initStartPool 0 t0
    let P_out := poolStepPlain13 0 tL true false
      (poolStepPlain13 1 true true false
        (poolStepPlain13 0 true t0 false
          (poolStepPlain13 1 t0 init.2 (init.2 && t0)
            (poolPrepNonM1 init.2 t0 true 0 init.1))))
    exact hgo hDE.hlen hdeg1 hdeg_clean htri hdefect hetL P_out
      (fun h3 => by omega)
      (fun _ => poolLeBool_dp13_refl_loc _)
      (fun h5 => by omega)
      (doubleEnd_D4_close t0 tL)
  · have hk3 : 3 ≤ k := by omega
    have hsz_eq : k - 1 = intLen C r - 4 := by omega
    have hsz2 : 2 ≤ k - 1 := by omega
    have hfam := doubleEnd_family_doubleDefect hDE hThi
    have hge := family_intTEff_ge_cleanConc hfam
    have hclean_lt : cleanConc C r < (300 : ℝ) * ddeg := by
      simp only [FamilyTag.baseW] at hge; push_cast at hge hThi; linarith
    have hT_le : intTEff C r ≤ 5 * Real.pi / 6 := by
      have hpi := pi_div_three_eq_ddeg; push_cast at hThi; linarith
    let ctx : SubStripCtx C r 1 (k - 1) :=
      SubStripCtx.ofCleanWin hT_le (off := 1) (sz := k - 1) (by omega)
        (fun j hj => ⟨hdeg_clean (1 + j + 1) (by omega) (by omega),
          htri (1 + j + 1) (by omega) (by omega), htri (1 + j) (by omega) (by omega)⟩)
    have hcc : ctx.subConc 0 (k - 1 + 1) ≤ cleanConc C r :=
      subConc_le_cleanConc ctx (by omega) (fun _ => rfl)
        (fun j => ⟨hdeg_clean (1 + j.val + 1) (by omega) (by omega),
          htri (1 + j.val + 1) (by omega) (by omega), htri (1 + j.val) (by omega) (by omega)⟩)
    have hsmall : ctx.subConc 0 (k - 1 + 1) < 600 * ddeg := by linarith
    have htot0 : (ctx.subRawState (k - 1 - 1)).total = 0 := by
      have hle1 := ctx.sub_raw_total_le_one hsmall (by omega : k - 1 - 1 < k - 1)
      by_contra hne
      have h1 : (ctx.subRawState (k - 1 - 1)).total = 1 := by omega
      have h300 := (subStrip_subConc_ge_credit hsmall (by omega) h1).1
      linarith
    obtain ⟨p2Seq, _, _, hTok, hinit, hedges, hlt_end⟩ := endA_table_run (et0 := t0) ctx hsmall hsz2
    have hinv_end := subRawState_cap0_inv ctx hsmall (by omega : k - 1 - 1 < k - 1) htot0
    have hnorm_end := sub_norm1_of_total0 ctx htot0
    have his3 : (ctx.subRawState (k - 1 - 1)).prev.is3 = false := by
      have hne3 := ctx.sub_colState_ne_st3 hsmall (k - 1 - 1)
      rw [ctx.subRawState_prev]
      cases hc : ctx.subColState (k - 1 - 1) <;> first | rfl | exact absurd hc hne3
    have hmiss' : doubleEndCanon t0 tL ((k - 1 - 1) + 2) = none := by
      rw [show k - 1 - 1 + 2 = k by omega]; exact hmiss
    have hrc0 : (subNormState ctx 1 (k - 1 - 1)).rClosed = 0 := by rw [hnorm_end]; exact hinv_end.1
    have hrt0 : (subNormState ctx 1 (k - 1 - 1)).rTele = 0 := by rw [hnorm_end]; exact hinv_end.2.1
    have hh60 : (subNormState ctx 1 (k - 1 - 1)).has60 = false := by rw [hnorm_end]; exact hinv_end.2.2.1
    have hag0 : -1 ≤ (subNormState ctx 1 (k - 1 - 1)).age := by rw [hnorm_end, hinv_end.2.2.2.1]; omega
    exact hgo hDE.hlen hdeg1 hdeg_clean htri hdefect hetL
      (poolStepPlain13 0 tL true false
        (poolExtractRunToFrontier true (ctx.subRawState (k - 1 - 1)).prevPrev.hasR
          (ctx.subRawState (k - 1 - 1)).prev.hasR (ctx.subRawState (k - 1 - 1)).prev.hasL
          (ctx.subRawState (k - 1 - 1)).merged false false 1
          ((if t0 then endA5_table else endAnt_table).poolAt
            ((if t0 then endA5_ctrl else endAnt_ctrl) (k - 1 - 1) (stripLB (subNormState ctx 1 (k - 1 - 1)))
              (p2Seq (k - 1 - 1))))))
      (fun h3 => by omega)
      (fun h4 => by omega)
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, (if t0 then endA5_table else endAnt_table),
          fun j => (if t0 then endA5_ctrl else endAnt_ctrl) j (stripLB (subNormState ctx 1 j)) (p2Seq j),
          hsmall, fun _ => rfl, hTok, hinit, fun j hj => (hedges j hj).2, ?_⟩
        simp only [decide_eq_true hsz2]; exact poolLeBool_dp13_refl_loc _)
      (by
        cases t0 <;> cases tL <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have hcl := endAnt_close_dent hlt_end (by omega) hrc0 hrt0 hh60 hag0 hmiss'
          simpa only [hnorm_end, his3] using hcl
        · have hcl := endAnt_close_de5 hlt_end (by omega) hrc0 hrt0 hh60 hag0 hmiss'
          simpa only [hnorm_end, his3] using hcl
        · have hcl := endA5_close_dent hlt_end (by omega) hrc0 hrt0 hh60 hag0 hmiss'
          simpa only [hnorm_end, his3] using hcl
        · have hcl := endA5_close_de5 hlt_end (by omega) hrc0 hrt0 hh60 hag0 hmiss'
          simpa only [hnorm_end, his3] using hcl)

end EndpointRefutations

/-! ## Section 5: Interior Corner Refutations (`m5i`, `mnti`) -/

section InteriorCornerRefutations

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

private lemma assocDP_leBool_trans {K : Type} [DecidableEq K] {a b c : List (K × Int)}
    (hab : AssocDP.leBool a b = true) (hbc : AssocDP.leBool b c = true) :
    AssocDP.leBool a c = true := by
  unfold AssocDP.leBool at hab hbc ⊢
  rw [List.all_eq_true] at hab hbc ⊢
  intro p hp
  have h1 := hab p hp
  rw [Bool.or_eq_true] at h1 ⊢
  rcases h1 with hneg | hany
  · exact Or.inl hneg
  · rw [List.any_eq_true] at hany
    obtain ⟨q, hqb, hqeq⟩ := hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqeq
    have h2 := hbc q hqb
    rw [Bool.or_eq_true] at h2
    rcases h2 with hqneg | hqany
    · simp only [decide_eq_true_eq] at hqneg
      exact Or.inl (decide_eq_true (by omega))
    · rw [List.any_eq_true] at hqany
      obtain ⟨r', hr'c, hr'eq⟩ := hqany
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'eq
      right; rw [List.any_eq_true]
      exact ⟨r', hr'c, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hr'eq.1.trans hqeq.1, by omega⟩⟩

private lemma poolLeBool_dp6_trans {A B D : List DP6}
    (h1 : poolLeBool DP6.leBool A B = true) (h2 : poolLeBool DP6.leBool B D = true) :
    poolLeBool DP6.leBool A D = true := by
  unfold poolLeBool at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro d hd
  have hb := List.any_eq_true.mp (h2 d hd)
  obtain ⟨b, hbB, hdb⟩ := hb
  have ha := List.any_eq_true.mp (h1 b hbB)
  obtain ⟨a, haA, hba⟩ := ha
  rw [List.any_eq_true]
  exact ⟨a, haA, assocDP_leBool_trans hba hdb⟩

private lemma emptyFixTable_closedOK (es : List RunColParams) :
    ({ pools := [[]], edges := es.map fun p => (0, 0, p) } : FixPoolTable).closedOK = true := by
  simp [FixPoolTable.closedOK, checkFixEdge, FixPoolTable.poolAt]

private lemma poolFrontierToOpen6L0_init_eq :
    poolFrontierToOpen6L0 false (poolPrepNonM1 false true true 0 (initStartPool 0 true).1) =
    poolFrontierToOpen6L0 true (poolPrepNonM1 false true true 0 (initStartPool 0 true).1) :=
  Eq.refl _

private lemma cornerL_run_cap0 {off L4 : ℕ} (ctxL : SubStripCtx C r off L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg) (hL4 : 1 ≤ L4)
    (htotL : (ctxL.subRawState (L4 - 1)).total = 0) :
    let ctrlL : ℕ → ℕ := fun k => cornerL_ctrl (k + 1) (ctxL.subRawState k)
    poolLeBool DP10.leBool (cornerL_table.poolAt (ctrlL 0))
      (poolInitRunFromFrontier false false (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
        (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true ∧
    (∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ cornerL_table.edges) ∧
    (let sL := ctxL.subRawState (L4 - 1)
     poolLeBool DP6.leBool
       (cornerL_open6.get (cornerL_open6Slot (min L4 24) (if 24 ≤ L4 then false else !sL.leftBusy) sL.prev.hasR))
       (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
         (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (cornerL_table.poolAt (ctrlL (L4 - 1)))) = true) := by
  have htot_all : ∀ k < L4, (ctxL.subRawState k).total = 0 := fun k hk => by
    have := ctxL.subRawState_total_mono hsmallL (show k ≤ L4 - 1 by omega) (by omega); omega
  have hinit := cornerL_init_dom (ctxL.subColState 0) (sub_colState_zero_ne_st1L ctxL hL4)
    (ctxL.sub_colState_ne_st3 hsmallL 0)
  have hlt_all : ∀ k < L4, cornerL_ctrl (k + 1) (ctxL.subRawState k) < cornerL_N := by
    intro k hk; induction k with
    | zero => exact hinit.1
    | succ m ih =>
      have hinv := subRawState_cap0_inv ctxL hsmallL (by omega : m < L4) (htot_all m (by omega))
      have hz : (ctxL.subRawState m).rClosed = 0 ∧ (ctxL.subRawState m).rTele = 0 ∧
          (ctxL.subRawState m).has60 = false ∧ (ctxL.subRawState m).age = 0 ∧ (ctxL.subRawState m).atR.val = 0 :=
        ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
      have htr := subNormState_transition ctxL hsmallL (cap := 0) (n := m) hk
        (Nat.le_of_eq (htot_all (m + 1) hk))
      rw [subNormState_cap0_eq ctxL (htot_all m (by omega)), subNormState_cap0_eq ctxL (htot_all (m + 1) hk)] at htr
      exact (cornerL_step_mem (ih (by omega)) (by omega) (ctxL.sub_colState_ne_st3 hsmallL (m + 1)) hz htr).1
  refine ⟨hinit.2.2, fun k hk => ?_, ?_⟩
  · have hinv := subRawState_cap0_inv ctxL hsmallL (by omega : k < L4) (htot_all k (by omega))
    have hz : (ctxL.subRawState k).rClosed = 0 ∧ (ctxL.subRawState k).rTele = 0 ∧
        (ctxL.subRawState k).has60 = false ∧ (ctxL.subRawState k).age = 0 ∧ (ctxL.subRawState k).atR.val = 0 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
    have htr := subNormState_transition ctxL hsmallL (cap := 0) (n := k) (by omega)
      (Nat.le_of_eq (htot_all (k + 1) (by omega)))
    rw [subNormState_cap0_eq ctxL (htot_all k (by omega)), subNormState_cap0_eq ctxL (htot_all (k + 1) (by omega))] at htr
    exact (cornerL_step_mem (hlt_all k (by omega)) (by omega) (ctxL.sub_colState_ne_st3 hsmallL (k + 1)) hz htr).2.2
  · have hinv := subRawState_cap0_inv ctxL hsmallL (by omega : L4 - 1 < L4) htotL
    have hz : (ctxL.subRawState (L4 - 1)).rClosed = 0 ∧ (ctxL.subRawState (L4 - 1)).rTele = 0 ∧
        (ctxL.subRawState (L4 - 1)).has60 = false ∧ (ctxL.subRawState (L4 - 1)).age = 0 ∧
        (ctxL.subRawState (L4 - 1)).atR.val = 0 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
    have hlt_end : cornerL_ctrl L4 (ctxL.subRawState (L4 - 1)) < cornerL_N := by
      have := hlt_all (L4 - 1) (by omega); rwa [show L4 - 1 + 1 = L4 by omega] at this
    have hex := cornerL_extract_open6 hlt_end hL4 hz
    dsimp only
    rw [show L4 - 1 + 1 = L4 by omega, ← ctxL.subRawState_prev (L4 - 1)]
    exact hex

/-- Refutation of `SingleIntervalRefuted.m5i` (both `deg(u5) ≤ 5` budget and `deg(u5) = 6` hex). -/
private theorem refute_m5i {lf rf : Bool} {L4 R4 : ℕ} {u5 : Plane}
    (hfam : IntervalNodeFamily C r .m5i) (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD : intLen C r = L4 + R4 + 2) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
    (hsub : M5iH2Matches C r lf rf L4 R4 u5) (hmiss : m5iCanon lf rf L4 R4 = none) : False := by
  have hd := ddeg_pos
  obtain ⟨ctxL, ctxR, hM5, htL0, htR0, hlf_eq, hrf_eq⟩ := hsub
  have hnnL := subStrip_subConc_nonneg ctxL
  have hnnR := subStrip_subConc_nonneg ctxR
  have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hTlo : 0 ≤ intTEff C r := by linarith [hM5.1]
  have hT_hi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by push_cast at hT ⊢; linarith
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r → j ≠ L4 + 1 → (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L4 := by
        by_contra hne
        have h4 := h5.2 ⟨L4, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C r (L4 + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ : Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r, isTriEdge M.X C (intVert C r j) := by
    cases hfam with
    | m5i _ _ _ _ _ htri' => intro j hj; exact htri' ⟨j, hj⟩
  have hflags : IntervalFlags C r false true true :=
    ⟨⟨(fun h => by cases h), (fun h => by omega)⟩,
     ⟨(fun _ => by simpa only [intVert_zero] using htri 0 (by omega)), (fun _ => rfl)⟩,
     ⟨(fun _ => by rw [intLastEdge_eq]; exact htri (intLen C r - 1) (by omega)), (fun _ => rfl)⟩⟩
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hT_hi hflags
  have hlf_lb : (!(ctxL.subRawState (L4 - 1)).leftBusy) = lf := by
    rw [hlf_eq]
    by_cases h1 : L4 = 1
    · subst h1; simp [SubStripCtx.subRawState, frozenInit]
    · simp only [h1, ↓reduceIte]; unfold FrozenState.leftFree
      rw [decide_eq_true (show 2 ≤ L4 by omega), Bool.true_and]
  have hrf_st2 : rf = decide ((ctxR.subRawState (R4 - 1)).prev = .st2) := by
    rw [hrf_eq, ctxR.subRawState_prev (R4 - 1)]
    by_cases h1 : R4 = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]; unfold FrozenState.rightFree
      rw [decide_eq_true (show 2 ≤ R4 by omega), Bool.true_and, ctxR.subRawState_prev (R4 - 1), htR0]
      simp
  have hlIdx_le : m5iR_lIdx L4 lf ≤ 25 := by unfold m5iR_lIdx; split_ifs <;> omega
  have hgo := m5i_v10_refute_single hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl
    (L4 := L4) (R4 := R4) (u5 := u5)
  dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
  rw [cycShift_zero_eq C r] at hgo
  exact hgo hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5 hdeg_clean htri
    (fun _ => by
      obtain ⟨hL_init, hL_edges, hL_ext⟩ := cornerL_run_cap0 ctxL hsmallL hL4 htL0
      set has_sL := (ctxL.subColState (L4 - 1)).hasR
      set P_open := m5iR_open6Of (m5iR_lIdx L4 lf) has_sL
      have hopen_dom : poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
            has_sL (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
            (cornerL_table.poolAt (cornerL_ctrl (L4 - 1 + 1) (ctxL.subRawState (L4 - 1))))) = true := by
        have hm := m5iR_open6_dom L4 hL4 lf has_sL
        dsimp only at hm hL_ext
        have hsL_eq : (ctxL.subRawState (L4 - 1)).prev.hasR = has_sL :=
          congrArg V10ColState.hasR (ctxL.subRawState_prev (L4 - 1))
        rw [hlf_lb, hsL_eq] at hL_ext
        exact poolLeBool_dp6_trans hm hL_ext
      by_cases hne_open : P_open = []
      · let es : List RunColParams := (List.range (R4 - 1)).map fun k =>
          (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))
        let T_empty : FixPoolTable := { pools := [[]], edges := es.map fun p => (0, 0, p) }
        have hT_ok : T_empty.closedOK = true := emptyFixTable_closedOK es
        refine ⟨cornerL_table, fun k => cornerL_ctrl (k + 1) (ctxL.subRawState k), P_open,
          T_empty, fun _ => 0, cornerL_closedOK, hT_ok, hL_init, hL_edges,
          hopen_dom, fun h => absurd hne_open h, fun k hk => ?_, ?_⟩
        · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, rfl⟩
        · unfold closeJuncPoolNonNeg poolCloseRightAnchor13NonNeg
          simp [T_empty, FixPoolTable.poolAt, poolExtractRunToFrontier, paretoMap]
      · have hsA : decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1) = true →
            has_sL = true := by
          intro h; simp only [decide_eq_true_eq] at h
          obtain ⟨s, hs, _⟩ := h; unfold subRightSlot at hs
          split_ifs at hs with h1 h2; simpa [subEffCol, has_sL] using h2
        have hrA : decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1) = true →
            (ctxR.subColState 0).hasL = true := by
          intro h; simp only [decide_eq_true_eq] at h
          obtain ⟨u, hu, _⟩ := h; unfold subLeftSlot at hu
          split_ifs at hu with h1 h2; simpa [subEffCol] using h2
        have hbr := m5iR_bridge_dom (l4 := L4) (lf := lf) (has_sL := has_sL)
          (st1 := ctxR.subColState 0) (ctxR.sub_colState_ne_st3 hsmallR 0)
          (adjL := decide (dist u5 (ivQ C r L4) = 1)) (adjR := decide (dist u5 (ivQ C r (L4 + 1)) = 1))
          (sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1))
          (rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1))
          (deg6 := false) hsA hrA (fun h => by cases h) hne_open
        have htotR_all : ∀ k < R4, (ctxR.subRawState k).total = 0 := fun k hk => by
          have := ctxR.subRawState_total_mono hsmallR (show k ≤ R4 - 1 by omega) (by omega); omega
        have hltR_all : ∀ k < R4, m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1) (ctxR.subRawState k) < m5iR_N := by
          intro k hk; induction k with
          | zero => exact hbr.1
          | succ m ih =>
            have hinv := subRawState_cap0_inv ctxR hsmallR (by omega : m < R4) (htotR_all m (by omega))
            have hz : (ctxR.subRawState m).rClosed = 0 ∧ (ctxR.subRawState m).rTele = 0 ∧
                (ctxR.subRawState m).has60 = false ∧ (ctxR.subRawState m).age = 0 ∧
                (ctxR.subRawState m).atR.val = 0 :=
              ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
            have htr := subNormState_transition ctxR hsmallR (cap := 0) (n := m) hk
              (Nat.le_of_eq (htotR_all (m + 1) hk))
            rw [subNormState_cap0_eq ctxR (htotR_all m (by omega)), subNormState_cap0_eq ctxR (htotR_all (m + 1) hk)] at htr
            exact (m5iR_step_mem (ih (by omega)) hlIdx_le (by omega) (ctxR.sub_colState_ne_st3 hsmallR (m + 1)) hz htr).1
        have hinvR_end := subRawState_cap0_inv ctxR hsmallR (by omega : R4 - 1 < R4) htR0
        have hzR_end : (ctxR.subRawState (R4 - 1)).rClosed = 0 ∧ (ctxR.subRawState (R4 - 1)).rTele = 0 ∧
            (ctxR.subRawState (R4 - 1)).has60 = false ∧ (ctxR.subRawState (R4 - 1)).age = 0 ∧
            (ctxR.subRawState (R4 - 1)).atR.val = 0 :=
          ⟨hinvR_end.1, hinvR_end.2.1, hinvR_end.2.2.1, hinvR_end.2.2.2.1, by simp [hinvR_end.2.2.2.2]⟩
        have hltR_end : m5iR_ctrl (m5iR_lIdx L4 lf) R4 (ctxR.subRawState (R4 - 1)) < m5iR_N := by
          have := hltR_all (R4 - 1) (by omega); rwa [show R4 - 1 + 1 = R4 by omega] at this
        refine ⟨cornerL_table, fun k => cornerL_ctrl (k + 1) (ctxL.subRawState k), P_open,
          m5iR_table, fun k => m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1) (ctxR.subRawState k),
          cornerL_closedOK, m5iR_closedOK, hL_init, hL_edges, hopen_dom, fun _ => hbr.2.2, fun k hk => ?_, ?_⟩
        · have hinv := subRawState_cap0_inv ctxR hsmallR (by omega : k < R4) (htotR_all k (by omega))
          have hz : (ctxR.subRawState k).rClosed = 0 ∧ (ctxR.subRawState k).rTele = 0 ∧
              (ctxR.subRawState k).has60 = false ∧ (ctxR.subRawState k).age = 0 ∧
              (ctxR.subRawState k).atR.val = 0 :=
            ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
          have htr := subNormState_transition ctxR hsmallR (cap := 0) (n := k) (by omega)
            (Nat.le_of_eq (htotR_all (k + 1) (by omega)))
          rw [subNormState_cap0_eq ctxR (htotR_all k (by omega)), subNormState_cap0_eq ctxR (htotR_all (k + 1) (by omega))] at htr
          exact (m5iR_step_mem (hltR_all k (by omega)) hlIdx_le (by omega) (ctxR.sub_colState_ne_st3 hsmallR (k + 1)) hz htr).2.2
        · dsimp only; rw [show R4 - 1 + 1 = R4 by omega]
          exact m5iR_close hltR_end hL4 hR4 hzR_end hrf_st2 hmiss)
    (fun hdeg6 _ _ _ => by
      -- Hex case (`deg(u5) = 6`): pinned right flank on `ctxL` and pinned left flank on `ctxR`.
      obtain ⟨_, _, sL, rR, _, hsL_up, hrR_up, _, hsL_u, hrR_u, _⟩ :=
        m5i_u5_deg6_flanks_small_sides ctxL.hT hL4 d.hlen d.htriL d.htriR d.hnbs
          ⟨d.hne.1, d.hne.2.2.1, d.hne.2.2.2.1, d.hne.2.2.2.2⟩ hdeg6
      have hsL_U : sL ∈ ctxL.U ⟨L4 - 1, by omega⟩ := by
        rw [hM5.2.2.1 ⟨L4 - 1, by omega⟩]
        simp only [show L4 - 1 + 1 = L4 by omega, lt_self_iff_false, ↓reduceIte]
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h, dist_self] at hsL_u; exact zero_ne_one hsL_u, hsL_up⟩
      have hrR_U : rR ∈ ctxR.U ⟨0, by omega⟩ := by
        rw [hM5.2.2.2.2 ⟨0, by omega⟩]; simp only [↓reduceIte]
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h, dist_self] at hrR_u; exact zero_ne_one hrR_u, hrR_up⟩
      have hhasR_L : (subEffCol ctxL false true (L4 - 1)).hasR = true := by
        have hposL : 0 < (ctxL.U ⟨L4 - 1, by omega⟩).card := Finset.card_pos.mpr ⟨sL, hsL_U⟩
        have hle2L := ctxL.sub_col_card_le_two hsmallL ⟨L4 - 1, by omega⟩
        cases hst : ctxL.subColState (L4 - 1) with
        | st0 => have := (ctxL.sub_colState_st0_iff (by omega : L4 - 1 < L4)).mp hst; omega
        | st1R => unfold subEffCol; simp [hst, V10ColState.hasR]
        | st1X => unfold subEffCol; simp [hst, show L4 - 1 + 1 = L4 by omega, V10ColState.hasR]
        | st2 => unfold subEffCol; simp [hst, V10ColState.hasR]
        | st3 => exact absurd hst (ctxL.sub_colState_ne_st3 hsmallL (L4 - 1))
        | st1L =>
          exfalso
          have h1l' := (ctxL.sub_colState_st1L_iff (by omega : L4 - 1 < L4)).mp hst
          have hsL_eq : sL = mergedApex C r (L4 - 1) := by
            have := Finset.card_le_one.mp h1l'.1.le _ hsL_U _ h1l'.2.2
            simpa only [Nat.zero_add] using this
          have hcl : CleanAt C r (L4 - 1) :=
            ⟨by simpa only [show L4 - 1 + 1 = L4 by omega] using hdeg_clean L4 (by omega) (by omega) (by omega),
             by simpa only [show L4 - 1 + 1 = L4 by omega] using d.htriL, htri (L4 - 1) (by omega)⟩
          have hm : MergedAt C r (L4 - 1) := by
            simpa only [Nat.zero_add] using ctxL.sub_merged_of_mem_U (by omega : L4 - 1 < L4) (Or.inl rfl) h1l'.2.2
          have hsep := m5_last_merged_sep ctxL.hT d hL4 hcl hm
          rw [← hsL_eq] at hsep; linarith
      have hhasL_R : (subEffCol ctxR true false 0).hasL = true := by
        have hposR : 0 < (ctxR.U ⟨0, by omega⟩).card := Finset.card_pos.mpr ⟨rR, hrR_U⟩
        cases hst : ctxR.subColState 0 with
        | st0 => have := (ctxR.sub_colState_st0_iff (by omega : 0 < R4)).mp hst; omega
        | st1L => unfold subEffCol; simp [hst, V10ColState.hasL]
        | st1X => unfold subEffCol; simp [hst, V10ColState.hasL]
        | st2 => unfold subEffCol; simp [hst, V10ColState.hasL]
        | st3 => exact absurd hst (ctxR.sub_colState_ne_st3 hsmallR 0)
        | st1R =>
          exfalso
          have h1r' := (ctxR.sub_colState_st1R_iff (by omega : 0 < R4)).mp hst
          have hrR_eq : rR = mergedApex C r (L4 + 1) := by
            have := Finset.card_le_one.mp h1r'.1.le _ hrR_U _ h1r'.2.2.2
            simpa only [Nat.add_zero] using this
          have hcl : CleanAt C r (L4 + 1) :=
            ⟨hdeg_clean (L4 + 2) (by omega) (by omega) (by omega), htri (L4 + 2) (by omega), d.htriR⟩
          have hm : MergedAt C r (L4 + 1) := by
            simpa only [Nat.add_zero] using ctxR.sub_merged_of_mem_U (by omega : 0 < R4) (Or.inr rfl) h1r'.2.2.2
          have hang := (cleanAt_conc_le_600_of_merged hcl hm.1 hm.2).2
          rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
          have hsep := m5_merged_right_sep ctxR.hT d (j := L4 + 1) le_rfl (by omega) d.htriR hang
          rw [← hrR_eq] at hsep; linarith
      set P_open := m5iR_open6Of (m5iR_lIdx L4 lf) true
      have hne_open : P_open ≠ [] := by
        have h : ∀ lIdx < 26, m5iR_open6Of lIdx true ≠ [] := by decide
        exact h (m5iR_lIdx L4 lf) (by omega)
      -- Right side (`subEffRawState ctxR true`):
      have hcR0_ne3 : subEffCol ctxR true false 0 ≠ .st3 := by
        unfold subEffCol; dsimp only; have := ctxR.sub_colState_ne_st3 hsmallR 0
        split_ifs <;> first | decide | exact this
      have hbr := m5iR_bridge_dom (l4 := L4) (lf := lf) (has_sL := true)
        (st1 := subEffCol ctxR true false 0) hcR0_ne3
        (adjL := true) (adjR := true) (sAdj := true) (rAdj := true) (deg6 := true)
        (fun _ => rfl) (fun _ => hhasL_R) (fun _ => ⟨rfl, hhasL_R, rfl, rfl, rfl, rfl⟩) hne_open
      have hR_init0 := sub_pinL_init_eq ctxR hsmallR
      have hR_inv : ∀ k < R4,
          m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1) (subEffRawState ctxR true k) < m5iR_N ∧
          ((subEffRawState ctxR true k).rClosed = 0 ∧ (subEffRawState ctxR true k).rTele = 0 ∧
           (subEffRawState ctxR true k).has60 = false ∧ (subEffRawState ctxR true k).age = 0 ∧
           (subEffRawState ctxR true k).atR.val = 0) := by
        intro k hk; induction k with
        | zero => rw [hR_init0]; exact ⟨hbr.1, hbr.2.1⟩
        | succ m ih =>
          obtain ⟨hlt_m, hz_m⟩ := ih (by omega)
          have htr := sub_pinL_transition_cap0 ctxR hsmallR (k := m) hk htR0
          have hst := m5iR_step_mem hlt_m hlIdx_le (by omega) (ctxR.sub_colState_ne_st3 hsmallR (m + 1)) hz_m htr
          exact ⟨hst.1, hst.2.1⟩
      have hR_edges : ∀ k < R4 - 1,
          (m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1) (subEffRawState ctxR true k),
           m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1 + 1) (subEffRawState ctxR true (k + 1)),
           (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ m5iR_table.edges := by
        intro k hk
        obtain ⟨hlt_k, hz_k⟩ := hR_inv k (by omega)
        have htr := sub_pinL_transition_cap0 ctxR hsmallR (k := k) (by omega) htR0
        exact (m5iR_step_mem hlt_k hlIdx_le (by omega) (ctxR.sub_colState_ne_st3 hsmallR (k + 1)) hz_k htr).2.2
      have hrf_eff : rf = decide ((subEffRawState ctxR true (R4 - 1)).prev = .st2) := by
        rw [hrf_st2]; apply decide_eq_decide.mpr
        cases hR : R4 - 1 with
        | zero =>
          cases hc : ctxR.subColState 0 <;> simp [subEffRawState, subEffCol, hc, ctxR.subRawState_prev 0]
        | succ m => cases m <;> rfl
      have hR_close : closeJuncPoolNonNeg (.std (poolExtractRunToFrontier (decide (2 ≤ R4))
          (subEffRawState ctxR true (R4 - 1)).prevPrev.hasR (subEffRawState ctxR true (R4 - 1)).prev.hasR
          (subEffRawState ctxR true (R4 - 1)).prev.hasL (subEffRawState ctxR true (R4 - 1)).merged false false 0
          (m5iR_table.poolAt (m5iR_ctrl (m5iR_lIdx L4 lf) (R4 - 1 + 1) (subEffRawState ctxR true (R4 - 1)))))) true 0 = true := by
        obtain ⟨hlt_e, hz_e⟩ := hR_inv (R4 - 1) (by omega)
        rw [show R4 - 1 + 1 = R4 by omega] at hlt_e ⊢
        exact m5iR_close hlt_e hL4 hR4 hz_e hrf_eff hmiss
      -- Left side (`subEffCol ctxL false true`): split `L4 = 1` vs `2 ≤ L4`
      by_cases hL1 : L4 = 1
      · have hcL0_ne1L : subEffCol ctxL false true 0 ≠ .st1L := by
          cases hc : ctxL.subColState 0 <;>
            first | exact absurd hc (sub_colState_zero_ne_st1L ctxL hL4) | simp [subEffCol, hc, hL1]
        have hcL0_ne3 : subEffCol ctxL false true 0 ≠ .st3 := by
          cases hc : ctxL.subColState 0 <;>
            first | exact absurd hc (ctxL.sub_colState_ne_st3 hsmallL 0) | simp [subEffCol, hc, hL1]
        have hinitL := cornerL_init_dom (subEffCol ctxL false true 0) hcL0_ne1L hcL0_ne3
        have hlb_eq : (!(frozenInit (subEffCol ctxL false true 0)).leftBusy) = lf := by
          rw [hlf_eq]; simp only [hL1, ↓reduceIte]
          cases hc : ctxL.subColState 0 <;> simp [frozenInit, subEffCol, hc, hL1]
        have hexL := cornerL_extract_open6 hinitL.1 le_rfl hinitL.2.1
        have hm := m5iR_open6_dom L4 hL4 lf true
        have hopen_dom : poolLeBool DP6.leBool P_open
            (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
              (subEffCol ctxL false true (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
              (ctxL.subRawState (L4 - 1)).merged
              (cornerL_table.poolAt (cornerL_ctrl 1 (frozenInit (subEffCol ctxL false true 0))))) = true := by
          dsimp only at hm hexL
          have h1 : (subEffCol ctxL false true 0).hasL = (ctxL.subRawState 0).prev.hasL := by
            rw [ctxL.subRawState_prev 0]; cases hc : ctxL.subColState 0 <;> simp [subEffCol, hc, hL1, V10ColState.hasL]
          have h2 : L4 - 1 = 0 := by omega
          have hhasR_0 : (subEffCol ctxL false true 0).hasR = true := by rwa [h2] at hhasR_L
          have hprev_eq : (frozenInit (subEffCol ctxL false true 0)).prev = subEffCol ctxL false true 0 := rfl
          have hpp_eq : (frozenInit (subEffCol ctxL false true 0)).prevPrev.hasR = (ctxL.subRawState 0).prevPrev.hasR := rfl
          have hmrg_eq : (frozenInit (subEffCol ctxL false true 0)).merged = (ctxL.subRawState 0).merged := rfl
          rw [hlb_eq, hprev_eq, hhasR_0, h1, hpp_eq, hmrg_eq] at hexL
          rw [hL1] at hm
          have hdom' := poolLeBool_dp6_trans hm hexL
          dsimp only [P_open]
          rw [show m5iR_lIdx L4 lf = m5iR_lIdx 1 lf by rw [hL1],
            show decide (2 ≤ L4) = decide (2 ≤ 1) by rw [hL1], h2, hhasR_0]
          exact hdom'
        refine ⟨cornerL_table, fun _ => cornerL_ctrl 1 (frozenInit (subEffCol ctxL false true 0)),
          P_open, m5iR_table, fun k => m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1) (subEffRawState ctxR true k),
          cornerL_closedOK, m5iR_closedOK, hinitL.2.2, fun k hk => by omega, hopen_dom,
          fun _ => by
            dsimp only [P_open]; rw [hR_init0]
            have hb' := hbr.2.2; simp only [hhasL_R, ↓reduceIte] at hb'; exact hb',
          hR_edges, hR_close⟩
      · have hL2 : 2 ≤ L4 := by omega
        obtain ⟨hL_init, hL_edges, _⟩ := cornerL_run_cap0 ctxL hsmallL hL4 htL0
        have htotL_all : ∀ k < L4, (ctxL.subRawState k).total = 0 := fun k hk => by
          have := ctxL.subRawState_total_mono hsmallL (show k ≤ L4 - 1 by omega) (by omega); omega
        have hltL_pre : ∀ k < L4 - 1, cornerL_ctrl (k + 1) (ctxL.subRawState k) < cornerL_N := by
          intro k hk; induction k with
          | zero => exact (cornerL_init_dom (ctxL.subColState 0) (sub_colState_zero_ne_st1L ctxL hL4) (ctxL.sub_colState_ne_st3 hsmallL 0)).1
          | succ m ih =>
            have hinv := subRawState_cap0_inv ctxL hsmallL (by omega : m < L4) (htotL_all m (by omega))
            have hz : (ctxL.subRawState m).rClosed = 0 ∧ (ctxL.subRawState m).rTele = 0 ∧
                (ctxL.subRawState m).has60 = false ∧ (ctxL.subRawState m).age = 0 ∧ (ctxL.subRawState m).atR.val = 0 :=
              ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
            have htr := subNormState_transition ctxL hsmallL (cap := 0) (n := m) (by omega)
              (Nat.le_of_eq (htotL_all (m + 1) (by omega)))
            rw [subNormState_cap0_eq ctxL (htotL_all m (by omega)), subNormState_cap0_eq ctxL (htotL_all (m + 1) (by omega))] at htr
            exact (cornerL_step_mem (ih (by omega)) (by omega) (ctxL.sub_colState_ne_st3 hsmallL (m + 1)) hz htr).1
        have hpin := sub_pinR_last_transition ctxL hsmallL hL2 htL0
        set cLast := subEffCol ctxL false true (L4 - 1)
        set sLast := frozenNormalize 0 (frozenAdvance (ctxL.subRawState (L4 - 2)) L4 cLast (ctxL.subRawBranch (L4 - 2)))
        have hcLast_ne3 : cLast ≠ .st3 := by
          dsimp only [cLast]
          cases hc : ctxL.subColState (L4 - 1) <;>
            first | exact absurd hc (ctxL.sub_colState_ne_st3 hsmallL (L4 - 1)) | simp [subEffCol, hc, show L4 - 1 + 1 = L4 by omega]
        have hinv_m2 := subRawState_cap0_inv ctxL hsmallL (by omega : L4 - 2 < L4) (htotL_all (L4 - 2) (by omega))
        have hz_m2 : (ctxL.subRawState (L4 - 2)).rClosed = 0 ∧ (ctxL.subRawState (L4 - 2)).rTele = 0 ∧
            (ctxL.subRawState (L4 - 2)).has60 = false ∧ (ctxL.subRawState (L4 - 2)).age = 0 ∧
            (ctxL.subRawState (L4 - 2)).atR.val = 0 :=
          ⟨hinv_m2.1, hinv_m2.2.1, hinv_m2.2.2.1, hinv_m2.2.2.2.1, by simp [hinv_m2.2.2.2.2]⟩
        have hlast_st := cornerL_step_mem (hltL_pre (L4 - 2) (by omega)) (by omega) hcLast_ne3 hz_m2
          (by simpa only [show L4 - 2 + 1 + 1 = L4 by omega] using hpin.1)
        rw [show L4 - 2 + 1 + 1 = L4 by omega] at hlast_st
        have hexL := cornerL_extract_open6 hlast_st.1 hL4 hlast_st.2.1
        have hhasL_eq : sLast.prev.hasL = (ctxL.subRawState (L4 - 1)).prev.hasL := by
          rw [hpin.2.2.1, ctxL.subRawState_prev (L4 - 1)]
          dsimp only [cLast]; cases hc : ctxL.subColState (L4 - 1) <;>
            simp [subEffCol, hc, show L4 - 1 + 1 = L4 by omega, V10ColState.hasL]
        have hopen_dom : poolLeBool DP6.leBool P_open
            (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
              cLast.hasR (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
              (cornerL_table.poolAt (cornerL_ctrl L4 sLast))) = true := by
          have hm := m5iR_open6_dom L4 hL4 lf true
          dsimp only at hm hexL
          rw [hhasL_eq, hpin.2.2.2.2.1, hlf_lb, hpin.2.2.1, hhasR_L, hpin.2.1, hpin.2.2.2.1] at hexL
          have hdom' := poolLeBool_dp6_trans hm hexL
          dsimp only [P_open]
          rw [hhasR_L]
          exact hdom'
        have hcL0_eq : subEffCol ctxL false true 0 = ctxL.subColState 0 := by
          unfold subEffCol; simp [show 0 + 1 ≠ L4 by omega]
        let ctrlL : ℕ → ℕ := fun k => if k < L4 - 1 then cornerL_ctrl (k + 1) (ctxL.subRawState k) else cornerL_ctrl L4 sLast
        refine ⟨cornerL_table, ctrlL, P_open, m5iR_table,
          fun k => m5iR_ctrl (m5iR_lIdx L4 lf) (k + 1) (subEffRawState ctxR true k),
          cornerL_closedOK, m5iR_closedOK,
          by
            have h0 : ctrlL 0 = cornerL_ctrl (0 + 1) (ctxL.subRawState 0) := by
              simp only [ctrlL, show 0 < L4 - 1 by omega, ↓reduceIte]
            rw [h0, hcL0_eq, show (initStartPool 0 true).2 = false from rfl]; exact hL_init,
          fun k hk => ?_,
          by
            have he : ctrlL (L4 - 1) = cornerL_ctrl L4 sLast := by
              simp only [ctrlL, lt_self_iff_false, ↓reduceIte]
            rw [he]; exact hopen_dom,
          fun _ => by
            dsimp only [P_open]; rw [hR_init0]
            have hb' := hbr.2.2; simp only [hhasL_R, ↓reduceIte] at hb'; exact hb',
          hR_edges, hR_close⟩
        by_cases hk2 : k + 1 < L4 - 1
        · have hc_eq : subEffCol ctxL false true (k + 1) = ctxL.subColState (k + 1) := by
            unfold subEffCol; simp [show k + 1 + 1 ≠ L4 by omega]
          simpa only [ctrlL, hk, hk2, hc_eq, ↓reduceIte] using hL_edges k hk
        · have hk_eq : k = L4 - 2 := by omega
          subst hk_eq
          have hc1 : ctrlL (L4 - 2) = cornerL_ctrl (L4 - 2 + 1) (ctxL.subRawState (L4 - 2)) := by
            simp only [ctrlL, show L4 - 2 < L4 - 1 by omega, ↓reduceIte]
          have hc2 : ctrlL (L4 - 2 + 1) = cornerL_ctrl L4 sLast := by
            simp only [ctrlL, show ¬ L4 - 2 + 1 < L4 - 1 by omega, ↓reduceIte]
          rw [hc1, hc2, show L4 - 2 + 1 = L4 - 1 by omega]
          rw [show L4 - 2 + 1 = L4 - 1 by omega] at hlast_st
          exact hlast_st.2.2)

/-- Refutation of `SingleIntervalRefuted.mnti` (all `L4 ≥ 0, R4 ≥ 0`, `forbid_33` and `only_33`). -/
private theorem refute_mnti {is33 lf rf : Bool} {L4 R4 : ℕ} {wA wB : Plane}
    (hfam : IntervalNodeFamily C r .mnti) (hD : intLen C r = L4 + R4 + 3)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (d : MntiCornerData C r L4 wA wB) (h33 : is33 = true ↔ IsOnly33 C r L4 wA wB)
    (hsub : MntiH2Matches C r lf rf L4 R4 wA wB)
    (hmiss : mntiCanon is33 lf rf L4 R4 = none) : False := by
  have hd := ddeg_pos
  have hge := family_intTEff_ge_cleanConc hfam
  have hTlo : 0 ≤ intTEff C r := by
    have := cleanConc_nonneg C r; simp only [FamilyTag.baseW] at hge; push_cast at hge; linarith
  have hT_hi : intTEff C r ≤ ((1500 : ℤ) : ℝ) * ddeg := by push_cast at hT ⊢; linarith
  have hT_56 : intTEff C r ≤ 5 * Real.pi / 6 := intTEff_le_five_pi_div_six hT
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r → (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | mnti _ _ _ _ hdeg4 _ =>
      intro j hj1 hj2; have h4 := hdeg4 ⟨j - 1, by omega⟩
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r, j ≠ L4 + 1 → isTriEdge M.X C (intVert C r j) := by
    cases hfam with
    | mnti _ e _ _ _ hnt =>
      intro j hj hjne
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact absurd (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)) d.hnt
      have hne' : (⟨j, hj⟩ : Fin (intLen C r)) ≠ e := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact hnt.2 ⟨j, hj⟩ hne'
  have htriF : isTriEdge M.X C (deg3Idx C r) := by
    simpa only [← intVert_zero] using htri 0 (by omega) (by omega)
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
    rw [intLastEdge_eq]; exact htri (intLen C r - 1) (by omega) (by omega)
  have hflags : IntervalFlags C r false true true :=
    ⟨⟨(fun h => by cases h), (fun h => by omega)⟩,
     ⟨(fun _ => htriF), (fun _ => rfl)⟩,
     ⟨(fun _ => htriLast), (fun _ => rfl)⟩⟩
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega) hTlo hT_hi hflags
  have hcleanL : ∀ j < L4, CleanAt C r j := fun j hj =>
    ⟨hdeg_clean (j + 1) (by omega) (by omega), htri (j + 1) (by omega) (by omega), htri j (by omega) (by omega)⟩
  have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + 1 + j) := fun j hj1 hj2 =>
    ⟨hdeg_clean (L4 + 1 + j + 1) (by omega) (by omega),
     htri (L4 + 1 + j + 1) (by omega) (by omega), htri (L4 + 1 + j) (by omega) (by omega)⟩
  have hsum_le := mnti_subConc_sum_le hT_56 hD htriF htriLast d hcleanL hcleanR
  have hlf0 : L4 = 0 → lf = false := hsub.1
  have hlf1 : L4 = 1 → lf = false := fun h1 => by
    obtain ⟨_, _, _, hlf⟩ := hsub.2.1 (by omega); simp [h1] at hlf; exact hlf
  let P_open : Bool → List DP6 := fun has_sL => mntiR_open6Of (mntiR_lIdx is33 L4 lf) has_sL
  have hgo := mnti_v10_refute_single hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h) rfl rfl
    (L4 := L4) (R4 := R4) (wA := wA) (wB := wB)
  dsimp only [singleRule, singleGeom, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hgo
  rw [cycShift_zero_eq C r] at hgo
  exact hgo hD d is33 h33 hdeg_clean htri P_open
    (fun hL0 => by
      dsimp only [P_open]
      rw [hL0, hlf0 hL0, show (initStartPool 0 true).2 = false from rfl, poolFrontierToOpen6L0_init_eq]
      exact poolLeBool_dp6_trans (mntiR_open6_dom_L0 is33) cornerL_open6_L0_dom)
    (fun hL1 => by
      obtain ⟨ctxL, hMntiL, htL0, hlf_eq⟩ := hsub.2.1 hL1
      have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by
        have heqL : ctxL.subConc 0 (L4 + 1) = (SubStripCtx.ofMntiLeft hT_56 hL1 d hcleanL).subConc 0 (L4 + 1) := by
          unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
          simp only [hMntiL.1 j]; rfl
        have hnnR : 0 ≤ if hR : 1 ≤ R4 then (SubStripCtx.ofMntiRight hT_56 hR hD d hcleanR).subConc 0 (R4 + 1) else 0 := by
          split_ifs with hR; exact subStrip_subConc_nonneg _; exact le_rfl
        simp only [hL1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith
      obtain ⟨hL_init, hL_edges, hL_ext⟩ := cornerL_run_cap0 ctxL hsmallL hL1 htL0
      have hlf_m : lf = (decide (2 ≤ L4) && !(ctxL.subRawState (L4 - 1)).leftBusy) := by
        rw [hlf_eq]; by_cases h2 : 2 ≤ L4
        · simp only [h2, decide_true, Bool.true_and]; unfold FrozenState.leftFree
          rw [decide_eq_true h2, Bool.true_and]
        · simp [h2]
      refine ⟨ctxL, cornerL_table, fun k => cornerL_ctrl (k + 1) (ctxL.subRawState k),
        hsmallL, hMntiL, cornerL_closedOK, hL_init, hL_edges, ?_⟩
      have hm := mntiR_open6_dom_ge1 is33 L4 hL1 (!(ctxL.subRawState (L4 - 1)).leftBusy) (ctxL.subColState (L4 - 1)).hasR
      dsimp only [P_open] at hm hL_ext ⊢
      have hsL_eq : (ctxL.subRawState (L4 - 1)).prev.hasR = (ctxL.subColState (L4 - 1)).hasR :=
        congrArg V10ColState.hasR (ctxL.subRawState_prev (L4 - 1))
      rw [hsL_eq] at hL_ext
      rw [← hlf_m] at hm
      exact poolLeBool_dp6_trans hm hL_ext)
    (fun lowA lowB h33m hn33m => by
      set aw := decide (dist wA wB = 1)
      set aqL := decide (dist wA (ivQ C r L4) = 1)
      set aqR := decide (dist wB (ivQ C r (L4 + 2)) = 1)
      set lIdx := mntiR_lIdx is33 L4 lf
      set P_mid := mntiR_midNt.get (mntiR_midSlot lIdx aw lowA)
      refine ⟨P_mid, ?_, ?_, ?_⟩
      · intro has_sL sa hz_sL hsa hne_open
        exact mntiR_phaseA_dom hz_sL hsa (fun h => ⟨(h33m h).1, (h33m h).2.2.1⟩) hne_open
      · intro hR0 hne_mid
        have hrf0 : rf = false := hsub.2.2.1 hR0
        exact mntiR_close_R0 hlf0 hlf1 (fun h => ⟨(h33m h).1, (h33m h).2.1, (h33m h).2.2.2⟩) hn33m
          (by rw [← hrf0, ← hR0]; exact hmiss) hne_mid
      · intro hR1
        obtain ⟨ctxR, hMntiR, htR0, hrf_eq⟩ := hsub.2.2.2 hR1
        have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by
          have heqR : ctxR.subConc 0 (R4 + 1) = (SubStripCtx.ofMntiRight hT_56 hR1 hD d hcleanR).subConc 0 (R4 + 1) := by
            unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
            simp only [hMntiR.1 j]; rfl
          have hnnL : 0 ≤ if hL : 1 ≤ L4 then (SubStripCtx.ofMntiLeft hT_56 hL d hcleanL).subConc 0 (L4 + 1) else 0 := by
            split_ifs with hL; exact subStrip_subConc_nonneg _; exact le_rfl
          simp only [hR1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith
        by_cases hne_mid : P_mid = []
        · let es : List RunColParams := (List.range (R4 - 1)).map fun k =>
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))
          let T_empty : FixPoolTable := { pools := [[]], edges := es.map fun p => (0, 0, p) }
          have hT_ok : T_empty.closedOK = true := emptyFixTable_closedOK es
          refine ⟨ctxR, T_empty, fun _ => 0, hsmallR, hMntiR, hT_ok,
            fun h => absurd hne_mid h,
            fun k hk => List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, rfl⟩, ?_⟩
          unfold closeJuncPoolNonNeg poolCloseRightAnchor13NonNeg
          simp [T_empty, FixPoolTable.poolAt, poolExtractRunToFrontier, paretoMap]
        · have hra : decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1) = true →
              (ctxR.subColState 0).hasL = true := by
            intro h; simp only [decide_eq_true_eq] at h
            obtain ⟨u, hu, _⟩ := h; unfold subLeftSlot at hu
            split_ifs at hu with h1 h2; simpa [subEffCol] using h2
          have hpb := mntiR_phaseB_dom (is33 := is33) (lf := lf) (aw := aw) (aqR := aqR)
            (ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1))
            (lowA := lowA) (lowB := lowB) (l4 := L4) (st1 := ctxR.subColState 0)
            (ctxR.sub_colState_ne_st3 hsmallR 0) hra
            (fun h => ⟨(h33m h).1, (h33m h).2.1, (h33m h).2.2.2⟩) hn33m hne_mid
          have hlIdx_le : lIdx ≤ 40 := by unfold lIdx mntiR_lIdx; cases is33 <;> split_ifs <;> omega
          have htotR_all : ∀ k < R4, (ctxR.subRawState k).total = 0 := fun k hk => by
            have := ctxR.subRawState_total_mono hsmallR (show k ≤ R4 - 1 by omega) (by omega); omega
          have hltR_all : ∀ k < R4, mntiR_ctrl lIdx (k + 1) (ctxR.subRawState k) < mntiR_N := by
            intro k hk; induction k with
            | zero => exact hpb.1
            | succ m ih =>
              have hinv := subRawState_cap0_inv ctxR hsmallR (by omega : m < R4) (htotR_all m (by omega))
              have hz : (ctxR.subRawState m).rClosed = 0 ∧ (ctxR.subRawState m).rTele = 0 ∧
                  (ctxR.subRawState m).has60 = false ∧ (ctxR.subRawState m).age = 0 ∧
                  (ctxR.subRawState m).atR.val = 0 :=
                ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
              have htr := subNormState_transition ctxR hsmallR (cap := 0) (n := m) hk
                (Nat.le_of_eq (htotR_all (m + 1) hk))
              rw [subNormState_cap0_eq ctxR (htotR_all m (by omega)), subNormState_cap0_eq ctxR (htotR_all (m + 1) hk)] at htr
              exact (mntiR_step_mem (ih (by omega)) hlIdx_le (by omega) (ctxR.sub_colState_ne_st3 hsmallR (m + 1)) hz htr).1
          have hinvR_end := subRawState_cap0_inv ctxR hsmallR (by omega : R4 - 1 < R4) htR0
          have hzR_end : (ctxR.subRawState (R4 - 1)).rClosed = 0 ∧ (ctxR.subRawState (R4 - 1)).rTele = 0 ∧
              (ctxR.subRawState (R4 - 1)).has60 = false ∧ (ctxR.subRawState (R4 - 1)).age = 0 ∧
              (ctxR.subRawState (R4 - 1)).atR.val = 0 :=
            ⟨hinvR_end.1, hinvR_end.2.1, hinvR_end.2.2.1, hinvR_end.2.2.2.1, by simp [hinvR_end.2.2.2.2]⟩
          have hltR_end : mntiR_ctrl lIdx R4 (ctxR.subRawState (R4 - 1)) < mntiR_N := by
            have := hltR_all (R4 - 1) (by omega); rwa [show R4 - 1 + 1 = R4 by omega] at this
          have hrf_st2 : rf = (decide (2 ≤ R4) && decide ((ctxR.subRawState (R4 - 1)).prev = .st2)) := by
            rw [hrf_eq, ctxR.subRawState_prev (R4 - 1)]
            by_cases h2 : 2 ≤ R4
            · simp only [h2, decide_true, Bool.true_and]; unfold FrozenState.rightFree
              rw [decide_eq_true h2, Bool.true_and, ctxR.subRawState_prev (R4 - 1), htR0]; simp
            · simp [h2]
          refine ⟨ctxR, mntiR_table, fun k => mntiR_ctrl lIdx (k + 1) (ctxR.subRawState k),
            hsmallR, hMntiR, mntiR_closedOK, fun _ => hpb.2.2, fun k hk => ?_, ?_⟩
          · have hinv := subRawState_cap0_inv ctxR hsmallR (by omega : k < R4) (htotR_all k (by omega))
            have hz : (ctxR.subRawState k).rClosed = 0 ∧ (ctxR.subRawState k).rTele = 0 ∧
                (ctxR.subRawState k).has60 = false ∧ (ctxR.subRawState k).age = 0 ∧
                (ctxR.subRawState k).atR.val = 0 :=
              ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩
            have htr := subNormState_transition ctxR hsmallR (cap := 0) (n := k) (by omega)
              (Nat.le_of_eq (htotR_all (k + 1) (by omega)))
            rw [subNormState_cap0_eq ctxR (htotR_all k (by omega)), subNormState_cap0_eq ctxR (htotR_all (k + 1) (by omega))] at htr
            exact (mntiR_step_mem (hltR_all k (by omega)) hlIdx_le (by omega) (ctxR.sub_colState_ne_st3 hsmallR (k + 1)) hz htr).2.2
          · dsimp only; rw [show R4 - 1 + 1 = R4 by omega]
            exact mntiR_close_ge1 hltR_end hR1 hlf0 hlf1 hzR_end hrf_st2 hmiss)

end InteriorCornerRefutations

/-! ## Section 6: Unconditional V10 Outer-Boundary Classification Master Theorems -/

section MasterTheorems

variable {M : MinimalCounterexample19_72}

/-- **No single-interval uncovered hole or infinite tail exists on any minimal counterexample.** -/
theorem not_singleIntervalRefutedStrict (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ¬ SingleIntervalRefutedStrict C r := by
  intro ⟨href, hno2b⟩
  cases href with
  | clean_h0 hS hD hT hno3 htot hmiss =>
    exact refute_clean_h0 hS hD hT hno3 htot hmiss
  | clean_h1 cls hS hD hT hno3 htot hcls _ hmiss =>
    exact refute_clean_h1 hS hD hT hno3 htot hcls hmiss
  | ch2A cls hS hD hT hno3 htot hcls hmiss =>
    exact refute_ch2A hS hD hT hno3 htot hcls hmiss (hno2b hS hD hno3)
  | ch2B lf rf Lm Rm hS hD hT hcol3 hfirst hch2b hmiss =>
    exact refute_ch2B hS hD hT hcol3 hfirst hch2b hmiss
  | endH2 k fl n hfam hD hT hflags hsub hmiss =>
    exact refute_endH2 hfam hD hT hflags hsub hmiss
  | endH3 k cls n hfam hD hTlo hThi hflags hsub hmissSet hmissCls =>
    exact refute_endH3 hfam hD hTlo hThi hflags hsub hmissSet hmissCls
  | doubleEnd t0 tL k hDE hD hThi hflags hmiss =>
    exact refute_doubleEnd hDE hD hThi hflags hmiss
  | m5i lf rf L4 R4 u5 hfam hL4 hR4 hD hT d hsub hmiss =>
    exact refute_m5i hfam hL4 hR4 hD hT d hsub hmiss
  | mnti is33 lf rf L4 R4 wA wB hfam hD hT d h33 hsub hmiss =>
    exact refute_mnti hfam hD hT d h33 hsub hmiss

/-- **Unconditional V10 Outer-Boundary Classification (`exists_v10_classification_unconditional`):**
Every outer boundary `C` of a minimal counterexample `M` admits a complete 510-node v10 record
assignment with `NodeSemanticsV10`, `M1RawSupply`, and `M1RecordSupply`. -/
theorem exists_v10_classification_unconditional (C : OuterBoundary M.X) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  rcases exists_v10_classification C with ⟨r, hbad⟩ | hok
  · exact absurd hbad (not_singleIntervalRefutedStrict C r)
  · exact hok

/-- **Unconditional V10 `OuterAssignment` (`exists_v10_outerAssignment_unconditional`):**
Every outer boundary `C` of a minimal counterexample `M` admits a full `OuterAssignment M C`
carrying every v10 semantic invariant, `em = 1`/`2` reservation, legal transitions in `legalOut`,
and `RuleWindowGeom` + truthful anchor caps on every non-sink rule window. -/
theorem exists_v10_outerAssignment_unconditional (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) ∧
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, NodeSemanticsV10 C r (A.I r)) ∧
      (∀ r, A.emSeq r = 1 →
        ((recOf r).cls.UR ∩ (recOf (cycNext (numIntervals_pos C) r)).cls.UL).Nonempty) ∧
      (∀ r, A.emSeq r = 2 →
        (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf r).cls.UR ∩
              cornerUpperL_gen C r (intLen C r - 3)) ∧
            (cornerUpperL_gen C r (intLen C r - 3) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
        (IsM1Edge C r ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf (cycNext (numIntervals_pos C) r)).cls.UL ∩
              cornerUpperR_gen C r) ∧
            (cornerUpperR_gen C r \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)) ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4)) := by
  rcases exists_v10_outerAssignment C W_node rightAnc leftAnc nodeGeom isSink ht hRlt legalOut hcomplete
    with ⟨r, hbad⟩ | hok
  · exact absurd hbad (not_singleIntervalRefutedStrict C r)
  · exact hok

end MasterTheorems

#print axioms not_singleIntervalRefutedStrict
#print axioms exists_v10_classification_unconditional
#print axioms exists_v10_outerAssignment_unconditional

section MasterTheoremsV2

variable {M : MinimalCounterexample19_72}

/-- **V2 `OuterAssignment` Wrapper (`exists_v10_outerAssignment_v2_unconditional`):**
Discharges `SingleIntervalRefutedStrict` via `not_singleIntervalRefutedStrict`, leaving either a
single-interval `Ch2BRm2AgeLt2Close` witness (discharged in `OuterRuleSound`) or a full
`OuterAssignment` carrying `NodeSemanticsV10V2` on every interval. -/
theorem exists_v10_outerAssignment_v2_unconditional (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    (∃ r : Fin (numIntervals C), Ch2BRm2AgeLt2Close C r) ∨
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10V2 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) ∧
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, NodeSemanticsV10V2 C r (A.I r)) ∧
      (∀ r, A.emSeq r = 1 →
        ((recOf r).cls.UR ∩ (recOf (cycNext (numIntervals_pos C) r)).cls.UL).Nonempty) ∧
      (∀ r, A.emSeq r = 2 →
        (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf r).cls.UR ∩
              cornerUpperL_gen C r (intLen C r - 3)) ∧
            (cornerUpperL_gen C r (intLen C r - 3) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
        (IsM1Edge C r ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf (cycNext (numIntervals_pos C) r)).cls.UL ∩
              cornerUpperR_gen C r) ∧
            (cornerUpperR_gen C r \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)) ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4)) := by
  rcases exists_v10_outerAssignment_v2 C W_node rightAnc leftAnc nodeGeom isSink ht hRlt legalOut hcomplete
    with ⟨r, hbad | hcl⟩ | hok
  · exact absurd hbad (not_singleIntervalRefutedStrict C r)
  · exact Or.inl ⟨r, hcl⟩
  · exact Or.inr hok

end MasterTheoremsV2

end Erdos1066.Lower19_72.OuterClassify

