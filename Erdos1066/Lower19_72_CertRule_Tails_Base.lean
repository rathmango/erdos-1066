module

public import Erdos1066.Lower19_72_CertRule_NatExtract
public import Erdos1066.Lower19_72_OuterWindowTrans
public import Erdos1066.Lower19_72_OuterClassifyGeom

@[expose] public section

/-!
# Shared Pure-Kernel Lemmas for Single-Interval Tail Certificates (`CertRule_Tails_*`)

Provides zero-`sorry`, zero-`native_decide`, standard-axiom-only shared building blocks used
across `Tails_Clean1`, `Tails_EndA`, `Tails_Ch2A`, `Tails_Ch2B`, and `Tails_Corners`:
1. `colIdx6` encodings and injectivity lemmas.
2. `checkRangeAll` chunked boolean range verifier & soundness.
3. `frozenTransitions_ge5`: time-homogeneity for all `k ≥ 5` and arbitrary `cap`.
4. `capAge` and `stripLB` exact quotients of `frozenTransitions`.
5. Exact canonical `(rClosed, rTele, has60)` and `age` range invariants for `cap = 1` and `cap = 2`.
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRuleNat

/-! ## Section 1: Column Indexing & Range Verifier -/

def allCols5 : List V10ColState := [.st2, .st1L, .st1R, .st1X, .st0]
def allCols6 : List V10ColState := [.st2, .st1L, .st1R, .st1X, .st0, .st3]

lemma mem_allCols5 {c : V10ColState} (h : c ≠ .st3) : c ∈ allCols5 := by
  cases c <;> simp_all [allCols5]

lemma mem_allCols6 (c : V10ColState) : c ∈ allCols6 := by
  cases c <;> simp [allCols6]

def colIdx6 : V10ColState → Nat
  | .st2 => 0 | .st1L => 1 | .st1R => 2 | .st1X => 3 | .st0 => 4 | .st3 => 5

lemma colIdx6_lt (c : V10ColState) : colIdx6 c < 6 := by
  cases c <;> decide

lemma colIdx6_lt5 {c : V10ColState} (h : c ≠ .st3) : colIdx6 c < 5 := by
  cases c <;> simp_all [colIdx6]

lemma colIdx6_inj {c1 c2 : V10ColState} (h : colIdx6 c1 = colIdx6 c2) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp_all [colIdx6]

def checkRangeAll (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, len + 1 => f start && checkRangeAll f (start + 1) len

lemma checkRangeAll_sound {f : Nat → Bool} {start len i : Nat}
    (h : checkRangeAll f start len = true) (hlo : start ≤ i) (hhi : i < start + len) :
    f i = true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    unfold checkRangeAll at h
    simp only [Bool.and_eq_true] at h
    by_cases h0 : i = start
    · subst h0; exact h.1
    · exact ih h.2 (by omega) (by omega)

/-! ## Section 2: General `frozenTransitions` Time-Homogeneity (`k ≥ 5`) -/

lemma frozenTransitions_ge5 (cap : Nat) (s : FrozenState) (k : Nat) (hk : 5 ≤ k) (c : V10ColState) :
    frozenTransitions cap s k c = frozenTransitions cap s 5 c := by
  have h3 : decide (k < 3) = false := decide_eq_false (by omega)
  have h4 : decide (k < 4) = false := decide_eq_false (by omega)
  have h5 : decide (k < 5) = false := decide_eq_false (by omega)
  have h2 : ¬ (k - 1 ≤ 2) := by omega
  have hE : frozenEntry s k c = frozenEntry s 5 c := by
    unfold frozenEntry; simp [h3, h5]
  have hB : frozenBranches s k c = frozenBranches s 5 c := by
    unfold frozenBranches; simp [hE, h4, h5]
  have hX : frozenNextOneX s k c = frozenNextOneX s 5 c := by
    unfold frozenNextOneX; simp [h2]
  have hA : ∀ b, frozenAdvance s k c b = frozenAdvance s 5 c b := fun b => by
    unfold frozenAdvance; simp [hX]
  unfold frozenTransitions; simp [hB, hA]

/-! ## Section 3: Exact Quotients `capAge` and `stripLB` of `frozenTransitions` -/

/-- Cap `age` at `2` (`age = 2` and `age = 3` are bisimilar under `frozenTransitions` and `rightFree`). -/
def capAge (s : FrozenState) : FrozenState :=
  { s with age := min s.age 2 }

/-- Quotient for right-clean strips (`A5`/`Ant`): caps `age ≤ 2`, strips `leftBusy`, merges `inOneX ∈ {1, 2}`. -/
def stripLB (s : FrozenState) : FrozenState :=
  { s with
    leftBusy := false
    inOneX := if s.inOneX.val = 0 then 0 else 2
    age := min s.age 2 }

lemma capAge_total (s : FrozenState) : (capAge s).total = s.total := rfl
lemma stripLB_total (s : FrozenState) : (stripLB s).total = s.total := rfl

private lemma min_ageStep_capAge (s : FrozenState) :
    min (capAge s).ageStep 2 = min s.ageStep 2 := by
  unfold FrozenState.ageStep
  rw [capAge_total]
  split_ifs
  · dsimp only [capAge]; omega
  · rfl

private lemma min_ageStep_stripLB (s : FrozenState) :
    min (stripLB s).ageStep 2 = min s.ageStep 2 := by
  unfold FrozenState.ageStep
  rw [stripLB_total]
  split_ifs
  · dsimp only [stripLB]; omega
  · rfl

private lemma stripLB_inOneX_pos (s : FrozenState) :
    ((stripLB s).inOneX.val > 0) ↔ (s.inOneX.val > 0) := by
  unfold stripLB; dsimp only
  split_ifs with h <;> simp [h] <;> omega

private lemma stripLB_nextOneX_zero_iff (s : FrozenState) (k : Nat) (c : V10ColState) :
    ((frozenNextOneX (stripLB s) k c).val = 0) ↔ ((frozenNextOneX s k c).val = 0) := by
  unfold frozenNextOneX stripLB; dsimp only
  split_ifs <;> simp_all

private lemma capAge_entry_rel (s : FrozenState) (k : Nat) (c : V10ColState) :
    let e1 := frozenEntry s k c
    let e2 := frozenEntry (capAge s) k c
    e2.add = e1.add ∧ e2.busy = e1.busy ∧ min e2.age 2 = min e1.age 2 := by
  dsimp only; unfold frozenEntry
  have h1 : (capAge s).inOneX = s.inOneX := rfl
  have h2 : (capAge s).leftBusy = s.leftBusy := rfl
  have h3 : (capAge s).reqNext = s.reqNext := rfl
  have h4 : (capAge s).prevPrev = s.prevPrev := rfl
  have h5 : (capAge s).prev = s.prev := rfl
  have h6 : (capAge s).atR = s.atR := rfl
  have hag := min_ageStep_capAge s
  simp only [h1, h2, h3, h4, h5, h6]; split_ifs <;> simp_all

private lemma stripLB_entry_rel (s : FrozenState) (k : Nat) (c : V10ColState) :
    let e1 := frozenEntry s k c
    let e2 := frozenEntry (stripLB s) k c
    e2.add = e1.add ∧ min e2.age 2 = min e1.age 2 := by
  dsimp only; unfold frozenEntry
  have hpos := stripLB_inOneX_pos s
  have h3 : (stripLB s).reqNext = s.reqNext := rfl
  have h4 : (stripLB s).prevPrev = s.prevPrev := rfl
  have h5 : (stripLB s).prev = s.prev := rfl
  have h6 : (stripLB s).atR = s.atR := rfl
  have hag := min_ageStep_stripLB s
  simp only [hpos, h3, h4, h5, h6]; split_ifs <;> simp_all

private lemma frozenNormalize_capAge (cap : Nat) (u v : FrozenState)
    (hpp : v.prevPrev = u.prevPrev) (hp : v.prev = u.prev)
    (hm : v.merged = u.merged) (hrn : v.reqNext = u.reqNext)
    (hrc : v.rClosed = u.rClosed) (hrt : v.rTele = u.rTele) (hh6 : v.has60 = u.has60)
    (hlb : v.leftBusy = u.leftBusy) (hox : v.inOneX = u.inOneX)
    (hag : min v.age 2 = min u.age 2) (har : v.atR = u.atR) :
    capAge (frozenNormalize cap v) = capAge (frozenNormalize cap u) := by
  rcases u with ⟨pp1, p1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases v with ⟨pp2, p2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  dsimp only at hpp hp hm hrn hrc hrt hh6 hlb hox hag har
  subst hpp hp hm hrn hrc hrt hh6 hlb hox har
  unfold capAge frozenNormalize; dsimp only
  split_ifs <;> simp only [hag]

private lemma frozenNormalize_stripLB (cap : Nat) (u v : FrozenState)
    (hpp : v.prevPrev = u.prevPrev) (hp : v.prev = u.prev)
    (hm : v.merged = u.merged) (hrn : v.reqNext = u.reqNext)
    (hrc : v.rClosed = u.rClosed) (hrt : v.rTele = u.rTele) (hh6 : v.has60 = u.has60)
    (hox : (v.inOneX.val = 0) ↔ (u.inOneX.val = 0))
    (hag : min v.age 2 = min u.age 2) (har : v.atR = u.atR) :
    stripLB (frozenNormalize cap v) = stripLB (frozenNormalize cap u) := by
  rcases u with ⟨pp1, p1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases v with ⟨pp2, p2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  dsimp only at hpp hp hm hrn hrc hrt hh6 hox hag har
  subst hpp hp hm hrn hrc hrt hh6 har
  unfold stripLB frozenNormalize; dsimp only
  split_ifs <;> simp_all [hag]

/-- Unified branch-transport lemma across any two states sharing `(prevPrev, prev, atR)` and
entry `(add, min age 2)` (covers both `capAge` and `stripLB` in one shot!). -/
private lemma frozenBranches_map_entry {s₁ s₂ : FrozenState} {k : Nat} {c : V10ColState}
    (hpp : s₂.prevPrev = s₁.prevPrev) (hp : s₂.prev = s₁.prev) (har : s₂.atR = s₁.atR)
    (hadd : (frozenEntry s₂ k c).add = (frozenEntry s₁ k c).add)
    (hage : min (frozenEntry s₂ k c).age 2 = min (frozenEntry s₁ k c).age 2)
    {b0 : FrozenBranch} (hb0 : b0 ∈ frozenBranches s₁ k c) :
    ∃ b' ∈ frozenBranches s₂ k c,
      b'.budget = b0.budget ∧ b'.uS = b0.uS ∧ b'.uR = b0.uR ∧
      b'.reqNext = b0.reqNext ∧ b'.closeNow = b0.closeNow ∧
      b'.addTele = b0.addTele ∧ b'.set60 = b0.set60 ∧
      b'.atR = b0.atR ∧ min b'.age 2 = min b0.age 2 ∧
      ((frozenEntry s₂ k c).busy = (frozenEntry s₁ k c).busy → b'.busy = b0.busy) := by
  unfold frozenBranches at hb0 ⊢
  rw [hpp, hp, har]
  dsimp only at hb0 ⊢
  generalize frozenEntry s₁ k c = e1 at hadd hage hb0 ⊢
  generalize frozenEntry s₂ k c = e2 at hadd hage ⊢
  by_cases hc0 : c = .st0
  · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb0 ⊢
    subst hb0; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [hc0, ↓reduceIte] at hb0 ⊢
  by_cases hc3 : c = .st3
  · simp only [hc3, ↓reduceIte] at hb0 ⊢
    split_ifs at hb0 ⊢
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
      rcases hb0 with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => by simp [h]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, by simp [hadd], rfl, rfl, rfl, fun h => by simp [h]⟩
    · simp only [List.mem_singleton] at hb0; subst hb0
      exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => by simp [h]⟩
  simp only [hc3, ↓reduceIte] at hb0 ⊢
  by_cases hp3 : s₁.prev = .st3
  · simp only [hp3, ↓reduceIte] at hb0 ⊢
    split_ifs at hb0 ⊢
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
      rcases hb0 with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, by simp [hadd], rfl, rfl, rfl, fun h => by simp [h]⟩
    · simp only [List.mem_singleton] at hb0; subst hb0
      exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [hp3, ↓reduceIte] at hb0 ⊢
  by_cases h22 : s₁.prev = .st2 ∧ c = .st2
  · simp only [h22] at hb0 ⊢
    by_cases he : e1.add = 0
    · have he2 : e2.add = 0 := hadd.trans he
      simp [he, he2] at hb0 ⊢
      rcases hb0 with rfl | rfl | rfl
      · left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hage, fun h => h⟩
      · right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h]⟩
      · right; right; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h]⟩
    · have he2 : ¬ e2.add = 0 := fun h => he (hadd.symm.trans h)
      simp [he, he2] at hb0 ⊢
      subst hb0; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [h22, ↓reduceIte] at hb0 ⊢
  by_cases h1r2 : s₁.prev = .st1R ∧ c = .st2
  · simp only [h1r2] at hb0 ⊢
    by_cases hpp2 : s₁.prevPrev = .st2
    · simp only [hpp2, ↓reduceIte] at hb0 ⊢
      by_cases he : e1.add = 0
      · have he2 : e2.add = 0 := hadd.trans he
        simp [he, he2] at hb0 ⊢
        rcases hb0 with rfl | rfl
        · left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hage, fun h => h⟩
        · right; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h]⟩
      · have he2 : ¬ e2.add = 0 := fun h => he (hadd.symm.trans h)
        simp [he, he2] at hb0 ⊢
        subst hb0; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
    · simp [hpp2] at hb0 ⊢
      subst hb0; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [h1r2, ↓reduceIte] at hb0 ⊢
  by_cases h21l : s₁.prev = .st2 ∧ c = .st1L
  · simp [h21l] at hb0 ⊢
    rcases hb0 with rfl | rfl
    · left; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
    · right; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [h21l, ↓reduceIte] at hb0 ⊢
  by_cases h1r1l : s₁.prev = .st1R ∧ c = .st1L
  · simp [h1r1l] at hb0 ⊢; subst hb0
    exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp [h1r1l] at hb0 ⊢; subst hb0
  exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩

/-- Bisimulation of `capAge` under `frozenTransitions`. -/
theorem frozenTransitions_capAge_lift {cap : Nat} {s s' : FrozenState} {k : Nat}
    {c : V10ColState} {b : FrozenBranch}
    (htr : (b, s') ∈ frozenTransitions cap s k c) :
    ∃ b' s'', (b', s'') ∈ frozenTransitions cap (capAge s) k c ∧
      b'.params (capAge s) c = b.params s c ∧
      b'.budget = b.budget ∧
      capAge s'' = capAge s' := by
  unfold frozenTransitions at htr ⊢
  have hcm : frozenCompatible (capAge s) c = frozenCompatible s c := rfl
  rw [hcm]
  split_ifs at htr with hcomp
  · simp only [hcomp, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at htr ⊢
    obtain ⟨b0, ⟨hb0, hbud0⟩, hpair⟩ := htr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hadd, hbusy, hage⟩ := capAge_entry_rel s k c
    obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, h9, h10, h8f⟩ :=
      frozenBranches_map_entry (s₁ := s) (s₂ := capAge s) rfl rfl rfl hadd hage hb0
    have h8 := h8f hbusy
    have hrc : (frozenAdvance (capAge s) k c b').rClosed = (frozenAdvance s k c b0).rClosed := by
      unfold frozenAdvance; simp only [capAge_total]; rfl
    have hrt : (frozenAdvance (capAge s) k c b').rTele = (frozenAdvance s k c b0).rTele := by
      unfold frozenAdvance; simp [h6, capAge]
    have hh6 : (frozenAdvance (capAge s) k c b').has60 = (frozenAdvance s k c b0).has60 := by
      by_cases hc0 : c = .st0 <;> simp [frozenAdvance, hc0, h7, capAge]
    refine ⟨b', frozenNormalize cap (frozenAdvance (capAge s) k c b'), ⟨b', ⟨hb', ?_⟩, rfl⟩, ?_, h1, ?_⟩
    · unfold FrozenState.total at hbud0 ⊢; rw [hrc, hrt, hh6]; exact hbud0
    · unfold FrozenBranch.params; simp only [h1, h2, h3, h5]; rfl
    · apply frozenNormalize_capAge cap (frozenAdvance s k c b0) (frozenAdvance (capAge s) k c b')
        rfl rfl (by simp [frozenAdvance, h1]) (by simp [frozenAdvance, h4]) hrc hrt hh6
        (by simp [frozenAdvance, h8]) rfl (by simp [frozenAdvance, h10]) (by simp [frozenAdvance, h9])
  · simp at htr

/-- Bisimulation of `stripLB` under `frozenTransitions` (for right-clean `A5`/`Ant` strips). -/
theorem frozenTransitions_stripLB_lift {cap : Nat} {s s' : FrozenState} {k : Nat}
    {c : V10ColState} {b : FrozenBranch}
    (htr : (b, s') ∈ frozenTransitions cap s k c) :
    ∃ b' s'', (b', s'') ∈ frozenTransitions cap (stripLB s) k c ∧
      b'.params (stripLB s) c = b.params s c ∧
      b'.budget = b.budget ∧
      stripLB s'' = stripLB s' := by
  unfold frozenTransitions at htr ⊢
  have hcm : frozenCompatible (stripLB s) c = frozenCompatible s c := rfl
  rw [hcm]
  split_ifs at htr with hcomp
  · simp only [hcomp, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at htr ⊢
    obtain ⟨b0, ⟨hb0, hbud0⟩, hpair⟩ := htr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hadd, hage⟩ := stripLB_entry_rel s k c
    obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
      frozenBranches_map_entry (s₁ := s) (s₂ := stripLB s) rfl rfl rfl hadd hage hb0
    have hrc : (frozenAdvance (stripLB s) k c b').rClosed = (frozenAdvance s k c b0).rClosed := by
      unfold frozenAdvance; simp only [stripLB_total]; rfl
    have hrt : (frozenAdvance (stripLB s) k c b').rTele = (frozenAdvance s k c b0).rTele := by
      unfold frozenAdvance; simp [h6, stripLB]
    have hh6 : (frozenAdvance (stripLB s) k c b').has60 = (frozenAdvance s k c b0).has60 := by
      by_cases hc0 : c = .st0 <;> simp [frozenAdvance, hc0, h7, stripLB]
    refine ⟨b', frozenNormalize cap (frozenAdvance (stripLB s) k c b'), ⟨b', ⟨hb', ?_⟩, rfl⟩, ?_, h1, ?_⟩
    · unfold FrozenState.total at hbud0 ⊢; rw [hrc, hrt, hh6]; exact hbud0
    · unfold FrozenBranch.params; simp only [h1, h2, h3, h5]; rfl
    · apply frozenNormalize_stripLB cap (frozenAdvance s k c b0) (frozenAdvance (stripLB s) k c b')
        rfl rfl (by simp [frozenAdvance, h1]) (by simp [frozenAdvance, h4]) hrc hrt hh6
        (stripLB_nextOneX_zero_iff s k c) (by simp [frozenAdvance, h9]) (by simp [frozenAdvance, h8])
  · simp at htr

/-! ## Section 4: Canonical Counter & Age Invariants (`cap = 1` and `cap = 2`) -/

lemma frozenNormalize_cap1_counters {u : FrozenState} (htot : u.total ≤ 1) :
    let v := frozenNormalize 1 u
    v.rTele = 0 ∧ v.has60 = false ∧ v.rClosed ≤ 1 := by
  rcases u with ⟨pp, p, m, rn, rc, rt, h6, lb, ox, ag, ar⟩
  unfold FrozenState.total runDefect at htot
  dsimp only at htot ⊢
  cases h6
  · simp only [Bool.false_eq_true, ↓reduceIte] at htot
    have hlt2 : ¬ (2 ≤ rt) := by omega
    unfold frozenNormalize; dsimp only
    simp only [hlt2, ↓reduceIte]
    by_cases heq : rc + rt = 1
    · simp [heq]
    · simp only [heq, ↓reduceIte]; exact ⟨by omega, trivial, by omega⟩
  · simp only [↓reduceIte] at htot; omega

lemma frozenNormalize_cap2_counters {u : FrozenState} (htot : u.total ≤ 2) :
    let v := frozenNormalize 2 u
    (v.rClosed = 0 ∧ v.rTele = 0 ∧ v.has60 = false) ∨
    (v.rClosed = 0 ∧ v.rTele = 1 ∧ v.has60 = false) ∨
    (v.rClosed = 1 ∧ v.rTele = 0 ∧ v.has60 = false) ∨
    (v.rClosed = 2 ∧ v.rTele = 0 ∧ v.has60 = false) ∨
    (v.rClosed = 0 ∧ v.rTele = 0 ∧ v.has60 = true) ∨
    (v.rClosed = 0 ∧ v.rTele = 1 ∧ v.has60 = true) := by
  rcases u with ⟨pp, p, m, rn, rc, rt, h6, lb, ox, ag, ar⟩
  unfold FrozenState.total runDefect at htot
  dsimp only at htot ⊢
  unfold frozenNormalize; dsimp only
  by_cases h2 : 2 ≤ rt
  · simp only [h2, ↓reduceIte]
    have hsum : rc + rt = 2 := by omega
    simp [hsum]
  · simp only [h2, ↓reduceIte]
    by_cases hsum : rc + rt = 2
    · simp [hsum]
    · simp only [hsum, ↓reduceIte]
      cases h6
      · simp only [Bool.false_eq_true, ↓reduceIte] at htot
        have : (rc = 0 ∧ rt = 0) ∨ (rc = 0 ∧ rt = 1) ∨ (rc = 1 ∧ rt = 0) := by omega
        rcases this with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · left; exact ⟨h1, h2', rfl⟩
        · right; left; exact ⟨h1, h2', rfl⟩
        · right; right; left; exact ⟨h1, h2', rfl⟩
      · simp only [↓reduceIte] at htot
        have : rc = 0 ∧ (rt = 0 ∨ rt = 1) := by omega
        rcases this with ⟨h1, h2' | h2'⟩
        · right; right; right; right; left; exact ⟨h1, h2', rfl⟩
        · right; right; right; right; right; exact ⟨h1, h2', rfl⟩

lemma frozenTransitions_age_ge_neg1 {cap : Nat} {s s' : FrozenState} {k : Nat}
    {c : V10ColState} {b : FrozenBranch} (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions cap s k c) :
    -1 ≤ s'.age := by
  unfold frozenTransitions at htr
  split_ifs at htr with hcomp
  · simp only [List.mem_map, List.mem_filter] at htr
    obtain ⟨b0, ⟨hb0, _⟩, hpair⟩ := htr
    have hs' : s' = frozenNormalize cap (frozenAdvance s k c b0) := (Prod.mk.inj hpair).2.symm
    have hna : (frozenNormalize cap (frozenAdvance s k c b0)).age = b0.age := by
      unfold frozenNormalize; dsimp only; split_ifs <;> rfl
    rw [hs', hna]
    have hst_ge : -1 ≤ s.ageStep := by unfold FrozenState.ageStep; split_ifs <;> omega
    have he_ge : -1 ≤ (frozenEntry s k c).age := by
      unfold frozenEntry; dsimp only; split_ifs <;> simp only [hst_ge] <;> omega
    unfold frozenBranches at hb0; dsimp only at hb0
    generalize frozenEntry s k c = e at he_ge hb0
    by_cases hc0 : c = .st0
    · simp [hc0] at hb0; subst hb0; exact he_ge
    simp only [hc0, ↓reduceIte] at hb0
    by_cases hc3 : c = .st3
    · simp only [hc3, ↓reduceIte] at hb0
      split_ifs at hb0 <;> simp at hb0
      · rcases hb0 with rfl | rfl <;> first | exact he_ge | (dsimp; omega)
      · subst hb0; exact he_ge
    simp only [hc3, ↓reduceIte] at hb0
    by_cases hp3 : s.prev = .st3
    · simp only [hp3, ↓reduceIte] at hb0
      split_ifs at hb0 <;> simp at hb0
      · rcases hb0 with rfl | rfl <;> first | exact he_ge | (dsimp; omega)
      · subst hb0; exact he_ge
    simp only [hp3, ↓reduceIte] at hb0
    by_cases h22 : s.prev = .st2 ∧ c = .st2
    · simp only [h22] at hb0
      by_cases he : e.add = 0
      · simp [he] at hb0
        rcases hb0 with rfl | rfl | rfl <;> first | exact he_ge | (dsimp; omega)
      · simp [he] at hb0; subst hb0; exact he_ge
    simp only [h22] at hb0
    by_cases h1r2 : s.prev = .st1R ∧ c = .st2
    · simp only [h1r2, ↓reduceIte] at hb0
      by_cases hpp2 : s.prevPrev = .st2
      · simp only [hpp2, ↓reduceIte] at hb0
        by_cases he : e.add = 0
        · simp [he] at hb0
          rcases hb0 with rfl | rfl <;> first | exact he_ge | (dsimp; omega)
        · simp [he] at hb0; subst hb0; exact he_ge
      · simp [hpp2] at hb0; subst hb0; exact he_ge
    simp only [h1r2] at hb0
    by_cases h21l : s.prev = .st2 ∧ c = .st1L
    · simp [h21l] at hb0
      rcases hb0 with rfl | rfl <;> exact he_ge
    simp only [h21l, ↓reduceIte] at hb0
    by_cases h1r1l : s.prev = .st1R ∧ c = .st1L
    · simp [h1r1l] at hb0; subst hb0; exact he_ge
    · simp [h1r1l] at hb0; subst hb0; exact he_ge
  · simp at htr

#print axioms frozenTransitions_ge5
#print axioms frozenTransitions_capAge_lift
#print axioms frozenTransitions_stripLB_lift
#print axioms frozenNormalize_cap1_counters
#print axioms frozenNormalize_cap2_counters
#print axioms frozenTransitions_age_ge_neg1

end Erdos1066.Lower19_72.CertRuleTails
