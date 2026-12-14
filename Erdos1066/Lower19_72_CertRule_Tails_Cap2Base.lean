module

public import Erdos1066.Lower19_72_CertRule_Tails_Base

@[expose] public section

/-!
# Shared Binary-Search & `cap = 2` Helpers for `Ch2A`, `Ch2B`, and `Corners` Tail Certificates
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRuleNat

/-- Fuelled binary search on a `T16 Nat` code table (`2^16 = 65536` max entries).
Returns an index `cid < N` with `t.get cid = key`, or `N` if not found. -/
def bsearchT16Go (t : T16 Nat) (N key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => if lo < N ∧ t.get lo == key then lo else N
  | fuel + 1, lo, hi =>
    if hi ≤ lo then N
    else
      let mid := (lo + hi) / 2
      let v := t.get mid
      if key < v then bsearchT16Go t N key fuel lo mid
      else if v < key then bsearchT16Go t N key fuel (mid + 1) hi
      else if mid < N then mid else N

def bsearchT16 (t : T16 Nat) (N key : Nat) : Nat :=
  bsearchT16Go t N key 16 0 N

private lemma bsearchT16Go_sound {t : T16 Nat} {N key fuel lo hi : Nat}
    (h : bsearchT16Go t N key fuel lo hi < N) :
    t.get (bsearchT16Go t N key fuel lo hi) = key := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold bsearchT16Go at h ⊢
    split_ifs at h ⊢ with hok
    · exact Nat.eq_of_beq_eq_true hok.2
    · omega
  | succ f ih =>
    unfold bsearchT16Go at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with hle hlt hgt hmid
    · omega
    · exact ih h
    · exact ih h
    · omega
    · omega

/-- Zero-table-overhead inverse lookup soundness: any hit `< N` is guaranteed to satisfy `t.get cid = key`. -/
theorem bsearchT16_sound {t : T16 Nat} {N key : Nat}
    (h : bsearchT16 t N key < N) :
    t.get (bsearchT16 t N key) = key :=
  bsearchT16Go_sound h

/-- Exact 6-value encoding of normalized `cap = 2` counter triples `(rClosed, rTele, has60)`. -/
def cap2CntIdx (s : FrozenState) : Nat :=
  if s.rClosed = 0 then
    if s.rTele = 0 then (if s.has60 then 4 else 0)
    else if s.rTele = 1 then (if s.has60 then 5 else 1)
    else 3
  else if s.rClosed = 1 then 2
  else 3

lemma cap2CntIdx_lt (s : FrozenState) : cap2CntIdx s < 6 := by
  unfold cap2CntIdx; split_ifs <;> omega

/-- Every normalized `cap = 2` state (`frozenNormalize 2`) satisfies the 6-case invariant. -/
def Cap2CntInv (s : FrozenState) : Prop :=
  (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false) ∨
  (s.rClosed = 0 ∧ s.rTele = 1 ∧ s.has60 = false) ∨
  (s.rClosed = 1 ∧ s.rTele = 0 ∧ s.has60 = false) ∨
  (s.rClosed = 2 ∧ s.rTele = 0 ∧ s.has60 = false) ∨
  (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = true) ∨
  (s.rClosed = 0 ∧ s.rTele = 1 ∧ s.has60 = true)

def cap2CntInvBool (s : FrozenState) : Bool :=
  (decide (s.rClosed = 0) && decide (s.rTele = 0) && !s.has60) ||
  (decide (s.rClosed = 0) && decide (s.rTele = 1) && !s.has60) ||
  (decide (s.rClosed = 1) && decide (s.rTele = 0) && !s.has60) ||
  (decide (s.rClosed = 2) && decide (s.rTele = 0) && !s.has60) ||
  (decide (s.rClosed = 0) && decide (s.rTele = 0) && s.has60) ||
  (decide (s.rClosed = 0) && decide (s.rTele = 1) && s.has60)

lemma cap2CntInv_of_bool {s : FrozenState} (h : cap2CntInvBool s = true) : Cap2CntInv s := by
  unfold cap2CntInvBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
  · exact Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩))))

lemma cap2CntIdx_inj {s1 s2 : FrozenState} (h1 : Cap2CntInv s1) (h2 : Cap2CntInv s2)
    (heq : cap2CntIdx s1 = cap2CntIdx s2) :
    s1.rClosed = s2.rClosed ∧ s1.rTele = s2.rTele ∧ s1.has60 = s2.has60 := by
  rcases h1 with ⟨a1,b1,c1⟩ | ⟨a1,b1,c1⟩ | ⟨a1,b1,c1⟩ | ⟨a1,b1,c1⟩ | ⟨a1,b1,c1⟩ | ⟨a1,b1,c1⟩ <;>
  rcases h2 with ⟨a2,b2,c2⟩ | ⟨a2,b2,c2⟩ | ⟨a2,b2,c2⟩ | ⟨a2,b2,c2⟩ | ⟨a2,b2,c2⟩ | ⟨a2,b2,c2⟩ <;>
  simp [cap2CntIdx, a1, b1, c1, a2, b2, c2] at heq ⊢

lemma cap2CntInv_of_frozenNormalize2 {s : FrozenState} (ht : s.total ≤ 2) :
    Cap2CntInv (frozenNormalize 2 s) :=
  frozenNormalize_cap2_counters ht

lemma cap2CntInv_of_frozenTransitions2 {s s' : FrozenState} {k : Nat} {c : V10ColState} {b : FrozenBranch}
    (htr : (b, s') ∈ frozenTransitions 2 s k c) :
    Cap2CntInv s' ∧ s'.total ≤ 2 := by
  have htot := frozenTransition_budget htr
  unfold frozenTransitions at htr; split_ifs at htr
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
    obtain ⟨b0, ⟨_, hbud⟩, hpair⟩ := htr
    have hs' : s' = frozenNormalize 2 (frozenAdvance s k c b0) := (Prod.mk.inj hpair).2.symm
    exact ⟨hs' ▸ cap2CntInv_of_frozenNormalize2 hbud, htot⟩
  · simp at htr

lemma cap2CntInv_capAge {s : FrozenState} (h : Cap2CntInv s) : Cap2CntInv (capAge s) := h
lemma cap2CntInv_stripLB {s : FrozenState} (h : Cap2CntInv s) : Cap2CntInv (stripLB s) := h
lemma cap2CntIdx_capAge (s : FrozenState) : cap2CntIdx (capAge s) = cap2CntIdx s := rfl
lemma cap2CntIdx_stripLB (s : FrozenState) : cap2CntIdx (stripLB s) = cap2CntIdx s := rfl

lemma cap2CntInv_frozenInit (c : V10ColState) : Cap2CntInv (frozenInit c) := by
  cases c <;> simp [Cap2CntInv, frozenInit, V10ColState.is3]

#print axioms bsearchT16_sound
#print axioms cap2CntIdx_inj
#print axioms cap2CntInv_of_frozenTransitions2

end Erdos1066.Lower19_72.CertRuleTails
