module

public import Erdos1066.Lower19_72_OuterModel

@[expose] public section

/-!
# Self-Certifying Pure-Kernel Automaton & Potential Certificate Verifier (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only Lean 4 verification framework for the
positive-slack `19/72` finite-state potential certificate, requiring **ZERO Aho-Corasick
construction proof** inside Lean 4:

1. **Pure-`Nat` Balanced Binary Tree (`NTree`) & LSB Lookup Trie (`NatTrie`):**
   - Structural recursion on `NatTrie` (`O(log V)` pure-kernel lookup, zero `Array`/`List` overhead).
   - `NTree.allCheck` checks arbitrary sharded batches of packed `Nat` records by pure kernel `rfl`.
2. **12-Bit Token-Suffix Packing (`packTok`, `MatchesHist`):**
   - Each step token `(anc, node, em)` (`node < 208`, `anc, em < 3`) packs into a nonzero 12-bit
     integer `packTok anc node em = (node + 1) * 16 + anc * 4 + em ∈ [16, 3343]`.
   - `MatchesHist` holds for any suffix truncation `h % 4096 ^ L` unconditionally in 6 lines
     (`matchesHist_mod_pow`).
3. **Self-Certifying Live & Dead Transitions:**
   - **Live transition `(u, j, em) ↦ v`:** checks `hist(v) = pushTok(hist(u), tk) % 4096^len(v)`,
     `stateNode(v) = j`, and `w + phi(u) ≤ phi(v)`.
   - **Dead transition `(u, j, em)`:** carries a verified active rule witness `r` matching a suffix
     of `hist(u)` (with `ra = leftAnc j`) or `pushTok(hist(u), tk)` (with `ra = none`), directly
     exhibiting a concrete cyclic match `RuleOccursAt` on `(I, emSeq)`.
4. **Pigeonhole Revolution Contradiction (`automaton_cert_contradiction`):**
   - Walking `V + 1` full revolutions from `startState (I 0)` either hits a verified dead
     transition (yielding an active forbidden rule occurrence) or closes a live cycle of `m ≥ 1`
     revolutions via `Fintype.exists_ne_map_eq_of_card_lt`, where potential telescoping forces
     `m * 3600 ≤ 0`, contradiction!
-/

namespace Erdos1066.Lower19_72.CertCheck

open Erdos1066.Lower19_72.OuterModel

/-! ## Section 1: Pure-`Nat` `NTree` & `NatTrie` Primitives -/

/-- Balanced binary tree of packed `Nat` entries (depth `≤ 12`, never hits `maxRecDepth`). -/
inductive NTree where
  | leaf (v : Nat) : NTree
  | node (l r : NTree) : NTree
  deriving Repr

def NTree.allCheck (p : Nat → Bool) : NTree → Bool
  | .leaf v => p v
  | .node l r => l.allCheck p && r.allCheck p

def NTree.mem (x : Nat) : NTree → Prop
  | .leaf v => x = v
  | .node l r => l.mem x ∨ r.mem x

theorem NTree.allCheck_sound {p : Nat → Bool} {t : NTree}
    (h : t.allCheck p = true) {x : Nat} (hx : t.mem x) : p x = true := by
  induction t with
  | leaf v =>
    dsimp only [NTree.mem] at hx; subst hx; exact h
  | node l r ihl ihr =>
    dsimp only [NTree.allCheck] at h
    rw [Bool.and_eq_true] at h
    rcases hx with hl | hr
    · exact ihl h.1 hl
    · exact ihr h.2 hr

/-- LSB-indexed binary lookup trie for `Nat → Nat` tables (`O(depth)` structural recursion). -/
inductive NatTrie where
  | val (v : Nat) : NatTrie
  | branch (even odd : NatTrie) : NatTrie
  deriving Repr

def NatTrie.get : NatTrie → Nat → Nat
  | .val v, _ => v
  | .branch e o, k => if k % 2 == 0 then e.get (k / 2) else o.get (k / 2)

/-! ## Section 2: 12-Bit Token Packing & Unconditional Suffix Soundness -/

abbrev tokBase : Nat := 16384

/-- Nonzero 14-bit token encoding `(anc, node, em)` (`node < 1023, anc < 3, em < 3`). -/
def packTok (anc node em : Nat) : Nat :=
  (node + 1) * 16 + anc * 4 + em

def tokNode (tk : Nat) : Nat := tk / 16 - 1
def tokAnc (tk : Nat) : Nat := (tk / 4) % 4
def tokEm (tk : Nat) : Nat := tk % 4

lemma packTok_lt {anc node em : Nat} (ha : anc < 4) (hn : node < 1023) (he : em < 4) :
    packTok anc node em < tokBase := by
  unfold packTok tokBase; omega

lemma packTok_pos (anc node em : Nat) : 0 < packTok anc node em := by
  unfold packTok; omega

lemma tokNode_pack {anc node em : Nat} (ha : anc < 4) (he : em < 4) :
    tokNode (packTok anc node em) = node := by
  unfold tokNode packTok; omega

lemma tokAnc_pack {anc node em : Nat} (ha : anc < 4) (he : em < 4) :
    tokAnc (packTok anc node em) = anc := by
  unfold tokAnc packTok; omega

lemma tokEm_pack {anc node em : Nat} (he : em < 4) :
    tokEm (packTok anc node em) = em := by
  unfold tokEm packTok; omega

/-- Push one 12-bit token onto the right (newest) end of a packed history `h`. -/
def pushTok (h tk : Nat) : Nat := h * tokBase + tk

/-- Cyclic predecessor on `Fin K` (`K ≥ 1`). -/
def cycPrev {K : ℕ} (hK : 0 < K) (r : Fin K) : Fin K :=
  ⟨(r.val + K - 1) % K, Nat.mod_lt _ hK⟩

lemma cycPrev_cycNext {K : ℕ} (hK : 0 < K) (r : Fin K) :
    cycPrev hK (cycNext hK r) = r := by
  ext; dsimp only [cycPrev, cycNext]
  have hr := r.isLt
  rcases lt_or_ge (r.val + 1) K with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, show r.val + 1 + K - 1 = r.val + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have heq : r.val + 1 = K := by omega
    rw [heq, Nat.mod_self, show 0 + K - 1 = K - 1 by omega,
      Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega

lemma cycNext_cycPrev {K : ℕ} (hK : 0 < K) (r : Fin K) :
    cycNext hK (cycPrev hK r) = r := by
  ext; dsimp only [cycNext, cycPrev]
  have hr := r.isLt
  rcases eq_or_ne r.val 0 with h0 | hne
  · rw [h0, show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega : K - 1 < K),
      show K - 1 + 1 = K by omega, Nat.mod_self]
  · rw [show r.val + K - 1 = (r.val - 1) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r.val - 1 < K),
      show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]

/-- Cyclic token entering position `r` from `cycPrev hK r`. -/
def cycTok {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat) (rightAnc : Nat → Nat) (r : Fin K) : Nat :=
  let p := cycPrev hK r
  packTok (rightAnc (I p)) (I r) (emSeq p)

/-- Inductive history-matching predicate: packed history `h` (length `L`) matches the `L`
most recent cyclic tokens ending at position `r : Fin K`. -/
def MatchesHist {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat) (rightAnc : Nat → Nat) :
    Nat → Fin K → Nat → Prop
  | 0, _, h => h = 0
  | L + 1, r, h =>
    h % tokBase = cycTok hK I emSeq rightAnc r ∧
    MatchesHist hK I emSeq rightAnc L (cycPrev hK r) (h / tokBase)

lemma matchesHist_zero {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat) (rightAnc : Nat → Nat)
    (r : Fin K) : MatchesHist hK I emSeq rightAnc 0 r 0 := rfl

/-- Pushing the exact next cyclic token advances `MatchesHist` from `r` to `cycNext hK r`. -/
lemma matchesHist_push {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat) (rightAnc : Nat → Nat)
    {L : Nat} {r : Fin K} {h : Nat}
    (hm : MatchesHist hK I emSeq rightAnc L r h)
    (hI : ∀ s, I s < 1023) (hE : ∀ s, emSeq s < 4) (hA : ∀ n, rightAnc n < 4) :
    MatchesHist hK I emSeq rightAnc (L + 1) (cycNext hK r)
      (pushTok h (packTok (rightAnc (I r)) (I (cycNext hK r)) (emSeq r))) := by
  set tk := packTok (rightAnc (I r)) (I (cycNext hK r)) (emSeq r)
  have htk_lt : tk < tokBase := packTok_lt (hA _) (hI _) (hE _)
  have htk_eq : tk = cycTok hK I emSeq rightAnc (cycNext hK r) := by
    dsimp only [tk, cycTok]; rw [cycPrev_cycNext]
  constructor
  · dsimp only [pushTok]
    rw [Nat.mul_comm h tokBase, Nat.mul_add_mod, Nat.mod_eq_of_lt htk_lt, htk_eq]
  · dsimp only [pushTok]
    rw [Nat.mul_comm h tokBase, Nat.mul_add_div (by decide : 0 < tokBase),
        Nat.div_eq_of_lt htk_lt, Nat.add_zero, cycPrev_cycNext]
    exact hm

/-- **Unconditional Suffix-Truncation Lemma:**
If `h` matches the last `L_big` cyclic tokens at `r`, then for ANY `L_small ≤ L_big`,
`h % tokBase ^ L_small` matches the last `L_small` cyclic tokens at `r`! -/
lemma matchesHist_mod_pow {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat) (rightAnc : Nat → Nat) :
    ∀ (L_small L_big : Nat) (r : Fin K) (h : Nat),
      L_small ≤ L_big →
      MatchesHist hK I emSeq rightAnc L_big r h →
      MatchesHist hK I emSeq rightAnc L_small r (h % tokBase ^ L_small)
  | 0, _, _, _, _, _ => by simp [MatchesHist, Nat.mod_one]
  | L_s + 1, 0, _, _, hle, _ => by omega
  | L_s + 1, L_b + 1, r, h, hle, ⟨hhead, htail⟩ => by
    constructor
    · have hpow : tokBase ^ (L_s + 1) = tokBase * tokBase ^ L_s := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mod_mul_right_mod]
      exact hhead
    · have hdiv : (h % tokBase ^ (L_s + 1)) / tokBase = (h / tokBase) % tokBase ^ L_s := by
        rw [Nat.pow_succ, Nat.mul_comm (tokBase ^ L_s) tokBase,
            Nat.mod_mul_right_div_self]
      rw [hdiv]
      exact matchesHist_mod_pow hK I emSeq rightAnc L_s L_b (cycPrev hK r) (h / tokBase) (by omega) htail

/-! ## Section 3: Forbidden Rule Specification & Suffix-Match Bridge -/

/-- A certified forbidden rule `(la, nodes, ems, ra)` (`la, ra ∈ {0=none, 1=tri4, 2=m1}`). -/
structure RuleSpec where
  la : Nat
  nodes : List Nat
  ems : List Nat
  ra : Nat
  deriving Repr, DecidableEq

/-- Exact cyclic occurrence of `rule` ending at cyclic position `r_end : Fin K`. -/
def RuleOccursEndingAt {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat)
    (rightAnc leftAnc : Nat → Nat) (r_end : Fin K) (rule : RuleSpec) : Prop :=
  1 ≤ rule.nodes.length ∧
  rule.ems.length + 1 = rule.nodes.length ∧
  (rule.ra = 0 ∨ leftAnc (I (cycNext hK r_end)) = rule.ra) ∧
  let r0 := Nat.iterate (cycPrev hK) (rule.nodes.length - 1) r_end
  (rule.la = 0 ∨ rightAnc (I (cycPrev hK r0)) = rule.la) ∧
  (∀ j : Nat, (hj : j < rule.nodes.length) → I (cycShift hK r0 j) = rule.nodes[j]) ∧
  (∀ j : Nat, (hj : j < rule.ems.length) → emSeq (cycShift hK r0 j) = rule.ems[j])

/-- Clean newest-to-oldest suffix matcher on packed history `h` (`L ≥ nodes.length`). -/
def matchRuleHistRev (la : Nat) : Nat → List Nat → List Nat → Bool
  | h, [n0], [] =>
    let tk := h % tokBase
    decide (tokNode tk = n0) && decide (la = 0 ∨ tokAnc tk = la)
  | h, n :: nrest, e :: erest =>
    let tk := h % tokBase
    decide (tokNode tk = n) && decide (tokEm tk = e) &&
      matchRuleHistRev la (h / tokBase) nrest erest
  | _, _, _ => false

def matchRuleHist (rule : RuleSpec) (L h : Nat) : Bool :=
  decide (1 ≤ rule.nodes.length ∧ rule.nodes.length ≤ L ∧ rule.ems.length + 1 = rule.nodes.length) &&
  matchRuleHistRev rule.la h rule.nodes.reverse rule.ems.reverse

lemma cycShift_cycPrev {K : ℕ} (hK : 0 < K) (r : Fin K) (j : Nat) :
    cycShift hK (cycPrev hK r) (j + 1) = cycShift hK r j := by
  ext; dsimp only [cycShift, cycPrev]
  have hr := r.isLt
  rcases eq_or_ne r.val 0 with h0 | hne
  · rw [h0, show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega : K - 1 < K),
      show K - 1 + (j + 1) = j + K by omega, Nat.add_mod_right, Nat.zero_add]
  · rw [show r.val + K - 1 = (r.val - 1) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r.val - 1 < K), show r.val - 1 + (j + 1) = r.val + j by omega]

lemma cycShift_zero {K : ℕ} (hK : 0 < K) (r : Fin K) : cycShift hK r 0 = r := by
  ext; dsimp only [cycShift]; simp [Nat.mod_eq_of_lt r.isLt]

lemma cycShift_iter_cycPrev {K : ℕ} (hK : 0 < K) :
    ∀ (m : Nat) (x : Fin K), cycShift hK (Nat.iterate (cycPrev hK) m x) m = x
  | 0, x => cycShift_zero hK x
  | m + 1, x => by
    rw [Function.iterate_succ_apply', cycShift_cycPrev, cycShift_iter_cycPrev hK m x]

private lemma matchRuleHistRev_sound {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat)
    (rightAnc : Nat → Nat)
    (hI : ∀ s, I s < 1023) (hE : ∀ s, emSeq s < 4) (hA : ∀ n, rightAnc n < 4)
    (la : Nat) :
    ∀ (nsRev esRev : List Nat) (L : Nat) (r_end : Fin K) (h : Nat),
      1 ≤ nsRev.length →
      nsRev.length ≤ L →
      esRev.length + 1 = nsRev.length →
      MatchesHist hK I emSeq rightAnc L r_end h →
      matchRuleHistRev la h nsRev esRev = true →
      let r0 := Nat.iterate (cycPrev hK) (nsRev.length - 1) r_end
      (la = 0 ∨ rightAnc (I (cycPrev hK r0)) = la) ∧
      (∀ j : Nat, (hj : j < nsRev.length) →
        I (cycShift hK r0 j) = nsRev[nsRev.length - 1 - j]'(by omega)) ∧
      (∀ j : Nat, (hj : j < esRev.length) →
        emSeq (cycShift hK r0 j) = esRev[esRev.length - 1 - j]'(by omega))
  | [], _, _, _, _, h1, _, _, _, _ => by simp at h1
  | [n0], [], L, r_end, h, _, hL, _, hm, hok => by
    cases L with
    | zero => omega
    | succ L' =>
      obtain ⟨hhead, _⟩ := hm
      dsimp only [matchRuleHistRev] at hok
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
      rw [hhead, cycTok, tokNode_pack (hA _) (hE _), tokAnc_pack (hA _) (hE _)] at hok
      refine ⟨hok.2, fun j hj => ?_, fun j hj => by simp at hj⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simp [cycShift_zero, hok.1]
  | [_], _ :: _, _, _, _, _, _, he, _, _ => by simp at he
  | _ :: _ :: _, [], _, _, _, _, _, he, _, _ => by simp at he
  | n :: n2 :: nrest, e :: erest, L, r_end, h, _, hL, he, hm, hok => by
    cases L with
    | zero => simp at hL
    | succ L' =>
      obtain ⟨hhead, htail⟩ := hm
      dsimp only [matchRuleHistRev] at hok
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨hnode, hem⟩, hrec⟩ := hok
      rw [hhead, cycTok, tokNode_pack (hA _) (hE _)] at hnode
      rw [hhead, cycTok, tokEm_pack (hE _)] at hem
      have ih := matchRuleHistRev_sound hK I emSeq rightAnc hI hE hA la
        (n2 :: nrest) erest L' (cycPrev hK r_end) (h / tokBase)
        (by simp) (by simp at hL ⊢; omega) (by simp at he ⊢; omega) htail hrec
      have hr0_eq : Nat.iterate (cycPrev hK) ((n :: n2 :: nrest).length - 1) r_end =
          Nat.iterate (cycPrev hK) ((n2 :: nrest).length - 1) (cycPrev hK r_end) := by
        have hlen : (n :: n2 :: nrest).length - 1 = ((n2 :: nrest).length - 1) + 1 := by simp
        rw [hlen, Function.iterate_succ_apply]
      obtain ⟨hla, hns, hes⟩ := ih
      refine ⟨by rw [hr0_eq]; exact hla, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hr0_eq]
        by_cases hlast : j < (n2 :: nrest).length
        · have h1 := hns j hlast
          have hidx : (n :: n2 :: nrest).length - 1 - j = ((n2 :: nrest).length - 1 - j) + 1 := by
            simp at hlast ⊢; omega
          simp only [hidx, List.getElem_cons_succ]
          exact h1
        · have hj_eq : j = (n2 :: nrest).length := by simp at hj hlast ⊢; omega
          have hidx0 : (n :: n2 :: nrest).length - 1 - j = 0 := by simp [hj_eq]
          simp only [hidx0, List.getElem_cons_zero]
          have hshift_eq : cycShift hK (Nat.iterate (cycPrev hK) ((n2 :: nrest).length - 1) (cycPrev hK r_end)) j = r_end := by
            have h1 : j = ((n2 :: nrest).length - 1) + 1 := by
              have hlen : (n2 :: nrest).length = nrest.length + 1 := rfl
              omega
            rw [h1, ← Function.iterate_succ_apply (cycPrev hK), cycShift_iter_cycPrev]
          rw [hshift_eq]; exact hnode
      · rw [hr0_eq]
        by_cases hlast : j < erest.length
        · have h1 := hes j hlast
          have hidx : (e :: erest).length - 1 - j = (erest.length - 1 - j) + 1 := by
            simp at hlast ⊢; omega
          simp only [hidx, List.getElem_cons_succ]
          exact h1
        · have hj_eq : j = erest.length := by simp at hj hlast ⊢; omega
          have hidx0 : (e :: erest).length - 1 - j = 0 := by simp [hj_eq]
          simp only [hidx0, List.getElem_cons_zero]
          have hlen_eq : erest.length = (n2 :: nrest).length - 1 := by simp at he ⊢; omega
          rw [hj_eq, hlen_eq, cycShift_iter_cycPrev]; exact hem

/-- Soundness of `matchRuleHist`: whenever `matchRuleHist rule L h = true` and `MatchesHist L r_end h`
plus `ra` matches `leftAnc (I (cycNext r_end))`, `RuleOccursEndingAt r_end rule` holds! -/
theorem matchRuleHist_sound {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (hI : ∀ s, I s < 1023) (hE : ∀ s, emSeq s < 4) (hA : ∀ n, rightAnc n < 4)
    {L : Nat} {r_end : Fin K} {h : Nat} {rule : RuleSpec}
    (hm : MatchesHist hK I emSeq rightAnc L r_end h)
    (hok : matchRuleHist rule L h = true)
    (hra : rule.ra = 0 ∨ leftAnc (I (cycNext hK r_end)) = rule.ra) :
    RuleOccursEndingAt hK I emSeq rightAnc leftAnc r_end rule := by
  unfold matchRuleHist at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, hL, he⟩, hrev⟩ := hok
  have hsound := matchRuleHistRev_sound hK I emSeq rightAnc hI hE hA rule.la
    rule.nodes.reverse rule.ems.reverse L r_end h
    (by simp [h1]) (by simp [hL]) (by simp [he]) hm hrev
  obtain ⟨hla, hns, hes⟩ := hsound
  refine ⟨h1, he, hra, ?_, ?_, ?_⟩
  · simpa using hla
  · intro j hj
    have h1' := hns j (by simpa using hj)
    have hjj : rule.nodes.length - 1 - (rule.nodes.length - 1 - j) = j := by omega
    simp only [List.length_reverse, List.getElem_reverse, hjj] at h1'
    exact h1'
  · intro j hj
    have h1' := hes j (by simpa using hj)
    have hjj : rule.ems.length - 1 - (rule.ems.length - 1 - j) = j := by omega
    simp only [List.length_reverse, List.getElem_reverse, hjj] at h1'
    exact h1'

/-! ## Section 4: Master Pigeonhole-Revolution Automaton Soundness Theorem -/

/-- Transition outcome of a verified finite-state certificate on `(u, j, em)`. -/
inductive StepOutcome where
  | live (v : Nat) : StepOutcome
  | deadAtPrev (rule : RuleSpec) : StepOutcome
  | deadAtCurr (rule : RuleSpec) : StepOutcome

/-- **Master Automaton Certificate Contradiction (`automaton_cert_contradiction`):**
Given a finite automaton on `V` states (`V ≥ 1`) with `startState`, `stateLen`, `stateHist`, `phi`,
such that on every cyclic step `(u, I (cycNext r), emSeq r)` the certificate yields either:
- a verified **live** state `v < V` preserving `MatchesHist` and satisfying `stepW r + phi u ≤ phi v`, OR
- a verified **dead** witness rule `rule ∈ ActiveRules` (either at `r` or at `cycNext r`),
and `(I, emSeq)` satisfies global Gauss-Bonnet `3600 ≤ ∑ r, stepW r` while avoiding every rule in
`ActiveRules`, then **`False`**! -/
theorem automaton_cert_contradiction
    {K V : ℕ} (hK : 0 < K) (_hV : 0 < V)
    (I emSeq : Fin K → Nat) (rightAnc leftAnc : Nat → Nat)
    (stepW : Fin K → ℤ)
    (hgb : 3600 ≤ ∑ r : Fin K, stepW r)
    (ActiveRule : RuleSpec → Prop)
    (havoid : ∀ (r_end : Fin K) (rule : RuleSpec),
      ActiveRule rule → ¬ RuleOccursEndingAt hK I emSeq rightAnc leftAnc r_end rule)
    (startState : Nat → Nat)
    (hstart_lt : ∀ i, startState i < V)
    (stateLen stateHist : Nat → Nat)
    (hstart_hist : ∀ i, stateLen (startState i) = 0 ∧ stateHist (startState i) = 0)
    (phi : Nat → ℤ)
    (step : Nat → Fin K → StepOutcome)
    (hstep_sound : ∀ (u : Nat) (_hu : u < V) (r : Fin K),
      MatchesHist hK I emSeq rightAnc (stateLen u) r (stateHist u) →
      match step u r with
      | .live v =>
          v < V ∧
          MatchesHist hK I emSeq rightAnc (stateLen v) (cycNext hK r) (stateHist v) ∧
          stepW r + phi u ≤ phi v
      | .deadAtPrev rule =>
          ActiveRule rule ∧ RuleOccursEndingAt hK I emSeq rightAnc leftAnc r rule
      | .deadAtCurr rule =>
          ActiveRule rule ∧ RuleOccursEndingAt hK I emSeq rightAnc leftAnc (cycNext hK r) rule) :
    False := by
  -- Helper: advance one single step, guaranteed to stay live because ActiveRule is avoided!
  have hlive_step : ∀ (u : Nat) (hu : u < V) (r : Fin K),
      MatchesHist hK I emSeq rightAnc (stateLen u) r (stateHist u) →
      ∃ v : Nat, v < V ∧
        MatchesHist hK I emSeq rightAnc (stateLen v) (cycNext hK r) (stateHist v) ∧
        stepW r + phi u ≤ phi v := by
    intro u hu r hm
    have hs := hstep_sound u hu r hm
    cases hst : step u r with
    | live v => rw [hst] at hs; exact ⟨v, hs⟩
    | deadAtPrev rule => rw [hst] at hs; exact (havoid r rule hs.1 hs.2).elim
    | deadAtCurr rule => rw [hst] at hs; exact (havoid (cycNext hK r) rule hs.1 hs.2).elim
  -- Advance one full revolution of length K from r = ⟨0, hK⟩ back to ⟨0, hK⟩!
  have hrev_step : ∀ (u : Nat) (hu : u < V),
      MatchesHist hK I emSeq rightAnc (stateLen u) ⟨0, hK⟩ (stateHist u) →
      ∃ v : Nat, v < V ∧
        MatchesHist hK I emSeq rightAnc (stateLen v) ⟨0, hK⟩ (stateHist v) ∧
        (∑ r : Fin K, stepW r) + phi u ≤ phi v := by
    intro u0 hu0 hm0
    have hwalk : ∀ (m : Nat) (hmK : m ≤ K),
        ∃ u : Nat, u < V ∧
          MatchesHist hK I emSeq rightAnc (stateLen u) ⟨m % K, Nat.mod_lt _ hK⟩ (stateHist u) ∧
          (∑ j ∈ Finset.range m, stepW ⟨j % K, Nat.mod_lt _ hK⟩) + phi u0 ≤ phi u := by
      intro m
      induction m with
      | zero =>
        intro _; refine ⟨u0, hu0, ?_, by simp⟩
        simpa [Nat.zero_mod] using hm0
      | succ m' ih =>
        intro hmK
        obtain ⟨u, hu, hm, hpot⟩ := ih (by omega)
        set rcur : Fin K := ⟨m' % K, Nat.mod_lt _ hK⟩
        obtain ⟨v, hv, hmv, hvpot⟩ := hlive_step u hu rcur hm
        have hnext_eq : cycNext hK rcur = ⟨(m' + 1) % K, Nat.mod_lt _ hK⟩ := by
          ext; dsimp only [cycNext, rcur]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext_eq] at hmv
        refine ⟨v, hv, hmv, ?_⟩
        rw [Finset.sum_range_succ]
        linarith
    obtain ⟨v, hv, hmv, hpot⟩ := hwalk K le_rfl
    have hK0 : (⟨K % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨0, hK⟩ := by ext; simp
    rw [hK0] at hmv
    have hsum_eq : ∑ j ∈ Finset.range K, stepW ⟨j % K, Nat.mod_lt _ hK⟩ = ∑ r : Fin K, stepW r := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => stepW ⟨j % K, Nat.mod_lt _ hK⟩) K]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; ext; exact Nat.mod_eq_of_lt r.isLt
    rw [hsum_eq] at hpot
    exact ⟨v, hv, hmv, hpot⟩
  -- Iterate full revolutions V + 1 times to build a sequence s : Fin (V + 1) → Fin V!
  let S := { u : Fin V // MatchesHist hK I emSeq rightAnc (stateLen u.val) ⟨0, hK⟩ (stateHist u.val) }
  let r0 : Fin K := ⟨0, hK⟩
  have hinit_mh : MatchesHist hK I emSeq rightAnc (stateLen (startState (I r0))) r0 (stateHist (startState (I r0))) := by
    obtain ⟨hl, hh⟩ := hstart_hist (I r0)
    rw [hl, hh]; exact matchesHist_zero hK I emSeq rightAnc r0
  let s0 : S := ⟨⟨startState (I r0), hstart_lt (I r0)⟩, hinit_mh⟩
  let nextS : S → S := fun x =>
    let hex := hrev_step x.1.val x.1.isLt x.2
    ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, (Classical.choose_spec hex).2.1⟩
  have hnextS_pot : ∀ x : S, (∑ r : Fin K, stepW r) + phi x.1.val ≤ phi (nextS x).1.val := fun x =>
    (Classical.choose_spec (hrev_step x.1.val x.1.isLt x.2)).2.2
  let seq : Nat → S := fun n => Nat.iterate nextS n s0
  have hseq_pot : ∀ (a d : Nat), ((d : ℤ) * ∑ r : Fin K, stepW r) + phi (seq a).1.val ≤ phi (seq (a + d)).1.val := by
    intro a d
    induction d with
    | zero => simp
    | succ d' ih =>
      have h1 := hnextS_pot (seq (a + d'))
      have heq : seq (a + (d' + 1)) = nextS (seq (a + d')) := by
        dsimp only [seq]
        rw [show a + (d' + 1) = (a + d') + 1 by omega, Function.iterate_succ_apply']
      rw [heq]
      push_cast
      linarith
  -- Pigeonhole on Fin (V + 1) → Fin V!
  have hcard : Fintype.card (Fin V) < Fintype.card (Fin (V + 1)) := by simp
  obtain ⟨i, j, hij, heq_val⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (V + 1) => (seq k.val).1) hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq_val.symm (by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega)
  set d := j.val - i.val
  have hd_pos : 0 < d := by omega
  have hpot := hseq_pot i.val d
  have hadd : i.val + d = j.val := by omega
  rw [hadd, show (seq j.val).1.val = (seq i.val).1.val from congrArg Fin.val heq_val.symm] at hpot
  have hsum_pos : (0 : ℤ) < (d : ℤ) * ∑ r : Fin K, stepW r := by
    have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
    nlinarith
  linarith

end Erdos1066.Lower19_72.CertCheck
