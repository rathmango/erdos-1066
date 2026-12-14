module

public import Erdos1066.Lower19_72_OuterGeomChord

@[expose] public section

/-!
# Self-Certifying Pure-Kernel Node-Indexed Automaton Verifier (`19 / 72`)

Zero-`sorry`, zero-`native_decide` pure-kernel automaton verification engine bridging sharded
`NTree` transition certificates (`by rfl`) directly to `OuterWindow.lower_19_72_all_of_no_counterexample`!

Upgrades `CertCheck.automaton_cert_contradiction` to carry the node invariant `stateNode u = I r`
alongside `MatchesHist (stateLen u) r (stateHist u)`, matching the exact compact DFA `(au, i)` with
ZERO extra states and supporting all 5 self-certifying transition outcomes:
- `0` (`live v`): preserves `stateNode v = j`, `MatchesHist`, and `W_node j + we + phi u ≤ phi v`;
- `1` (`deadAtPrev rid`): matches active `rule` against `(stateLen u, stateHist u)` with `ra = leftAnc j`;
- `2` (`deadAtCurr rid`): matches active `rule` against `pushTok (stateHist u) (packTok (rightAnc i) j em)` with `ra = 0`;
- `3` (`deadLoc2 rid`): matches active length-2 `(0, [i, j], [em], 0)` rule directly from `stateNode u = i`;
- `4` (`deadMask1Right rid`): matches active length-1 `(0, [i], [], leftAnc j)` rule directly from `stateNode u = i`.
-/

namespace Erdos1066.Lower19_72.OuterCertVerifier

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterWindow
open Erdos1066.Lower19_72.OuterWindowBridge

/-! ## Section 1: Node-Indexed Pigeonhole Revolution Contradiction -/

/-- **Node-Indexed Master Automaton Contradiction (`automaton_cert_contradiction_with_node`):**
Same pigeonhole-revolution engine as `CertCheck.automaton_cert_contradiction`, additionally
threading `stateNode u = I r` so compact DFA states `(au, i)` verify `deadLoc2` and
`deadMask1Right` transitions even at `stateLen u = 0`! -/
theorem automaton_cert_contradiction_with_node
    {K V : ℕ} (hK : 0 < K) (_hV : 0 < V)
    (I emSeq : Fin K → Nat) (rightAnc leftAnc : Nat → Nat)
    (stepW : Fin K → ℤ)
    (hgb : 3600 ≤ ∑ r : Fin K, stepW r)
    (ActiveRule : RuleSpec → Prop)
    (havoid : ∀ (r_end : Fin K) (rule : RuleSpec),
      ActiveRule rule → ¬ RuleOccursEndingAt hK I emSeq rightAnc leftAnc r_end rule)
    (startState stateNode stateLen stateHist : Nat → Nat)
    (hstart_lt : ∀ i, i < 1023 → startState i < V)
    (hI_lt : ∀ r, I r < 1023)
    (hstart_inv : ∀ i, i < 1023 →
      stateNode (startState i) = i ∧ stateLen (startState i) = 0 ∧ stateHist (startState i) = 0)
    (phi : Nat → ℤ)
    (step : Nat → Fin K → StepOutcome)
    (hstep_sound : ∀ (u : Nat) (_hu : u < V) (r : Fin K),
      stateNode u = I r →
      MatchesHist hK I emSeq rightAnc (stateLen u) r (stateHist u) →
      match step u r with
      | .live v =>
          v < V ∧
          stateNode v = I (cycNext hK r) ∧
          MatchesHist hK I emSeq rightAnc (stateLen v) (cycNext hK r) (stateHist v) ∧
          stepW r + phi u ≤ phi v
      | .deadAtPrev rule =>
          ActiveRule rule ∧ RuleOccursEndingAt hK I emSeq rightAnc leftAnc r rule
      | .deadAtCurr rule =>
          ActiveRule rule ∧ RuleOccursEndingAt hK I emSeq rightAnc leftAnc (cycNext hK r) rule) :
    False := by
  have hlive_step : ∀ (u : Nat) (hu : u < V) (r : Fin K),
      stateNode u = I r →
      MatchesHist hK I emSeq rightAnc (stateLen u) r (stateHist u) →
      ∃ v : Nat, v < V ∧
        stateNode v = I (cycNext hK r) ∧
        MatchesHist hK I emSeq rightAnc (stateLen v) (cycNext hK r) (stateHist v) ∧
        stepW r + phi u ≤ phi v := by
    intro u hu r hnd hm
    have hs := hstep_sound u hu r hnd hm
    cases hst : step u r with
    | live v => rw [hst] at hs; exact ⟨v, hs⟩
    | deadAtPrev rule => rw [hst] at hs; exact (havoid r rule hs.1 hs.2).elim
    | deadAtCurr rule => rw [hst] at hs; exact (havoid (cycNext hK r) rule hs.1 hs.2).elim
  have hrev_step : ∀ (u : Nat) (hu : u < V),
      stateNode u = I ⟨0, hK⟩ →
      MatchesHist hK I emSeq rightAnc (stateLen u) ⟨0, hK⟩ (stateHist u) →
      ∃ v : Nat, v < V ∧
        stateNode v = I ⟨0, hK⟩ ∧
        MatchesHist hK I emSeq rightAnc (stateLen v) ⟨0, hK⟩ (stateHist v) ∧
        (∑ r : Fin K, stepW r) + phi u ≤ phi v := by
    intro u0 hu0 hnd0 hm0
    have hwalk : ∀ (m : Nat) (hmK : m ≤ K),
        ∃ u : Nat, u < V ∧
          stateNode u = I ⟨m % K, Nat.mod_lt _ hK⟩ ∧
          MatchesHist hK I emSeq rightAnc (stateLen u) ⟨m % K, Nat.mod_lt _ hK⟩ (stateHist u) ∧
          (∑ j ∈ Finset.range m, stepW ⟨j % K, Nat.mod_lt _ hK⟩) + phi u0 ≤ phi u := by
      intro m
      induction m with
      | zero =>
        intro _; refine ⟨u0, hu0, ?_, ?_, by simp⟩
        · simpa [Nat.zero_mod] using hnd0
        · simpa [Nat.zero_mod] using hm0
      | succ m' ih =>
        intro hmK
        obtain ⟨u, hu, hnd, hm, hpot⟩ := ih (by omega)
        set rcur : Fin K := ⟨m' % K, Nat.mod_lt _ hK⟩
        obtain ⟨v, hv, hndv, hmv, hvpot⟩ := hlive_step u hu rcur hnd hm
        have hnext_eq : cycNext hK rcur = ⟨(m' + 1) % K, Nat.mod_lt _ hK⟩ := by
          ext; dsimp only [cycNext, rcur]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext_eq] at hndv hmv
        refine ⟨v, hv, hndv, hmv, ?_⟩
        rw [Finset.sum_range_succ]; linarith
    obtain ⟨v, hv, hndv, hmv, hpot⟩ := hwalk K le_rfl
    have hK0 : (⟨K % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨0, hK⟩ := by ext; simp
    rw [hK0] at hndv hmv
    have hsum_eq : ∑ j ∈ Finset.range K, stepW ⟨j % K, Nat.mod_lt _ hK⟩ = ∑ r : Fin K, stepW r := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => stepW ⟨j % K, Nat.mod_lt _ hK⟩) K]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; ext; exact Nat.mod_eq_of_lt r.isLt
    rw [hsum_eq] at hpot
    exact ⟨v, hv, hndv, hmv, hpot⟩
  let S := { u : Fin V //
    stateNode u.val = I ⟨0, hK⟩ ∧
    MatchesHist hK I emSeq rightAnc (stateLen u.val) ⟨0, hK⟩ (stateHist u.val) }
  let r0 : Fin K := ⟨0, hK⟩
  have hinit := hstart_inv (I r0) (hI_lt r0)
  have hinit_mh : MatchesHist hK I emSeq rightAnc (stateLen (startState (I r0))) r0 (stateHist (startState (I r0))) := by
    rw [hinit.2.1, hinit.2.2]; exact matchesHist_zero hK I emSeq rightAnc r0
  let s0 : S := ⟨⟨startState (I r0), hstart_lt (I r0) (hI_lt r0)⟩, hinit.1, hinit_mh⟩
  let nextS : S → S := fun x =>
    let hex := hrev_step x.1.val x.1.isLt x.2.1 x.2.2
    ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩,
      (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2.1⟩
  have hnextS_pot : ∀ x : S, (∑ r : Fin K, stepW r) + phi x.1.val ≤ phi (nextS x).1.val := fun x =>
    (Classical.choose_spec (hrev_step x.1.val x.1.isLt x.2.1 x.2.2)).2.2.2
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
      rw [heq]; push_cast; linarith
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

/-! ## Section 2: Pure-Kernel Rule & Transition Record Verification (`by rfl`) -/

/-- LSB-indexed lookup trie for `Nat → RuleSpec` (`O(log R)` pure-kernel lookup). -/
inductive RuleTrie where
  | empty : RuleTrie
  | leaf (r : RuleSpec) : RuleTrie
  | branch (even odd : RuleTrie) : RuleTrie
  deriving Repr

def RuleTrie.get : RuleTrie → Nat → Option RuleSpec
  | .empty, _ => none
  | .leaf r, _ => some r
  | .branch e o, k => if k % 2 == 0 then e.get (k / 2) else o.get (k / 2)

/-- Direct soundness for a length-2 `(0, [i, j], [em], 0)` rule from `I r = i`, `I (cycNext r) = j`, `emSeq r = em`! -/
theorem ruleOccurs_deadLoc2 {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat)
    (rightAnc leftAnc : Nat → Nat) (r : Fin K) (rule : RuleSpec)
    (hla : rule.la = 0) (hra : rule.ra = 0)
    (hnodes : rule.nodes = [I r, I (cycNext hK r)])
    (hems : rule.ems = [emSeq r]) :
    RuleOccursEndingAt hK I emSeq rightAnc leftAnc (cycNext hK r) rule := by
  have hlen_n : rule.nodes.length = 2 := by rw [hnodes]; rfl
  have hlen_e : rule.ems.length = 1 := by rw [hems]; rfl
  have hr0 : Nat.iterate (cycPrev hK) (rule.nodes.length - 1) (cycNext hK r) = r := by
    rw [hlen_n]; simp [cycPrev_cycNext]
  refine ⟨by omega, by omega, Or.inl hra, ?_, ?_, ?_⟩
  · exact Or.inl hla
  · intro j hj
    rw [hr0]
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · simp [cycShift_zero, hnodes]
    · simp [cycNext_eq_cycShift_one, hnodes]
  · intro j hj
    rw [hr0]
    have hj0 : j = 0 := by omega
    subst hj0
    simp [cycShift_zero, hems]

/-- Direct soundness for a length-1 `(0, [i], [], ra)` mask rule at `r` from `I r = i` and `ra = leftAnc (I (cycNext r))`! -/
theorem ruleOccurs_deadMask1Right {K : ℕ} (hK : 0 < K) (I emSeq : Fin K → Nat)
    (rightAnc leftAnc : Nat → Nat) (r : Fin K) (rule : RuleSpec)
    (hla : rule.la = 0) (hra : rule.ra = 0 ∨ leftAnc (I (cycNext hK r)) = rule.ra)
    (hnodes : rule.nodes = [I r]) (hems : rule.ems = []) :
    RuleOccursEndingAt hK I emSeq rightAnc leftAnc r rule := by
  have hlen_n : rule.nodes.length = 1 := by rw [hnodes]; rfl
  have hlen_e : rule.ems.length = 0 := by rw [hems]; rfl
  have hr0 : Nat.iterate (cycPrev hK) (rule.nodes.length - 1) r = r := by
    rw [hlen_n]; rfl
  refine ⟨by omega, by omega, hra, Or.inl hla, ?_, ?_⟩
  · intro j hj
    rw [hr0]
    have hj0 : j = 0 := by omega
    subst hj0
    simp [cycShift_zero, hnodes]
  · intro j hj; omega

/-- Pure-kernel transition outcome checker for a single triple `(u, j, em)` with weight `we : Int`
and encoded outcome `(tag, payload)`:
- `tag = 0`: live transition to `v = payload`,
- `tag = 1`: `deadAtPrev` with rule ID `rid = payload`,
- `tag = 2`: `deadAtCurr` with rule ID `rid = payload`,
- `tag = 3`: `deadLoc2` with rule ID `rid = payload`,
- `tag = 4`: `deadMask1Right` with rule ID `rid = payload`. -/
def checkTransition
    (V : Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (ruleGet : Nat → Option RuleSpec)
    (u j em : Nat) (we : Int) (tag payload : Nat) : Bool :=
  let i := stateNode u
  let lu := stateLen u
  let hu := stateHist u
  match tag with
  | 0 =>
    let v := payload
    let lv := stateLen v
    let tk := packTok (rightAnc i) j em
    decide (v < V) &&
    decide (stateNode v = j) &&
    decide (lv ≤ lu + 1) &&
    decide (stateHist v = pushTok hu tk % tokBase ^ lv) &&
    decide (W_node j + we + phi u ≤ phi v)
  | 1 =>
    match ruleGet payload with
    | none => false
    | some rule =>
      matchRuleHist rule lu hu &&
      decide (rule.ra = 0 ∨ leftAnc j = rule.ra)
  | 2 =>
    match ruleGet payload with
    | none => false
    | some rule =>
      let tk := packTok (rightAnc i) j em
      matchRuleHist rule (lu + 1) (pushTok hu tk) &&
      decide (rule.ra = 0)
  | 3 =>
    match ruleGet payload with
    | none => false
    | some rule =>
      decide (rule.la = 0) && decide (rule.ra = 0) &&
      decide (rule.nodes = [i, j]) && decide (rule.ems = [em])
  | 4 =>
    match ruleGet payload with
    | none => false
    | some rule =>
      decide (rule.la = 0) &&
      decide (rule.ra = 0 ∨ leftAnc j = rule.ra) &&
      decide (rule.nodes = [i]) && decide (rule.ems = [])
  | _ => false

/-- Decode a verified `(tag, payload)` into a `StepOutcome`. -/
def decodeOutcome (ruleGet : Nat → Option RuleSpec) (tag payload : Nat) : StepOutcome :=
  match tag with
  | 0 => .live payload
  | 1 => .deadAtPrev ((ruleGet payload).getD ⟨0, [], [], 0⟩)
  | 2 => .deadAtCurr ((ruleGet payload).getD ⟨0, [], [], 0⟩)
  | 3 => .deadAtCurr ((ruleGet payload).getD ⟨0, [], [], 0⟩)
  | 4 => .deadAtPrev ((ruleGet payload).getD ⟨0, [], [], 0⟩)
  | _ => .live 0

/-- **Pure-Kernel Soundness of `checkTransition`:**
Whenever `checkTransition ... u j em we tag payload = true` holds (proved by `by rfl` in sharded
`NTree` batches!), `decodeOutcome ruleGet tag payload` satisfies the EXACT transition invariant of
`automaton_cert_contradiction_with_node`! -/
theorem checkTransition_sound
    {K V : ℕ} (hK : 0 < K)
    (I emSeq : Fin K → Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (w_e : Fin K → Int)
    (ruleGet : Nat → Option RuleSpec) (ActiveRule : RuleSpec → Prop)
    (hI_lt : ∀ s, I s < 1023) (hE_lt : ∀ s, emSeq s < 4) (hA_lt : ∀ n, rightAnc n < 4)
    (hrule_act : ∀ rid rule, ruleGet rid = some rule → ActiveRule rule)
    {u : Nat} {r : Fin K} {tag payload : Nat}
    (hnd : stateNode u = I r)
    (hm : MatchesHist hK I emSeq rightAnc (stateLen u) r (stateHist u))
    (hchk : checkTransition V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
      u (I (cycNext hK r)) (emSeq r) (w_e r) tag payload = true) :
    match decodeOutcome ruleGet tag payload with
    | .live v =>
        v < V ∧
        stateNode v = I (cycNext hK r) ∧
        MatchesHist hK I emSeq rightAnc (stateLen v) (cycNext hK r) (stateHist v) ∧
        (W_node (I (cycNext hK r)) + w_e r) + phi u ≤ phi v
    | .deadAtPrev rule =>
        ActiveRule rule ∧ RuleOccursEndingAt hK I emSeq rightAnc leftAnc r rule
    | .deadAtCurr rule =>
        ActiveRule rule ∧ RuleOccursEndingAt hK I emSeq rightAnc leftAnc (cycNext hK r) rule := by
  match tag with
  | 0 =>
    simp only [checkTransition, decodeOutcome] at hchk ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hvV, hvNd⟩, hvLen⟩, hvHist⟩, hpot⟩ := hchk
    refine ⟨hvV, hvNd, ?_, hpot⟩
    rw [hvHist, hnd]
    exact matchesHist_mod_pow hK I emSeq rightAnc (stateLen payload) (stateLen u + 1)
      (cycNext hK r) (pushTok (stateHist u) (packTok (rightAnc (I r)) (I (cycNext hK r)) (emSeq r)))
      hvLen (matchesHist_push hK I emSeq rightAnc hm hI_lt hE_lt hA_lt)
  | 1 =>
    simp only [checkTransition] at hchk
    cases hget : ruleGet payload with
    | none => simp [hget] at hchk
    | some rule =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [decodeOutcome, hget, Option.getD_some]
      exact ⟨hrule_act payload rule hget,
        matchRuleHist_sound hK I emSeq rightAnc leftAnc hI_lt hE_lt hA_lt hm hchk.1 hchk.2⟩
  | 2 =>
    simp only [checkTransition] at hchk
    cases hget : ruleGet payload with
    | none => simp [hget] at hchk
    | some rule =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [decodeOutcome, hget, Option.getD_some]
      rw [hnd] at hchk
      have hm' := matchesHist_push hK I emSeq rightAnc hm hI_lt hE_lt hA_lt
      exact ⟨hrule_act payload rule hget,
        matchRuleHist_sound hK I emSeq rightAnc leftAnc hI_lt hE_lt hA_lt hm' hchk.1 (Or.inl hchk.2)⟩
  | 3 =>
    simp only [checkTransition] at hchk
    cases hget : ruleGet payload with
    | none => simp [hget] at hchk
    | some rule =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [decodeOutcome, hget, Option.getD_some]
      rw [hnd] at hchk
      exact ⟨hrule_act payload rule hget,
        ruleOccurs_deadLoc2 hK I emSeq rightAnc leftAnc r rule hchk.1.1.1 hchk.1.1.2 hchk.1.2 hchk.2⟩
  | 4 =>
    simp only [checkTransition] at hchk
    cases hget : ruleGet payload with
    | none => simp [hget] at hchk
    | some rule =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [decodeOutcome, hget, Option.getD_some]
      rw [hnd] at hchk
      exact ⟨hrule_act payload rule hget,
        ruleOccurs_deadMask1Right hK I emSeq rightAnc leftAnc r rule hchk.1.1.1 hchk.1.1.2 hchk.1.2 hchk.2⟩
  | tag' + 5 =>
    simp only [checkTransition] at hchk; simp at hchk

/-! ## Section 3: Master End-to-End Theorem from Self-Certifying Automaton -/

/-- Note on step weight alignment: `∑ r, (W_node (I (cycNext r)) + w_e r) = ∑ r, (W_node (I r) + w_e r)`! -/
lemma sum_stepW_next_eq {K : ℕ} (hK : 0 < K) (W_node : Nat → ℤ) (I : Fin K → Nat) (w_e : Fin K → ℤ) :
    ∑ r : Fin K, (W_node (I (cycNext hK r)) + w_e r) = ∑ r : Fin K, (W_node (I r) + w_e r) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun r _ => cycNext hK r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    have := congrArg (cycPrev hK) hab
    rwa [cycPrev_cycNext, cycPrev_cycNext] at this
  · intro y _
    exact ⟨cycPrev hK y, Finset.mem_univ _, cycNext_cycPrev hK y⟩

/-- **Master End-to-End `19/72` Theorem from a Node-Indexed Self-Certifying Automaton (`selfCert_lower_19_72`):**
Plugs directly into `OuterWindow.lower_19_72_all_of_no_counterexample` to prove ALL THREE public
bounds on `Erdos1066.g`! -/
theorem selfCert_lower_19_72
    (V : ℕ) (hV : 0 < V)
    (rightAnc leftAnc startState stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → ℤ)
    (ruleGet : Nat → Option RuleSpec)
    (hstart_lt : ∀ i, i < 1023 → startState i < V)
    (hstart_inv : ∀ i, i < 1023 →
      stateNode (startState i) = i ∧ stateLen (startState i) = 0 ∧ stateHist (startState i) = 0)
    (hcert : ∀ (M : MinimalCounterexample19_72) (C : OuterBoundary M.X),
      ∃ (A : OuterAssignment M C),
        A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
        (∀ rid rule, ruleGet rid = some rule →
          ∀ rEnd, ¬ RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule) ∧
        (∀ (u : Nat) (_hu : u < V) (r : Fin (numIntervals C)),
          stateNode u = A.I r →
          ∃ tag payload : Nat,
            checkTransition V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
              u (A.I (cycNext (numIntervals_pos C) r)) (A.emSeq r) (A.w_e r) tag payload = true)) :
    (∀ n : ℕ, (19 * n + 71) / 72 ≤ g n) ∧
    (∀ n : ℕ, 19 * n ≤ 72 * g n) ∧
    (∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)) := by
  apply lower_19_72_all_of_no_counterexample
  intro M C
  obtain ⟨A, hrA, hlA, hWA, havoid_rid, htrans⟩ := hcert M C
  let ActiveRule : RuleSpec → Prop := fun rule => ∃ rid, ruleGet rid = some rule
  have hgb_next : 3600 ≤ ∑ r : Fin (numIntervals C), (W_node (A.I (cycNext (numIntervals_pos C) r)) + A.w_e r) := by
    rw [sum_stepW_next_eq (numIntervals_pos C) W_node A.I A.w_e, ← hWA]
    exact A.gb_sum_ge_3600
  have hR_lt : ∀ n, rightAnc n < 4 := hrA ▸ A.hR_lt
  classical
  let step : Nat → Fin (numIntervals C) → StepOutcome := fun u r =>
    if h : u < V ∧ stateNode u = A.I r then
      let hEx := htrans u h.1 r h.2
      let tag := Classical.choose hEx
      let payload := Classical.choose (Classical.choose_spec hEx)
      decodeOutcome ruleGet tag payload
    else .live 0
  apply automaton_cert_contradiction_with_node (numIntervals_pos C) hV A.I A.emSeq rightAnc leftAnc
    (fun r => W_node (A.I (cycNext (numIntervals_pos C) r)) + A.w_e r) hgb_next ActiveRule
    (fun rEnd rule ⟨rid, hrid⟩ => havoid_rid rid rule hrid rEnd)
    startState stateNode stateLen stateHist hstart_lt A.hI_lt hstart_inv phi step
  intro u hu r hnd hm
  have hstep_eq : step u r =
      decodeOutcome ruleGet (Classical.choose (htrans u hu r hnd))
        (Classical.choose (Classical.choose_spec (htrans u hu r hnd))) := by
    dsimp only [step]; simp only [hu, hnd, and_self, ↓reduceDIte]
  rw [hstep_eq]
  exact checkTransition_sound (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc stateNode
    stateLen stateHist W_node phi A.w_e ruleGet ActiveRule A.hI_lt A.hE_lt hR_lt
    (fun rid rule hrid => ⟨rid, hrid⟩) hnd hm
    (Classical.choose_spec (Classical.choose_spec (htrans u hu r hnd)))

end Erdos1066.Lower19_72.OuterCertVerifier
