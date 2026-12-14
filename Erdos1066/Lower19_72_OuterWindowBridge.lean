module

public import Erdos1066.Lower19_72_OuterCornerGeo

@[expose] public section

/-!
# Window Non-Wraparound, Multi-Interval Pool Induction, & End-to-End Automaton Bridge (`19 / 72`)

Zero-`sorry`, zero-`native_decide` master coordination module linking:
- `OuterDecomp.sum_stepW_ge_3600` (`3600 ≤ ∑ r, stepW r`),
- `OuterModel.gauss_bonnet_no_wraparound` (`k + 4 ≤ numIntervals C`),
- `OuterWindow.window_deg3_vert_inj` (pairwise distinctness of window degree-3 anchors),
- `DPEval.JuncFrontier` / `JuncPool` / `SoundJuncPool` (multi-interval DP pool induction),
- `CertCheck.automaton_cert_contradiction` (finite-state potential telescoping contradiction),
- `OuterWindow.lower_19_72_all_of_no_counterexample` (all three public theorems on `Erdos1066.g`)!
-/

namespace Erdos1066.Lower19_72.OuterWindowBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterWindow
open Erdos1066.Lower19_72.OuterClose

/-! ## Section 1: Cyclic Index Arithmetic for `RuleOccursEndingAt` -/

lemma cycShift_add {K : ℕ} (hK : 0 < K) (r : Fin K) (a b : ℕ) :
    cycShift hK (cycShift hK r a) b = cycShift hK r (a + b) := by
  ext; dsimp only [cycShift]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma cycNext_eq_cycShift_one {K : ℕ} (hK : 0 < K) (r : Fin K) :
    cycNext hK r = cycShift hK r 1 := by
  ext; rfl

lemma cycShift_r0_end {K : ℕ} (hK : 0 < K) (rEnd : Fin K) {k : ℕ} (_hk : 1 ≤ k) :
    cycShift hK (Nat.iterate (cycPrev hK) (k - 1) rEnd) (k - 1) = rEnd :=
  cycShift_iter_cycPrev hK (k - 1) rEnd

lemma cycShift_r0_next_end {K : ℕ} (hK : 0 < K) (rEnd : Fin K) {k : ℕ} (hk : 1 ≤ k) :
    cycShift hK (Nat.iterate (cycPrev hK) (k - 1) rEnd) k = cycNext hK rEnd := by
  have h1 := cycShift_add hK (Nat.iterate (cycPrev hK) (k - 1) rEnd) (k - 1) 1
  rw [show k - 1 + 1 = k by omega, cycShift_r0_end hK rEnd hk, ← cycNext_eq_cycShift_one] at h1
  exact h1.symm

lemma cycShift_prev_r0_add_one {K : ℕ} (hK : 0 < K) (r0 : Fin K) (j : ℕ) :
    cycShift hK (cycPrev hK r0) (j + 1) = cycShift hK r0 j :=
  cycShift_cycPrev hK r0 j

/-! ## Section 2: Outer-Boundary Discharging Assignment & Non-Wraparound Theorem -/

/-- A discrete interval-discharging assignment on `C : OuterBoundary M.X` with verified per-interval
curvature dominance (`intervalTurn C r ≤ (W_node (I r) + w_e r) * (π / 1800)`). -/
structure OuterAssignment (M : MinimalCounterexample19_72) (C : OuterBoundary M.X) where
  I : Fin (numIntervals C) → Nat
  emSeq : Fin (numIntervals C) → Nat
  rightAnc : Nat → Nat
  leftAnc : Nat → Nat
  W_node : Nat → ℤ
  w_e : Fin (numIntervals C) → ℤ
  hI_lt : ∀ r, I r < 1023
  hE_lt : ∀ r, emSeq r < 4
  hR_lt : ∀ n, rightAnc n < 4
  hW_lo : ∀ r, -900 ≤ W_node (I r)
  hW_hi : ∀ r, W_node (I r) ≤ 600
  hwe_le : ∀ r, w_e r ≤ 0
  hturn_sum : ∑ r : Fin (numIntervals C), intervalTurn C r ≤
    ∑ r : Fin (numIntervals C), ((W_node (I r) + w_e r : ℤ) : ℝ) * (Real.pi / 1800)

/-- Automatic global Gauss-Bonnet sum `3600 ≤ ∑ r, (W_node (I r) + w_e r)` for any `OuterAssignment`. -/
theorem OuterAssignment.gb_sum_ge_3600 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    (A : OuterAssignment M C) :
    3600 ≤ ∑ r : Fin (numIntervals C), (A.W_node (A.I r) + A.w_e r) :=
  sum_stepW_ge_3600 C (fun r => A.W_node (A.I r) + A.w_e r) (by
    rw [Int.cast_sum, Finset.sum_mul]
    exact A.hturn_sum)

/-- Automatic Gauss-Bonnet non-wraparound (`k + 4 ≤ numIntervals C`) for ANY rule occurrence of
length `1 ≤ k ≤ 7` with node-weight sum `≤ 1200`! -/
theorem OuterAssignment.rule_no_wraparound {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    (A : OuterAssignment M C) {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq A.rightAnc A.leftAnc rEnd rule)
    (hk_hi : rule.nodes.length ≤ 7)
    (hW_sum : (rule.nodes.map A.W_node).sum ≤ 1200) :
    rule.nodes.length + 4 ≤ numIntervals C := by
  have hK6 : 6 ≤ numIntervals C := numIntervals_ge_six C
  set k := rule.nodes.length
  set r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (k - 1) rEnd
  have hgb := A.gb_sum_ge_3600
  have hrule_W : (∑ j ∈ Finset.range k, A.W_node (A.I (cycShift (numIntervals_pos C) r0 j))) +
      (∑ j ∈ Finset.range (k - 1), A.w_e (cycShift (numIntervals_pos C) r0 j)) ≤ 1200 := by
    have hsum_eq : ∑ j ∈ Finset.range k, A.W_node (A.I (cycShift (numIntervals_pos C) r0 j)) =
        (rule.nodes.map A.W_node).sum := by
      have h1 : ∑ j ∈ Finset.range k, A.W_node (A.I (cycShift (numIntervals_pos C) r0 j)) =
          ∑ j : Fin k, A.W_node (A.I (cycShift (numIntervals_pos C) r0 j.val)) :=
        (Fin.sum_univ_eq_sum_range _ k).symm
      rw [h1]
      have h2 : ∑ j : Fin k, A.W_node (A.I (cycShift (numIntervals_pos C) r0 j.val)) =
          ∑ j : Fin k, A.W_node rule.nodes[j.val] := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hocc.2.2.2.2.1 j.val j.isLt]
      have h3 : ∑ j : Fin k, A.W_node rule.nodes[j.val] =
          ∑ j ∈ Finset.range k, if hj : j < k then A.W_node rule.nodes[j] else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [h2, h3]
      have hlist : ∀ (l : List Nat),
          (∑ j ∈ Finset.range l.length, if hj : j < l.length then A.W_node l[j] else 0) =
            (l.map A.W_node).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          have htl : ∑ j ∈ Finset.range tl.length,
              (if hj : j + 1 < tl.length + 1 then A.W_node (a :: tl)[j + 1] else 0) =
              ∑ j ∈ Finset.range tl.length,
              (if hj : j < tl.length then A.W_node tl[j] else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjlt : j < tl.length := Finset.mem_range.mp hj
            have hjlt1 : j + 1 < tl.length + 1 := by omega
            simp [hjlt, hjlt1]
          rw [htl, ih]; ring
      exact hlist rule.nodes
    have hwe_nonpos : ∑ j ∈ Finset.range (k - 1), A.w_e (cycShift (numIntervals_pos C) r0 j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => A.hwe_le _
    linarith
  exact gauss_bonnet_no_wraparound hK6 hocc.1 hk_hi
    (fun r => A.W_node (A.I r)) A.w_e A.hW_lo A.hW_hi A.hwe_le hgb r0 hrule_W

/-! ## Section 3: Multi-Interval Pool Induction Along a Matched Window -/

/-- Generic multi-step induction for a sequence of `k` interval transitions `F 0 → F 1 → ... → F k`
and corresponding executable DP pools `P 0 → P 1 → ... → P k`:
if `SoundJuncPool (F 0) (P 0)` and each step `t < k` preserves `SoundJuncPool`, then
`SoundJuncPool (F k) (P k)`! -/
theorem window_pool_induction {M : MinimalCounterexample19_72} (k : ℕ)
    (F : ℕ → JuncFrontier M) (P : ℕ → JuncPool)
    (h0 : SoundJuncPool (F 0) (P 0))
    (hstep : ∀ t < k, SoundJuncPool (F t) (P t) → SoundJuncPool (F (t + 1)) (P (t + 1))) :
    SoundJuncPool (F k) (P k) := by
  induction k with
  | zero => exact h0
  | succ m ih => exact hstep m (Nat.lt_succ_self m) (ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht)))

/-! ## Section 4: Master End-to-End `19 / 72` Theorem from Any Verified Outer Automaton -/

/-- **Master End-to-End `19/72` Theorem from a Verified Self-Certifying Automaton:**
If every `MinimalCounterexample19_72` (`M`) with `OuterBoundary M.X` (`C`) admits an
`OuterAssignment M C` together with a self-certifying finite-state potential automaton (`V ≥ 1`)
whose active dead-transition rules are all avoided on `A`, then ALL THREE public lower bounds on
`Erdos1066.g` hold unconditionally! -/
theorem lower_19_72_of_outer_automaton
    (hcert : ∀ (M : MinimalCounterexample19_72) (C : OuterBoundary M.X),
      ∃ (A : OuterAssignment M C) (V : ℕ) (_hV : 0 < V)
        (ActiveRule : RuleSpec → Prop)
        (startState stateLen stateHist : Nat → Nat)
        (phi : Nat → ℤ) (step : Nat → Fin (numIntervals C) → StepOutcome),
        (∀ rEnd rule, ActiveRule rule →
          ¬ RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq A.rightAnc A.leftAnc rEnd rule) ∧
        (∀ i, startState i < V) ∧
        (∀ i, stateLen (startState i) = 0 ∧ stateHist (startState i) = 0) ∧
        (∀ (u : Nat) (_hu : u < V) (r : Fin (numIntervals C)),
          MatchesHist (numIntervals_pos C) A.I A.emSeq A.rightAnc (stateLen u) r (stateHist u) →
          match step u r with
          | .live v =>
              v < V ∧
              MatchesHist (numIntervals_pos C) A.I A.emSeq A.rightAnc (stateLen v)
                (cycNext (numIntervals_pos C) r) (stateHist v) ∧
              (A.W_node (A.I r) + A.w_e r) + phi u ≤ phi v
          | .deadAtPrev rule =>
              ActiveRule rule ∧
              RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq A.rightAnc A.leftAnc r rule
          | .deadAtCurr rule =>
              ActiveRule rule ∧
              RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq A.rightAnc A.leftAnc
                (cycNext (numIntervals_pos C) r) rule)) :
    (∀ n : ℕ, (19 * n + 71) / 72 ≤ g n) ∧
    (∀ n : ℕ, 19 * n ≤ 72 * g n) ∧
    (∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)) := by
  apply lower_19_72_all_of_no_counterexample
  intro M C
  obtain ⟨A, V, hV, ActiveRule, startState, stateLen, stateHist, phi, step,
    havoid, hstart_lt, hstart_hist, hstep_sound⟩ := hcert M C
  exact automaton_cert_contradiction (numIntervals_pos C) hV A.I A.emSeq A.rightAnc A.leftAnc
    (fun r => A.W_node (A.I r) + A.w_e r) A.gb_sum_ge_3600 ActiveRule havoid
    startState hstart_lt stateLen stateHist hstart_hist phi step hstep_sound

end Erdos1066.Lower19_72.OuterWindowBridge
