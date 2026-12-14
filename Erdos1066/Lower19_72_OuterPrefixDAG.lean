module

public import Erdos1066.Lower19_72_OuterCertVerifier

@[expose] public section

/-!
# Prefix-DAG `poolLeBool` Rule-Refutation Verifier (`19 / 72`)

Zero-`sorry`, zero-`native_decide` pure-kernel Prefix-DAG rule-verification layer enabling 20×–50×
prefix sharing across all active `k = 1, 2, …, 6` forbidden rules:
1. **`juncPoolLeBool` & `SoundJuncPool.of_juncPoolLeBool`:**
   Unified sound pool domination on `JuncPool` (`DP13` and `DP14`).
2. **`PoolTrie` & `checkRulePath`:**
   Each active rule `rule : RuleSpec` is certified by a compact path of pool IDs
   `[pid_0, pid_1, ..., pid_k]` for every left-anchor specialization `la_a` (all `3` if `rule.la = 0`,
   else `[rule.la]`), verifying:
   - initial domination by `initStartPool la_a (nodeT0 nodes[0])`,
   - each single-interval DAG edge `(pid_t, nodes[t], em_in_t, em_out_t, t == 0, pid_{t+1})`,
   - right-anchor refutation `closeJuncPoolNonNeg (poolGet pid_k) tL_k ra_a = true` for every `ra_a`!
3. **`rulePathWitness_refutes`:**
   Directly drives `OuterCertRunner.outer_window_refutation` to prove
   `¬ RuleOccursEndingAt ... rEnd rule` from pure-kernel `checkRulePath = true` (`by rfl`)!
-/

namespace Erdos1066.Lower19_72.OuterPrefixDAG

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterCertRunner

/-! ## Section 1: Unified `JuncPool` Domination (`juncPoolLeBool`) -/

/-- Executable sound domination on `JuncPool`: `P_cert` is dominated by `P_exact`. -/
def juncPoolLeBool : JuncPool → JuncPool → Bool
  | .std P_cert, .std P_exact => poolLeBool DP13.leBool P_cert P_exact
  | .m1 P_cert, .m1 P_exact => poolLeBool DP14.leBool P_cert P_exact
  | _, _ => false

/-- Soundness of `juncPoolLeBool`: replacing `P_exact` by any `juncPoolLeBool`-dominated `P_cert`
preserves `SoundJuncPool F`. -/
theorem SoundJuncPool.of_juncPoolLeBool {M : MinimalCounterexample19_72} {F : JuncFrontier M}
    {P_cert P_exact : JuncPool}
    (hle : juncPoolLeBool P_cert P_exact = true) (hP : SoundJuncPool F P_exact) :
    SoundJuncPool F P_cert := by
  cases F with
  | std Fs =>
    cases P_exact with
    | m1 _ => exact False.elim hP
    | std Pe =>
      cases P_cert with
      | m1 _ => simp [juncPoolLeBool] at hle
      | std Pc => exact SoundPool13.of_poolLeBool hle hP
  | m1 Fm =>
    cases P_exact with
    | std _ => exact False.elim hP
    | m1 Pe =>
      cases P_cert with
      | std _ => simp [juncPoolLeBool] at hle
      | m1 Pc => exact SoundPoolM1Out.of_poolLeBool hle hP
  | m1In Fmi =>
    cases P_exact with
    | m1 _ => exact False.elim hP
    | std Pe =>
      cases P_cert with
      | m1 _ => simp [juncPoolLeBool] at hle
      | std Pc => exact SoundPoolM1In.of_poolLeBool hle hP

/-! ## Section 2: Prefix-DAG Pool Trie & Pure-Kernel Rule Path Checker -/

/-- LSB-indexed lookup trie storing `(pool, tL_out)` for each DAG pool ID. -/
inductive PoolTrie where
  | empty : PoolTrie
  | leaf (entry : JuncPool × Bool) : PoolTrie
  | branch (even odd : PoolTrie) : PoolTrie
  deriving Repr

def PoolTrie.get : PoolTrie → Nat → JuncPool × Bool
  | .empty, _ => (.std [], false)
  | .leaf e, _ => e
  | .branch e o, k => if k % 2 == 0 then e.get (k / 2) else o.get (k / 2)

/-- Pure-kernel check that a sequence of `k` interval steps along pool IDs `pids` (`length = k + 1`)
is supported by a verified DAG-edge predicate `edgeOK pid_in nid em_in em_out is_first pid_out`. -/
def checkPoolPathAux
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    (nodes ems pids : List Nat) (em_in : Nat) (is_first : Bool) : Bool :=
  match nodes, ems, pids with
  | [n0], [], [p0, p1] => edgeOK p0 n0 em_in 0 is_first p1
  | n0 :: n1 :: nrest, e0 :: erest, p0 :: p1 :: prest =>
      edgeOK p0 n0 em_in e0 is_first p1 &&
      checkPoolPathAux edgeOK (n1 :: nrest) erest (p1 :: prest) e0 false
  | _, _, _ => false

/-- Pure-kernel verification of a single left-anchor path `pids` for `rule : RuleSpec`:
1. `pids` has `k + 1` entries (`p0 :: _`),
2. `(poolGet p0)` is dominated by `initStartPool la_a (nodeT0 n0)` with matching `tL`,
3. Every step `t < k` passes `edgeOK`,
4. For every `ra_a` in `raList`, `closeJuncPoolNonNeg (poolGet pLast) tL_last ra_a = true`! -/
def checkRuleAnchorPath
    (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    (rule : RuleSpec) (la_a : Nat) (pids : List Nat) : Bool :=
  match rule.nodes, pids with
  | n0 :: _, p0 :: prest =>
    let init := initStartPool la_a (nodeT0 n0)
    let st0 := poolGet p0
    let stLast := poolGet ((p0 :: prest).getLast (by simp))
    let raList : List Nat := if rule.ra == 0 then [0, 1, 2] else [rule.ra]
    juncPoolLeBool st0.1 (.std init.1) &&
    decide (st0.2 = init.2) &&
    checkPoolPathAux edgeOK rule.nodes rule.ems (p0 :: prest) 0 true &&
    raList.all (fun ra_a => closeJuncPoolNonNeg stLast.1 stLast.2 ra_a)
  | _, _ => false

/-- Sound extraction of step-by-step `edgeOK` facts from `checkPoolPathAux = true`. -/
lemma checkPoolPathAux_sound
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool) :
    ∀ (nodes ems pids : List Nat) (em_in : Nat) (is_first : Bool),
      checkPoolPathAux edgeOK nodes ems pids em_in is_first = true →
      1 ≤ nodes.length ∧
      ems.length + 1 = nodes.length ∧
      pids.length = nodes.length + 1 ∧
      ∀ (t : Nat), t < nodes.length →
        let em_in_t := if t = 0 then em_in else ems.getD (t - 1) 0
        let em_out_t := if t + 1 < nodes.length then ems.getD t 0 else 0
        edgeOK (pids.getD t 0) (nodes.getD t 0) em_in_t em_out_t (decide (t = 0) && is_first)
          (pids.getD (t + 1) 0) = true
  | [], _, _, _, _, h => by simp [checkPoolPathAux] at h
  | [n0], [], [p0, p1], em_in, is_first, h => by
    simp only [checkPoolPathAux] at h
    refine ⟨by simp, by simp, by simp, fun t ht => ?_⟩
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    simpa using h
  | [n0], [], [], _, _, h => by simp [checkPoolPathAux] at h
  | [n0], [], [_], _, _, h => by simp [checkPoolPathAux] at h
  | [n0], [], _ :: _ :: _ :: _, _, _, h => by simp [checkPoolPathAux] at h
  | [_], _ :: _, _, _, _, h => by simp [checkPoolPathAux] at h
  | _ :: _ :: _, [], _, _, _, h => by simp [checkPoolPathAux] at h
  | _ :: _ :: _, _ :: _, [], _, _, h => by simp [checkPoolPathAux] at h
  | _ :: _ :: _, _ :: _, [_], _, _, h => by simp [checkPoolPathAux] at h
  | n0 :: n1 :: nrest, e0 :: erest, p0 :: p1 :: prest, em_in, is_first, h => by
    simp only [checkPoolPathAux, Bool.and_eq_true] at h
    obtain ⟨hstep0, hrec⟩ := h
    obtain ⟨h1, he, hp, hall⟩ :=
      checkPoolPathAux_sound edgeOK (n1 :: nrest) erest (p1 :: prest) e0 false hrec
    refine ⟨by simp, by simp at he ⊢; omega, by simp at hp ⊢; omega, fun t ht => ?_⟩
    cases t with
    | zero =>
      have hlt : 0 + 1 < (n0 :: n1 :: nrest).length := by simp
      simpa [hlt] using hstep0
    | succ t' =>
      have ht'_lt : t' < (n1 :: nrest).length := by simp at ht ⊢; omega
      have hih := hall t' ht'_lt
      have hcmp : (t' + 1 + 1 < (n0 :: n1 :: nrest).length) ↔ (t' + 1 < (n1 :: nrest).length) := by
        simp
      cases t' with
      | zero =>
        simpa [hcmp] using hih
      | succ t'' =>
        simpa [hcmp] using hih

/-! ## Section 3: Master Prefix-DAG Rule-Refutation Theorem (`rulePathWitness_refutes`) -/

/-- **Master Prefix-DAG Rule-Refutation Theorem (`rulePathWitness_refutes`):**
Whenever a rule `rule : RuleSpec` occurs ending at `rEnd` on `C : OuterBoundary M.X`, and for the
actual left anchor `la_a := if rule.la == 0 then rightAnc (I (prev r0)) else rule.la` a verified
pool-ID path `pids` satisfies `checkRuleAnchorPath nodeT0 poolGet edgeOK rule la_a pids = true`,
combining:
- `hinit_la` (initializing `(F₀, initStartPool la_a (nodeT0 n0))`),
- `hstep_edge` (every verified `edgeOK` step advances `JuncCov` and `SoundJuncPool` across interval `r0 + t`),
- `hclose_ra` (closing `(F_k, poolGet pLast)` at `ra_a` yields `False`),
immediately derives **`False`** via `OuterCertRunner.outer_window_refutation`! -/
theorem rulePathWitness_refutes {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) I emSeq rightAnc leftAnc rEnd rule)
    (la_a : Nat) (pids : List Nat)
    (hchk : checkRuleAnchorPath nodeT0 poolGet edgeOK rule la_a pids = true)
    (hinit_la :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      let n0 := rule.nodes.getD 0 0
      let init := initStartPool la_a (nodeT0 n0)
      ∃ F0 : JuncFrontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) init.2 F0 ∧
        SoundJuncPool F0 (.std init.1))
    (hstep_edge :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      ∀ (t : Nat) (ht : t < rule.nodes.length) (pid_in pid_out : Nat)
        (em_in em_out : Nat) (is_first : Bool) (F : JuncFrontier M),
        edgeOK pid_in (rule.nodes[t]'ht) em_in em_out is_first pid_out = true →
        (is_first = true → t = 0) →
        (is_first = false → em_in = emSeq (cycShift (numIntervals_pos C) r0 (t - 1))) →
        (t + 1 < rule.nodes.length → em_out = emSeq (cycShift (numIntervals_pos C) r0 t)) →
        (t + 1 = rule.nodes.length → em_out = 0) →
        I (cycShift (numIntervals_pos C) r0 t) = rule.nodes[t]'ht →
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (poolGet pid_in).2 F →
        SoundJuncPool F (poolGet pid_in).1 →
        ∃ F' : JuncFrontier M,
          JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (poolGet pid_out).2 F' ∧
          SoundJuncPool F' (poolGet pid_out).1)
    (hclose_ra :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      let ra_a := if rule.ra == 0 then leftAnc (I (cycNext (numIntervals_pos C) rEnd)) else rule.ra
      ∀ (Fk : JuncFrontier M) (P_end : JuncPool) (tL_end : Bool),
        closeJuncPoolNonNeg P_end tL_end ra_a = true →
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length)) tL_end Fk →
        SoundJuncPool Fk P_end → False)
    (hra_in_list :
      let ra_a := if rule.ra == 0 then leftAnc (I (cycNext (numIntervals_pos C) rEnd)) else rule.ra
      ra_a ∈ (if rule.ra == 0 then [0, 1, 2] else [rule.ra])) :
    False := by
  cases hns : rule.nodes with
  | nil => have := hocc.1; simp [hns] at this
  | cons n0 nrest =>
    cases hpids : pids with
    | nil => simp [checkRuleAnchorPath, hns, hpids] at hchk
    | cons p0 prest =>
      simp only [checkRuleAnchorPath, hns, hpids, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hle0, htL0⟩, hpath⟩, hra_all⟩ := hchk
      obtain ⟨h1, he, hplen, hsteps⟩ :=
        checkPoolPathAux_sound edgeOK (n0 :: nrest) rule.ems (p0 :: prest) 0 true hpath
      set k := (n0 :: nrest).length
      set r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (k - 1) rEnd
      let pidAt : Nat → Nat := fun t => (p0 :: prest).getD t 0
      apply outer_window_refutation C r0 k (fun t => (poolGet (pidAt t)).1) (fun t => (poolGet (pidAt t)).2)
      · obtain ⟨F0, hcov0, hP0⟩ := hinit_la
        have hp0_eq : pidAt 0 = p0 := rfl
        rw [hp0_eq, htL0]
        refine ⟨F0, ?_, SoundJuncPool.of_juncPoolLeBool hle0 ?_⟩
        · simpa [hns, r0, k] using hcov0
        · simpa [hns] using hP0
      · intro t ht F hcovF hPF
        have ht_n : t < (n0 :: nrest).length := ht
        have hstep_t := hsteps t ht_n
        have hnode_eq : (n0 :: nrest).getD t 0 = (n0 :: nrest)[t]'ht_n := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_n, Option.getD_some]
        rw [hnode_eq] at hstep_t
        have hI_t : I (cycShift (numIntervals_pos C) r0 t) = (n0 :: nrest)[t]'ht_n := by
          have := hocc.2.2.2.2.1 t (by simpa [hns] using ht_n)
          simpa [hns, r0, k] using this
        have hedg' : edgeOK (pidAt t) (rule.nodes[t]'(by simpa [hns] using ht_n))
            (if t = 0 then 0 else rule.ems.getD (t - 1) 0)
            (if t + 1 < k then rule.ems.getD t 0 else 0)
            (decide (t = 0) && true) (pidAt (t + 1)) = true := by
          simpa [hns, pidAt] using hstep_t
        have hcall := hstep_edge t (by simpa [hns] using ht_n) (pidAt t) (pidAt (t + 1))
          (if t = 0 then 0 else rule.ems.getD (t - 1) 0)
          (if t + 1 < k then rule.ems.getD t 0 else 0)
          (decide (t = 0) && true) F hedg'
          (fun hf => by simpa using hf)
          (fun hf => by
            have ht_ne : t ≠ 0 := by simpa using hf
            have hlt_e : t - 1 < rule.ems.length := by omega
            simp only [ht_ne, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hlt_e, Option.getD_some]
            have := hocc.2.2.2.2.2 (t - 1) hlt_e
            simpa [hns, r0, k] using this.symm)
          (fun htl => by
            have htl' : t + 1 < k := by dsimp only [k]; rwa [← hns]
            have hlt_e : t < rule.ems.length := by omega
            simp only [htl', ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hlt_e, Option.getD_some]
            have := hocc.2.2.2.2.2 t hlt_e
            simpa [hns, r0, k] using this.symm)
          (fun htl => by
            have htl' : ¬ t + 1 < k := by dsimp only [k]; rw [← hns]; omega
            simp only [htl', ↓reduceIte])
          (by simpa [hns, r0, k] using hI_t)
          (by simpa [hns, r0, k] using hcovF) hPF
        simpa [hns, r0, k] using hcall
      · intro Fk hcov_k hP_k
        have hk_lt : k < (p0 :: prest).length := by omega
        have hlast_eq : pidAt k = (p0 :: prest).getLast (by simp) := by
          simp only [pidAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
            Option.getD_some, List.getLast_eq_getElem]
          congr 1; omega
        rw [hlast_eq] at hcov_k hP_k
        set ra_a := if rule.ra == 0 then leftAnc (I (cycNext (numIntervals_pos C) rEnd)) else rule.ra
        have hcl : closeJuncPoolNonNeg (poolGet ((p0 :: prest).getLast (by simp))).1
            (poolGet ((p0 :: prest).getLast (by simp))).2 ra_a = true :=
          List.all_eq_true.mp hra_all ra_a hra_in_list
        exact hclose_ra Fk _ _ hcl (by simpa [hns, r0, k] using hcov_k) hP_k

end Erdos1066.Lower19_72.OuterPrefixDAG
