module

public import Erdos1066.Lower19_72_CertRule_EdgeSet
public import Erdos1066.Lower19_72_CertRule_Pools
public import Erdos1066.Lower19_72_CertRule_Tails_Base
public import Erdos1066.Lower19_72_OuterDispatch

@[expose] public section

/-!
# Verified Direct `1`-Step Canonical DAG Edge Certificates (`merged1` & `triD1`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel verification of all `444`
direct 1-step canonical DAG edges (`411` `merged1` edges at `cid ∈ {95, 251, 253}` and `33`
`clean_h0` / `triD1` edges at `cid = 0`).

Eliminates quadratic `paretoAdd` inside kernel `by rfl` checks via `mem_paretoMap` so every
100-edge chunk checks well within default `maxHeartbeats`.
-/

namespace Erdos1066.Lower19_72.CertRule

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.CertRuleTails

set_option maxRecDepth 200000

/-- Exact pure-kernel DP pool transition of `clean_h0` (`triD1`, `ext_next = 0`) from BOTH
`.std P13` and `.m1 P14` (`closeM1NonTri` + `stepPlain 0 true false false`). -/
def poolStepTriD1JuncExact (tL_in is_first : Bool) (em_in : Nat) : JuncPool → List DP13
  | .std P13 => poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true is_first em_in P13)
  | .m1 P14 => poolStepPlain13 0 true false false (poolCloseM1NonTri P14)

private lemma mem_paretoAdd {α : Type} {leB : α → α → Bool} {P : List α} {x y : α}
    (h : y ∈ paretoAdd leB P x) : y = x ∨ y ∈ P := by
  unfold paretoAdd at h
  split_ifs at h
  · exact Or.inr h
  · rcases List.mem_cons.mp h with rfl | hf
    · exact Or.inl rfl
    · exact Or.inr (List.mem_filter.mp hf).1

private lemma mem_paretoMap {α β : Type} {leB : β → β → Bool} {f : α → β} {P : List α} {y : β}
    (h : y ∈ paretoMap leB f P) : ∃ x ∈ P, y = f x := by
  unfold paretoMap at h
  suffices ∀ (xs : List α) (acc : List β),
      y ∈ xs.foldl (fun a d => paretoAdd leB a (f d)) acc →
      y ∈ acc ∨ ∃ x ∈ xs, y = f x by
    rcases this P [] h with hnil | hex
    · cases hnil
    · exact hex
  intro xs
  induction xs with
  | nil => intro acc hy; exact Or.inl hy
  | cons a tl ih =>
    intro acc hy
    rcases ih (paretoAdd leB acc (f a)) hy with hacc | ⟨x, hx, rfl⟩
    · rcases mem_paretoAdd hacc with rfl | hin
      · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
      · exact Or.inl hin
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, rfl⟩

private lemma poolLeBool_paretoMap_fast {α β : Type} {leB : β → β → Bool} {f : α → β}
    {A : List β} {P : List α}
    (h : P.all (fun x => A.any (fun a => leB a (f x))) = true) :
    poolLeBool leB A (paretoMap leB f P) = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_paretoMap hy
  exact List.all_eq_true.mp h x hx

private lemma poolLeBool_paretoMap2_fast {α β γ : Type} {leB : γ → γ → Bool} {leB' : β → β → Bool}
    {f : α → β} {g : β → γ} {A : List γ} {P : List α}
    (h : P.all (fun x => A.any (fun a => leB a (g (f x)))) = true) :
    poolLeBool leB A (paretoMap leB g (paretoMap leB' f P)) = true := by
  apply poolLeBool_paretoMap_fast
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_paretoMap hb
  exact List.all_eq_true.mp h x hx

/-- Fast `paretoAdd`-free direct edge verifier covering all 444 `merged1` & `triD1` edges. -/
def checkDirectEdgeFast (eid : Nat) : Bool :=
  match edgeSpec eid with
  | none => false
  | some (pid_in, cid, em_in, em_out, is_first, pid_out) =>
    if cid == 95 || cid == 251 || cid == 253 then
      match poolGet pid_out, poolGet pid_in with
      | (.m1 A, false), (.m1 P14, _) =>
        P14.all (fun d => A.any (fun a => DP14.leBool a (stepM1 ((closeM1NonTri d).chargeXp 1) false false)))
      | (.m1 A, false), (.std P13, tL_in) =>
        P13.all (fun d =>
          let d1 := if !is_first && !tL_in then d.chargeXp 1 else d
          A.any (fun a => DP14.leBool a (stepM1 d1 tL_in (em_in == 2))))
      | _, _ => false
    else if cid == 0 then
      if em_out != 0 then false
      else match poolGet pid_out, poolGet pid_in with
      | (.std A, true), (.std P13, tL_in) =>
        P13.all (fun d =>
          let d1 := if !is_first && em_in != 1 then d.closeS else d
          A.any (fun a => DP13.leBool a (d1.stepPlain 0 true tL_in tL_in)))
      | (.std A, true), (.m1 P14, _) =>
        P14.all (fun d => A.any (fun a => DP13.leBool a ((closeM1NonTri d).stepPlain 0 true false false)))
      | _, _ => false
    else true

private theorem direct_chk_0  : checkRangeAll checkDirectEdgeFast 0 100 = true := Eq.refl true
private theorem direct_chk_1  : checkRangeAll checkDirectEdgeFast 100 100 = true := Eq.refl true
private theorem direct_chk_2  : checkRangeAll checkDirectEdgeFast 200 100 = true := Eq.refl true
private theorem direct_chk_3  : checkRangeAll checkDirectEdgeFast 300 100 = true := Eq.refl true
private theorem direct_chk_4  : checkRangeAll checkDirectEdgeFast 400 100 = true := Eq.refl true
private theorem direct_chk_5  : checkRangeAll checkDirectEdgeFast 500 100 = true := Eq.refl true
private theorem direct_chk_6  : checkRangeAll checkDirectEdgeFast 600 100 = true := Eq.refl true
private theorem direct_chk_7  : checkRangeAll checkDirectEdgeFast 700 100 = true := Eq.refl true
private theorem direct_chk_8  : checkRangeAll checkDirectEdgeFast 800 100 = true := Eq.refl true
private theorem direct_chk_9  : checkRangeAll checkDirectEdgeFast 900 100 = true := Eq.refl true
private theorem direct_chk_10 : checkRangeAll checkDirectEdgeFast 1000 100 = true := Eq.refl true
private theorem direct_chk_11 : checkRangeAll checkDirectEdgeFast 1100 100 = true := Eq.refl true
private theorem direct_chk_12 : checkRangeAll checkDirectEdgeFast 1200 100 = true := Eq.refl true
private theorem direct_chk_13 : checkRangeAll checkDirectEdgeFast 1300 100 = true := Eq.refl true
private theorem direct_chk_14 : checkRangeAll checkDirectEdgeFast 1400 100 = true := Eq.refl true
private theorem direct_chk_15 : checkRangeAll checkDirectEdgeFast 1500 100 = true := Eq.refl true
private theorem direct_chk_16 : checkRangeAll checkDirectEdgeFast 1600 100 = true := Eq.refl true
private theorem direct_chk_17 : checkRangeAll checkDirectEdgeFast 1700 100 = true := Eq.refl true
private theorem direct_chk_18 : checkRangeAll checkDirectEdgeFast 1800 100 = true := Eq.refl true
private theorem direct_chk_19 : checkRangeAll checkDirectEdgeFast 1900 100 = true := Eq.refl true
private theorem direct_chk_20 : checkRangeAll checkDirectEdgeFast 2000 100 = true := Eq.refl true
private theorem direct_chk_21 : checkRangeAll checkDirectEdgeFast 2100 100 = true := Eq.refl true
private theorem direct_chk_22 : checkRangeAll checkDirectEdgeFast 2200 100 = true := Eq.refl true
private theorem direct_chk_23 : checkRangeAll checkDirectEdgeFast 2300 100 = true := Eq.refl true
private theorem direct_chk_24 : checkRangeAll checkDirectEdgeFast 2400 100 = true := Eq.refl true
private theorem direct_chk_25 : checkRangeAll checkDirectEdgeFast 2500 100 = true := Eq.refl true
private theorem direct_chk_26 : checkRangeAll checkDirectEdgeFast 2600 100 = true := Eq.refl true
private theorem direct_chk_27 : checkRangeAll checkDirectEdgeFast 2700 100 = true := Eq.refl true
private theorem direct_chk_28 : checkRangeAll checkDirectEdgeFast 2800 100 = true := Eq.refl true
private theorem direct_chk_29 : checkRangeAll checkDirectEdgeFast 2900 100 = true := Eq.refl true
private theorem direct_chk_30 : checkRangeAll checkDirectEdgeFast 3000 100 = true := Eq.refl true
private theorem direct_chk_31 : checkRangeAll checkDirectEdgeFast 3100 100 = true := Eq.refl true
private theorem direct_chk_32 : checkRangeAll checkDirectEdgeFast 3200 100 = true := Eq.refl true
private theorem direct_chk_33 : checkRangeAll checkDirectEdgeFast 3300 100 = true := Eq.refl true
private theorem direct_chk_34 : checkRangeAll checkDirectEdgeFast 3400 100 = true := Eq.refl true
private theorem direct_chk_35 : checkRangeAll checkDirectEdgeFast 3500 100 = true := Eq.refl true
set_option maxHeartbeats 1200000 in
private theorem direct_chk_36 : checkRangeAll checkDirectEdgeFast 3600 100 = true := Eq.refl true
private theorem direct_chk_37 : checkRangeAll checkDirectEdgeFast 3700 100 = true := Eq.refl true
private theorem direct_chk_38 : checkRangeAll checkDirectEdgeFast 3800 100 = true := Eq.refl true
private theorem direct_chk_39 : checkRangeAll checkDirectEdgeFast 3900 100 = true := Eq.refl true
private theorem direct_chk_40 : checkRangeAll checkDirectEdgeFast 4000 100 = true := Eq.refl true
private theorem direct_chk_41 : checkRangeAll checkDirectEdgeFast 4100 100 = true := Eq.refl true
private theorem direct_chk_42 : checkRangeAll checkDirectEdgeFast 4200 100 = true := Eq.refl true
private theorem direct_chk_43 : checkRangeAll checkDirectEdgeFast 4300 100 = true := Eq.refl true
set_option maxHeartbeats 1200000 in
private theorem direct_chk_44 : checkRangeAll checkDirectEdgeFast 4400 100 = true := Eq.refl true
set_option maxHeartbeats 1200000 in
private theorem direct_chk_45 : checkRangeAll checkDirectEdgeFast 4500 34  = true := Eq.refl true

theorem checkDirectEdgeFast_all {eid : Nat} (hlt : eid < E_edges) :
    checkDirectEdgeFast eid = true := by
  by_cases h0  : eid < 100  ; · exact checkRangeAll_sound direct_chk_0  (by omega) h0
  by_cases h1  : eid < 200  ; · exact checkRangeAll_sound direct_chk_1  (by omega) h1
  by_cases h2  : eid < 300  ; · exact checkRangeAll_sound direct_chk_2  (by omega) h2
  by_cases h3  : eid < 400  ; · exact checkRangeAll_sound direct_chk_3  (by omega) h3
  by_cases h4  : eid < 500  ; · exact checkRangeAll_sound direct_chk_4  (by omega) h4
  by_cases h5  : eid < 600  ; · exact checkRangeAll_sound direct_chk_5  (by omega) h5
  by_cases h6  : eid < 700  ; · exact checkRangeAll_sound direct_chk_6  (by omega) h6
  by_cases h7  : eid < 800  ; · exact checkRangeAll_sound direct_chk_7  (by omega) h7
  by_cases h8  : eid < 900  ; · exact checkRangeAll_sound direct_chk_8  (by omega) h8
  by_cases h9  : eid < 1000 ; · exact checkRangeAll_sound direct_chk_9  (by omega) h9
  by_cases h10 : eid < 1100 ; · exact checkRangeAll_sound direct_chk_10 (by omega) h10
  by_cases h11 : eid < 1200 ; · exact checkRangeAll_sound direct_chk_11 (by omega) h11
  by_cases h12 : eid < 1300 ; · exact checkRangeAll_sound direct_chk_12 (by omega) h12
  by_cases h13 : eid < 1400 ; · exact checkRangeAll_sound direct_chk_13 (by omega) h13
  by_cases h14 : eid < 1500 ; · exact checkRangeAll_sound direct_chk_14 (by omega) h14
  by_cases h15 : eid < 1600 ; · exact checkRangeAll_sound direct_chk_15 (by omega) h15
  by_cases h16 : eid < 1700 ; · exact checkRangeAll_sound direct_chk_16 (by omega) h16
  by_cases h17 : eid < 1800 ; · exact checkRangeAll_sound direct_chk_17 (by omega) h17
  by_cases h18 : eid < 1900 ; · exact checkRangeAll_sound direct_chk_18 (by omega) h18
  by_cases h19 : eid < 2000 ; · exact checkRangeAll_sound direct_chk_19 (by omega) h19
  by_cases h20 : eid < 2100 ; · exact checkRangeAll_sound direct_chk_20 (by omega) h20
  by_cases h21 : eid < 2200 ; · exact checkRangeAll_sound direct_chk_21 (by omega) h21
  by_cases h22 : eid < 2300 ; · exact checkRangeAll_sound direct_chk_22 (by omega) h22
  by_cases h23 : eid < 2400 ; · exact checkRangeAll_sound direct_chk_23 (by omega) h23
  by_cases h24 : eid < 2500 ; · exact checkRangeAll_sound direct_chk_24 (by omega) h24
  by_cases h25 : eid < 2600 ; · exact checkRangeAll_sound direct_chk_25 (by omega) h25
  by_cases h26 : eid < 2700 ; · exact checkRangeAll_sound direct_chk_26 (by omega) h26
  by_cases h27 : eid < 2800 ; · exact checkRangeAll_sound direct_chk_27 (by omega) h27
  by_cases h28 : eid < 2900 ; · exact checkRangeAll_sound direct_chk_28 (by omega) h28
  by_cases h29 : eid < 3000 ; · exact checkRangeAll_sound direct_chk_29 (by omega) h29
  by_cases h30 : eid < 3100 ; · exact checkRangeAll_sound direct_chk_30 (by omega) h30
  by_cases h31 : eid < 3200 ; · exact checkRangeAll_sound direct_chk_31 (by omega) h31
  by_cases h32 : eid < 3300 ; · exact checkRangeAll_sound direct_chk_32 (by omega) h32
  by_cases h33 : eid < 3400 ; · exact checkRangeAll_sound direct_chk_33 (by omega) h33
  by_cases h34 : eid < 3500 ; · exact checkRangeAll_sound direct_chk_34 (by omega) h34
  by_cases h35 : eid < 3600 ; · exact checkRangeAll_sound direct_chk_35 (by omega) h35
  by_cases h36 : eid < 3700 ; · exact checkRangeAll_sound direct_chk_36 (by omega) h36
  by_cases h37 : eid < 3800 ; · exact checkRangeAll_sound direct_chk_37 (by omega) h37
  by_cases h38 : eid < 3900 ; · exact checkRangeAll_sound direct_chk_38 (by omega) h38
  by_cases h39 : eid < 4000 ; · exact checkRangeAll_sound direct_chk_39 (by omega) h39
  by_cases h40 : eid < 4100 ; · exact checkRangeAll_sound direct_chk_40 (by omega) h40
  by_cases h41 : eid < 4200 ; · exact checkRangeAll_sound direct_chk_41 (by omega) h41
  by_cases h42 : eid < 4300 ; · exact checkRangeAll_sound direct_chk_42 (by omega) h42
  by_cases h43 : eid < 4400 ; · exact checkRangeAll_sound direct_chk_43 (by omega) h43
  by_cases h44 : eid < 4500 ; · exact checkRangeAll_sound direct_chk_44 (by omega) h44
  exact checkRangeAll_sound direct_chk_45 (by omega) (by unfold E_edges at hlt; omega)

theorem direct_m1_edge_ok {eid pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (hlt : eid < E_edges)
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hcid : cid = 95 ∨ cid = 251 ∨ cid = 253) :
    (poolGet pid_out).2 = false ∧
    juncPoolLeBool (poolGet pid_out).1
      (.m1 (poolStepM1Junc (poolGet pid_in).2 is_first em_in (poolGet pid_in).1)) = true := by
  have h := checkDirectEdgeFast_all hlt
  unfold checkDirectEdgeFast at h
  rw [he] at h
  have hif : (cid == 95 || cid == 251 || cid == 253) = true := by
    rcases hcid with rfl | rfl | rfl <;> decide
  simp only [hif, ↓reduceIte] at h
  cases ho : poolGet pid_out with
  | mk Po bo =>
    rw [ho] at h
    cases Po with
    | std _ => cases bo <;> simp at h
    | m1 A =>
      cases bo with
      | true => simp at h
      | false =>
        refine ⟨rfl, ?_⟩
        cases hi : poolGet pid_in with
        | mk Pi bi =>
          rw [hi] at h
          cases Pi with
          | m1 P14 =>
            dsimp only [juncPoolLeBool, poolStepM1Junc, poolStepM1]
            exact poolLeBool_paretoMap2_fast h
          | std P13 =>
            dsimp only [juncPoolLeBool, poolStepM1Junc, poolStepM1, DPEval.poolChargeXp13]
            by_cases hc : (!is_first && !bi) = true
            · simp only [hc, ↓reduceIte] at h ⊢
              exact poolLeBool_paretoMap2_fast h
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact poolLeBool_paretoMap_fast h

theorem direct_triD1_edge_ok {eid pid_in em_in em_out pid_out : Nat} {is_first : Bool}
    (hlt : eid < E_edges)
    (he : edgeSpec eid = some (pid_in, 0, em_in, em_out, is_first, pid_out)) :
    em_out = 0 ∧ (poolGet pid_out).2 = true ∧
    juncPoolLeBool (poolGet pid_out).1
      (.std (poolStepTriD1JuncExact (poolGet pid_in).2 is_first em_in (poolGet pid_in).1)) = true := by
  have h := checkDirectEdgeFast_all hlt
  unfold checkDirectEdgeFast at h
  rw [he] at h
  simp only [Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  by_cases hem : em_out = 0
  · subst hem
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    cases ho : poolGet pid_out with
    | mk Po bo =>
      rw [ho] at h
      cases Po with
      | m1 _ => cases bo <;> simp at h
      | std A =>
        cases bo with
        | false => simp at h
        | true =>
          refine ⟨rfl, rfl, ?_⟩
          cases hi : poolGet pid_in with
          | mk Pi bi =>
            rw [hi] at h
            cases Pi with
            | std P13 =>
              dsimp only [juncPoolLeBool, poolStepTriD1JuncExact, DPEval.poolStepPlain13, poolPrepNonM1, poolCloseS13]
              simp only [Bool.not_true, Bool.and_false]
              by_cases hc : (!is_first && em_in != 1) = true
              · simp only [hc, ↓reduceIte] at h ⊢
                exact poolLeBool_paretoMap2_fast h
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                exact poolLeBool_paretoMap_fast h
            | m1 P14 =>
              dsimp only [juncPoolLeBool, poolStepTriD1JuncExact, DPEval.poolStepPlain13, poolCloseM1NonTri]
              exact poolLeBool_paretoMap2_fast h
  · have hne : (em_out != 0) = true := bne_iff_ne.mpr hem
    simp only [hne, ↓reduceIte] at h
    cases h

#print axioms direct_m1_edge_ok
#print axioms direct_triD1_edge_ok

end Erdos1066.Lower19_72.CertRule
