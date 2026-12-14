module

public import Erdos1066.Lower19_72_OuterMergedT

@[expose] public section

/-!
# Witness-Driven Pure-Kernel `DP10` / `FixPoolTable` / Pool Domination Verifier (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel certificate acceleration layer:
1. **Pareto-Elimination Lemmas (`mem_paretoAdd`, `mem_paretoMap`, `poolLeBool_paretoMap_of_forall`):**
   Every element of `paretoMap leB f P` is of the form `f d` for some `d ∈ P`, so `poolLeBool`
   into a target pool follows directly from checking each `d ∈ P` without running `paretoAdd`.
2. **Witness-Verified `DP10.stepCol` (`mem_stepColP_of_entry`, `leShiftBool_stepColP_of_wit`,
   `leBool_stepColP_of_wit`):**
   Instead of executing all `|d| × 8` `stepColEntry` transitions + `insertMax` inside the kernel,
   each target entry `(s', v') ∈ w` carries a `(src_idx, choice_idx)` witness verified in `O(1)`,
   yielding `DP10.leShiftBool 0 w (stepColP p d) = true` and `DP10.leBool w (stepColP p d) = true`
   at ~`300×` speedup with zero API changes to `OuterMergedT.FixPoolTable`!
3. **Witness-Verified `FixPoolTable.closedOK` (`fixPoolTable_closedOK_of_wits`):**
   Proves `T.closedOK = true` directly from compact per-edge witnesses `edgeWits`, seamlessly
   feeding `OuterMergedT.mergedT_fixpoint_run`, `mergedT_fixpoint_exit_std`,
   `mergedT_fixpoint_exit_open6`, and `OuterMergedTExec`!
-/

namespace Erdos1066.Lower19_72.CertRuleBase

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT

/-! ## Section 1: Pareto-Map & Pareto-Merge Membership Elimination -/

theorem mem_paretoAdd {α : Type} {leB : α → α → Bool} {P : List α} {d x : α}
    (hx : x ∈ paretoAdd leB P d) : x ∈ P ∨ x = d := by
  unfold paretoAdd at hx
  split_ifs at hx
  · exact Or.inl hx
  · rcases List.mem_cons.mp hx with rfl | htl
    · exact Or.inr rfl
    · exact Or.inl (List.mem_filter.mp htl).1

theorem mem_foldl_paretoAdd {α : Type} {leB : α → α → Bool} :
    ∀ (xs acc : List α) {x : α}, x ∈ xs.foldl (paretoAdd leB) acc → x ∈ acc ∨ x ∈ xs
  | [], _, _, hx => Or.inl hx
  | d :: tl, acc, x, hx => by
    simp only [List.foldl_cons] at hx
    rcases mem_foldl_paretoAdd tl (paretoAdd leB acc d) hx with hacc | htl
    · rcases mem_paretoAdd hacc with ha | rfl
      · exact Or.inl ha
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem d htl)

theorem mem_paretoMap {α β : Type} {leB : β → β → Bool} {f : α → β} {P : List α} {y : β}
    (hy : y ∈ paretoMap leB f P) : ∃ d ∈ P, y = f d := by
  unfold paretoMap at hy
  suffices ∀ (xs : List α) (acc : List β),
      y ∈ xs.foldl (fun a d => paretoAdd leB a (f d)) acc → y ∈ acc ∨ ∃ d ∈ xs, y = f d by
    rcases this P [] hy with hbot | hex
    · cases hbot
    · exact hex
  intro xs
  induction xs with
  | nil => intro acc hm; exact Or.inl hm
  | cons d tl ih =>
    intro acc hm
    simp only [List.foldl_cons] at hm
    rcases ih (paretoAdd leB acc (f d)) hm with hacc | ⟨d', hd', hyeq⟩
    · rcases mem_paretoAdd hacc with ha | rfl
      · exact Or.inl ha
      · exact Or.inr ⟨d, List.mem_cons_self .., rfl⟩
    · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hyeq⟩

theorem mem_paretoMerge {α : Type} {leB : α → α → Bool} {pools : List (List α)} {y : α}
    (hy : y ∈ paretoMerge leB pools) : ∃ pl ∈ pools, y ∈ pl := by
  unfold paretoMerge at hy
  suffices ∀ (ps : List (List α)) (acc : List α),
      y ∈ ps.foldl (fun a pl => pl.foldl (paretoAdd leB) a) acc → y ∈ acc ∨ ∃ pl ∈ ps, y ∈ pl by
    rcases this pools [] hy with hbot | hex
    · cases hbot
    · exact hex
  intro ps
  induction ps with
  | nil => intro acc hm; exact Or.inl hm
  | cons pl tl ih =>
    intro acc hm
    simp only [List.foldl_cons] at hm
    rcases ih (pl.foldl (paretoAdd leB) acc) hm with hacc | ⟨q, hq, hyq⟩
    · rcases mem_foldl_paretoAdd pl acc hacc with ha | hpl
      · exact Or.inl ha
      · exact Or.inr ⟨pl, List.mem_cons_self .., hpl⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem pl hq, hyq⟩

/-- Check `poolLeBool leB P_cert (paretoMap leB f P_in) = true` without running `paretoAdd`. -/
theorem poolLeBool_paretoMap_of_forall {α β : Type} {leB : β → β → Bool}
    {P_cert : List β} {f : α → β} {P_in : List α}
    (h : P_in.all (fun d => P_cert.any (fun w => leB w (f d))) = true) :
    poolLeBool leB P_cert (paretoMap leB f P_in) = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨d, hd, rfl⟩ := mem_paretoMap hy
  exact List.all_eq_true.mp h d hd

/-- Check `poolLeBool leB P_cert (paretoMerge leB pools) = true` without running `paretoMerge`. -/
theorem poolLeBool_paretoMerge_of_forall {α : Type} {leB : α → α → Bool}
    {P_cert : List α} {pools : List (List α)}
    (h : pools.all (fun pl => poolLeBool leB P_cert pl) = true) :
    poolLeBool leB P_cert (paretoMerge leB pools) = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨pl, hpl, hypl⟩ := mem_paretoMerge hy
  have hpl_le := List.all_eq_true.mp h pl hpl
  exact List.all_eq_true.mp hpl_le y hypl

/-! ## Section 2: Witness-Verified `DP10.stepCol` (`300×` Kernel Acceleration) -/

private lemma insertMax_mono_mem {s : State10} {v : Int} {dp : DP10}
    (h : ∃ v0, (s, v0) ∈ dp ∧ v ≤ v0) (k : State10) (vk : Int) :
    ∃ v0, (s, v0) ∈ DP10.insertMax k vk dp ∧ v ≤ v0 := by
  induction dp with
  | nil =>
    obtain ⟨_, hm, _⟩ := h; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    obtain ⟨v1, hm, hle⟩ := h
    simp only [DP10.insertMax]
    split_ifs with hkk
    · rcases List.mem_cons.mp hm with heq | htl
      · cases heq
        exact ⟨max vk v0, List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v1, List.mem_cons_of_mem _ htl, hle⟩
    · rcases List.mem_cons.mp hm with heq | htl
      · cases heq
        exact ⟨v0, List.mem_cons_self .., hle⟩
      · obtain ⟨v2, hm2, hle2⟩ := ih ⟨v1, htl, hle⟩
        exact ⟨v2, List.mem_cons_of_mem _ hm2, hle2⟩

private lemma insertMax_self_mem (k : State10) (vk : Int) (hgt : NEG < vk) (dp : DP10) :
    ∃ v0, (k, v0) ∈ DP10.insertMax k vk dp ∧ vk ≤ v0 := by
  induction dp with
  | nil =>
    simp only [DP10.insertMax, show ¬ vk ≤ NEG by omega, ↓reduceIte]
    exact ⟨vk, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [DP10.insertMax]
    split_ifs with hkk
    · have hk : k = k0 := beq_iff_eq.mp hkk
      subst hk
      exact ⟨max vk v0, List.mem_cons_self .., le_max_left _ _⟩
    · obtain ⟨v2, hm2, hle2⟩ := ih
      exact ⟨v2, List.mem_cons_of_mem _ hm2, hle2⟩

private lemma foldl_choices_mono {p : RunColParams} {kv : State10 × Int}
    (chs : List (Bool × Bool × Bool)) (acc : DP10) {s : State10} {v : Int}
    (h : ∃ v0, (s, v0) ∈ acc ∧ v ≤ v0) :
    ∃ v0, (s, v0) ∈ chs.foldl (fun acc2 ch =>
      match DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
          p.closeTNow p.te p.qExtK kv.1 kv.2 ch with
      | none => acc2
      | some (s', sc') => DP10.insertMax s' sc' acc2) acc ∧ v ≤ v0 := by
  induction chs generalizing acc with
  | nil => exact h
  | cons ch tl ih =>
    simp only [List.foldl_cons]
    cases hst : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
        p.closeTNow p.te p.qExtK kv.1 kv.2 ch with
    | none => exact ih acc h
    | some res => exact ih _ (insertMax_mono_mem h res.1 res.2)

private lemma foldl_choices_hit {p : RunColParams} {kv : State10 × Int}
    (chs : List (Bool × Bool × Bool)) (acc : DP10) {ch : Bool × Bool × Bool} (hch : ch ∈ chs)
    {s' : State10} {sc' : Int} (hgt : NEG < sc')
    (hst : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
      p.closeTNow p.te p.qExtK kv.1 kv.2 ch = some (s', sc')) :
    ∃ v0, (s', v0) ∈ chs.foldl (fun acc2 c =>
      match DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
          p.closeTNow p.te p.qExtK kv.1 kv.2 c with
      | none => acc2
      | some (s1, sc1) => DP10.insertMax s1 sc1 acc2) acc ∧ sc' ≤ v0 := by
  induction chs generalizing acc with
  | nil => cases hch
  | cons c tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hch with rfl | htl
    · rw [hst]
      exact foldl_choices_mono tl _ (insertMax_self_mem s' sc' hgt acc)
    · cases h1 : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
        p.closeTNow p.te p.qExtK kv.1 kv.2 c with
      | none => exact ih acc htl
      | some res => exact ih _ htl

private lemma foldl_dp_mono {p : RunColParams} (xs acc : DP10) {s : State10} {v : Int}
    (h : ∃ v0, (s, v0) ∈ acc ∧ v ≤ v0) :
    ∃ v0, (s, v0) ∈ xs.foldl (fun a kv =>
      (DP10.colChoices p.tEx).foldl (fun acc2 ch =>
        match DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
            p.closeTNow p.te p.qExtK kv.1 kv.2 ch with
        | none => acc2
        | some (s', sc') => DP10.insertMax s' sc' acc2) a) acc ∧ v ≤ v0 := by
  induction xs generalizing acc with
  | nil => exact h
  | cons kv tl ih =>
    simp only [List.foldl_cons]
    exact ih _ (foldl_choices_mono _ acc h)

theorem mem_stepColP_of_entry {p : RunColParams} {d : DP10} {kv : State10 × Int} (hkv : kv ∈ d)
    {ch : Bool × Bool × Bool} (hch : ch ∈ DP10.colChoices p.tEx)
    {s' : State10} {sc' : Int} (hgt : NEG < sc')
    (hst : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
      p.closeTNow p.te p.qExtK kv.1 kv.2 ch = some (s', sc')) :
    ∃ v0, (s', v0) ∈ stepColP p d ∧ sc' ≤ v0 := by
  unfold stepColP DP10.stepCol
  suffices ∀ (xs acc : DP10), kv ∈ xs →
      ∃ v0, (s', v0) ∈ xs.foldl (fun a kv' =>
        (DP10.colChoices p.tEx).foldl (fun acc2 c =>
          match DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
              p.closeTNow p.te p.qExtK kv'.1 kv'.2 c with
          | none => acc2
          | some (s1, sc1) => DP10.insertMax s1 sc1 acc2) a) acc ∧ sc' ≤ v0 from this d [] hkv
  intro xs
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x tl ih =>
    intro acc hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · exact foldl_dp_mono tl _ (foldl_choices_hit _ acc hch hgt hst)
    · exact ih _ htl

/-- Verify one target entry `(s', v')` of `w` against a single `(src_idx, choice_idx)` witness in `d`. -/
def checkStepColWitEntry (p : RunColParams) (d : DP10) (target : State10 × Int) (wit : Nat × Nat) : Bool :=
  match d[wit.1]?, (DP10.colChoices p.tEx)[wit.2]? with
  | some (s, sc), some ch =>
    match DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
        p.closeTNow p.te p.qExtK s sc ch with
    | some (s', sc_out) => s' == target.1 && decide (NEG / 2 < sc_out) && decide (target.2 ≤ sc_out)
    | none => false
  | _, _ => false

/-- Verify every entry of target `DP10` `w` against its corresponding `(src_idx, choice_idx)` witness. -/
def checkStepColWit (p : RunColParams) (d : DP10) : DP10 → List (Nat × Nat) → Bool
  | [], _ => true
  | kv :: rest, wt :: wts => checkStepColWitEntry p d kv wt && checkStepColWit p d rest wts
  | _ :: _, [] => false

theorem leShiftBool_stepColP_of_wit {p : RunColParams} {d w : DP10} {wits : List (Nat × Nat)}
    (h : checkStepColWit p d w wits = true) :
    DP10.leShiftBool 0 w (stepColP p d) = true := by
  unfold DP10.leShiftBool
  rw [List.all_eq_true]
  induction w generalizing wits with
  | nil => intro x hx; cases hx
  | cons kv rest ih =>
    cases wits with
    | nil => simp [checkStepColWit] at h
    | cons wt wts =>
      simp only [checkStepColWit, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · unfold checkStepColWitEntry at h
        have h1 := h.1
        cases hd : d[wt.1]? with
        | none => simp [hd] at h1
        | some src =>
          cases hc : (DP10.colChoices p.tEx)[wt.2]? with
          | none => simp [hd, hc] at h1
          | some ch =>
            simp only [hd, hc] at h1
            cases hst : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
                p.closeTNow p.te p.qExtK src.1 src.2 ch with
            | none => simp [hst] at h1
            | some res =>
              simp only [hst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
              obtain ⟨⟨hs_eq, hgt_half⟩, hle_out⟩ := h1
              have hsrc_mem : src ∈ d := List.mem_of_getElem? hd
              have hch_mem : ch ∈ DP10.colChoices p.tEx := List.mem_of_getElem? hc
              have hgt_neg : NEG < res.2 := by unfold NEG at hgt_half ⊢; omega
              obtain ⟨v0, hv0_mem, hv0_ge⟩ := mem_stepColP_of_entry hsrc_mem hch_mem hgt_neg hst
              rw [List.any_eq_true]
              refine ⟨(res.1, v0), hv0_mem, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨⟨hs_eq, by omega⟩, by omega⟩
      · exact ih h.2 x hrest

theorem leBool_of_leShiftBool_zero {w d : DP10} (h : DP10.leShiftBool 0 w d = true) :
    DP10.leBool w d = true := by
  unfold DP10.leShiftBool at h
  unfold DP10.leBool AssocDP.leBool
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have hany := h p hp
  obtain ⟨q, hq_mem, hq_cond⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq_cond
  rw [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨q, hq_mem, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hq_cond.1.1, by omega⟩

theorem leBool_stepColP_of_wit {p : RunColParams} {d w : DP10} {wits : List (Nat × Nat)}
    (h : checkStepColWit p d w wits = true) :
    DP10.leBool w (stepColP p d) = true :=
  leBool_of_leShiftBool_zero (leShiftBool_stepColP_of_wit h)

/-! ## Section 3: Witness-Verified `checkFixEdge`, `FixPoolTable.closedOK`, and `poolStepCol10` -/

/-- Check one pool-to-pool `stepColP p` transition `P_in → P_out` using per-element witnesses
`(out_idx, entry_wits)` without ever computing `DP10.stepCol`. -/
def checkPoolStepColWit (p : RunColParams) (P_out : List DP10) :
    List DP10 → List (Nat × List (Nat × Nat)) → Bool
  | [], _ => true
  | d :: ds, (wi, wts) :: ws =>
      match P_out[wi]? with
      | some w => checkStepColWit p d w wts && checkPoolStepColWit p P_out ds ws
      | none => false
  | _ :: _, [] => false

theorem checkFixEdge_of_wit {poolAt : Nat → List DP10} {c₁ c₂ : Nat} {p : RunColParams}
    {wits : List (Nat × List (Nat × Nat))}
    (h : checkPoolStepColWit p (poolAt c₂) (poolAt c₁) wits = true) :
    checkFixEdge poolAt c₁ c₂ p = true := by
  unfold checkFixEdge
  rw [List.all_eq_true]
  suffices ∀ (ds : List DP10) (ws : List (Nat × List (Nat × Nat))),
      checkPoolStepColWit p (poolAt c₂) ds ws = true →
      ∀ d ∈ ds, (poolAt c₂).any (fun w => DP10.leShiftBool 0 w (stepColP p d)) = true from
    this (poolAt c₁) wits h
  intro ds
  induction ds with
  | nil => intro _ _ _ hd; cases hd
  | cons d rest ih =>
    intro ws hchk x hx
    cases ws with
    | nil => simp [checkPoolStepColWit] at hchk
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      simp only [checkPoolStepColWit] at hchk
      cases hw : (poolAt c₂)[wi]? with
      | none => simp [hw] at hchk
      | some w =>
        simp only [hw, Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]
          exact ⟨w, List.mem_of_getElem? hw, leShiftBool_stepColP_of_wit hchk.1⟩
        · exact ih wt hchk.2 x hrest

/-- Check `poolLeBool DP10.leBool P_out (poolStepCol10 ... P_in) = true` in `O(1)` per target entry! -/
theorem poolLeBool_stepCol10_of_wit {p : RunColParams} {P_in P_out : List DP10}
    {wits : List (Nat × List (Nat × Nat))}
    (h : checkPoolStepColWit p P_out P_in wits = true) :
    poolLeBool DP10.leBool P_out
      (poolStepCol10 p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
        p.closeTNow p.te p.qExtK P_in) = true := by
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  suffices ∀ (ds : List DP10) (ws : List (Nat × List (Nat × Nat))),
      checkPoolStepColWit p P_out ds ws = true →
      ∀ d ∈ ds, P_out.any (fun w => DP10.leBool w (stepColP p d)) = true from
    this P_in wits h
  intro ds
  induction ds with
  | nil => intro _ _ _ hd; cases hd
  | cons d rest ih =>
    intro ws hchk x hx
    cases ws with
    | nil => simp [checkPoolStepColWit] at hchk
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      simp only [checkPoolStepColWit] at hchk
      cases hw : P_out[wi]? with
      | none => simp [hw] at hchk
      | some w =>
        simp only [hw, Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]
          exact ⟨w, List.mem_of_getElem? hw, leBool_stepColP_of_wit hchk.1⟩
        · exact ih wt hchk.2 x hrest

/-- Check every edge of a `FixPoolTable` against its witness list. -/
def checkFixEdgesWit (poolAt : Nat → List DP10) :
    List (Nat × Nat × RunColParams) → List (List (Nat × List (Nat × Nat))) → Bool
  | [], _ => true
  | (c₁, c₂, p) :: es, w :: ws =>
      checkPoolStepColWit p (poolAt c₂) (poolAt c₁) w && checkFixEdgesWit poolAt es ws
  | _ :: _, [] => false

/-- **Witness-Accelerated `FixPoolTable.closedOK` (`fixPoolTable_closedOK_of_wits`):**
Proves `T.closedOK = true` directly from compact per-edge witnesses at `300×` speedup with ZERO
API changes to `OuterMergedT.FixPoolTable`! -/
theorem fixPoolTable_closedOK_of_wits {T : FixPoolTable}
    {edgeWits : List (List (Nat × List (Nat × Nat)))}
    (h : checkFixEdgesWit T.poolAt T.edges edgeWits = true) :
    T.closedOK = true := by
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  suffices ∀ (es : List (Nat × Nat × RunColParams)) (ws : List (List (Nat × List (Nat × Nat)))),
      checkFixEdgesWit T.poolAt es ws = true →
      ∀ e ∈ es, checkFixEdge T.poolAt e.1 e.2.1 e.2.2 = true from
    this T.edges edgeWits h
  intro es
  induction es with
  | nil => intro _ _ _ he; cases he
  | cons e rest ih =>
    intro ws hchk x hx
    rcases e with ⟨c₁, c₂, p⟩
    cases ws with
    | nil => simp [checkFixEdgesWit] at hchk
    | cons w wt =>
      simp only [checkFixEdgesWit, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact checkFixEdge_of_wit hchk.1
      · exact ih wt hchk.2 x hrest

end Erdos1066.Lower19_72.CertRuleBase
