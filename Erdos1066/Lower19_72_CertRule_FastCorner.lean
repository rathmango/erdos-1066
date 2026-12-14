module

public import Erdos1066.Lower19_72_CertRule_FastStep

@[expose] public section

/-!
# Witness-Free, `insertMax`-Free Pure-Kernel Corner Bridges (`m5i`, `mnti`, `S3_hi`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only companion to `CertRule_FastStep.lean`
providing witness-free single-pass checkers for all 5 corner bridge operators:
1. `checkPoolExtractOpen6Fast` (`Vec` pool → `List DP6`)
2. `checkPoolBridgeMid5Fast` (`List DP6` → `Vec` pool)
3. `checkPoolBridgeMidNtStepAFast` (`List DP6` → `List DPMidNt`)
4. `checkPoolBridgeMidNtToRunFast` (`List DPMidNt` → `Vec` pool)
5. `checkPoolBridgeMidNtToR0Fast` (`List DPMidNt` → `List DP13`)
-/

namespace Erdos1066.Lower19_72.CertRuleFast

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13 poolChargeXp13 poolStepPlain13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.CertRuleNat

/-! ## Section 1: Generic `insertMax` & `AssocDP.leBool` Helper Lemmas -/

private lemma dp6_insertMax_mono {k0 k : Open6State} {v0 v : Int} {dp : DP6}
    (h : ∃ v', (k, v') ∈ dp ∧ v ≤ v') :
    ∃ v', (k, v') ∈ DP6.insertMax k0 v0 dp ∧ v ≤ v' := by
  obtain ⟨v', hm, hle⟩ := h
  induction dp with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP6.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨max v0 v', List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v', List.mem_cons_of_mem _ h2, hle⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨v', List.mem_cons_self .., hle⟩
      · obtain ⟨v'', hm'', hle''⟩ := ih h2
        exact ⟨v'', List.mem_cons_of_mem _ hm'', hle''⟩

private lemma dp6_insertMax_self {k0 : Open6State} {v0 : Int} {dp : DP6} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP6.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    unfold DP6.insertMax
    simp only [not_le.mpr hgt, ↓reduceIte]
    exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP6.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      have hk : k0 = kh := eq_of_beq hb; subst hk
      exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v', hm, hle⟩ := ih
      exact ⟨v', List.mem_cons_of_mem _ hm, hle⟩

private lemma dpMidNt_insertMax_mono {k0 k : MidNtState} {v0 v : Int} {dp : DPMidNt}
    (h : ∃ v', (k, v') ∈ dp ∧ v ≤ v') :
    ∃ v', (k, v') ∈ DPMidNt.insertMax k0 v0 dp ∧ v ≤ v' := by
  obtain ⟨v', hm, hle⟩ := h
  induction dp with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DPMidNt.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨max v0 v', List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v', List.mem_cons_of_mem _ h2, hle⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨v', List.mem_cons_self .., hle⟩
      · obtain ⟨v'', hm'', hle''⟩ := ih h2
        exact ⟨v'', List.mem_cons_of_mem _ hm'', hle''⟩

private lemma dpMidNt_insertMax_self {k0 : MidNtState} {v0 : Int} {dp : DPMidNt} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DPMidNt.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    unfold DPMidNt.insertMax
    simp only [not_le.mpr hgt, ↓reduceIte]
    exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DPMidNt.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      have hk : k0 = kh := eq_of_beq hb; subst hk
      exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v', hm, hle⟩ := ih
      exact ⟨v', List.mem_cons_of_mem _ hm, hle⟩

private lemma dp10_insertMax_mono_c {k0 k : State10} {v0 v : Int} {dp : DP10}
    (h : ∃ v', (k, v') ∈ dp ∧ v ≤ v') :
    ∃ v', (k, v') ∈ DP10.insertMax k0 v0 dp ∧ v ≤ v' := by
  obtain ⟨v', hm, hle⟩ := h
  induction dp with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP10.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨max v0 v', List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v', List.mem_cons_of_mem _ h2, hle⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨v', List.mem_cons_self .., hle⟩
      · obtain ⟨v'', hm'', hle''⟩ := ih h2
        exact ⟨v'', List.mem_cons_of_mem _ hm'', hle''⟩

private lemma dp10_insertMax_self_c {k0 : State10} {v0 : Int} {dp : DP10} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP10.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    unfold DP10.insertMax
    simp only [not_le.mpr hgt, ↓reduceIte]
    exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP10.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      have hk : k0 = kh := eq_of_beq hb; subst hk
      exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v', hm, hle⟩ := ih
      exact ⟨v', List.mem_cons_of_mem _ hm, hle⟩

private lemma foldl_opt_insertMax10_mono {α : Type} (f : α → Option (State10 × Int))
    (xs : List α) {k : State10} {v : Int} {acc : DP10}
    (h : ∃ v', (k, v') ∈ acc ∧ v ≤ v') :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DP10.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x tl ih =>
    simp only [List.foldl_cons]
    cases f x with
    | none => exact ih h
    | some ks => exact ih (dp10_insertMax_mono_c h)

private lemma foldl_opt_insertMax10_mem {α : Type} (f : α → Option (State10 × Int))
    {xs : List α} {x0 : α} (hx : x0 ∈ xs) {k : State10} {v : Int}
    (hf : f x0 = some (k, v)) (hgt : NEG < v) (acc : DP10) :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DP10.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hf]; exact foldl_opt_insertMax10_mono f tl (dp10_insertMax_self_c hgt)
    · exact ih htl _

private lemma foldl_opt_insertMaxMidNt_mono {α : Type} (f : α → Option (MidNtState × Int))
    (xs : List α) {k : MidNtState} {v : Int} {acc : DPMidNt}
    (h : ∃ v', (k, v') ∈ acc ∧ v ≤ v') :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DPMidNt.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x tl ih =>
    simp only [List.foldl_cons]
    cases f x with
    | none => exact ih h
    | some ks => exact ih (dpMidNt_insertMax_mono h)

private lemma foldl_opt_insertMaxMidNt_mem {α : Type} (f : α → Option (MidNtState × Int))
    {xs : List α} {x0 : α} (hx : x0 ∈ xs) {k : MidNtState} {v : Int}
    (hf : f x0 = some (k, v)) (hgt : NEG < v) (acc : DPMidNt) :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DPMidNt.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hf]; exact foldl_opt_insertMaxMidNt_mono f tl (dpMidNt_insertMax_self hgt)
    · exact ih htl _

private lemma assocDP_leBool_of_list' {α : Type} [DecidableEq α]
    {w out d : List (α × Int)}
    (hsound : ∀ p ∈ out, NEG < p.2 → ∃ v', (p.1, v') ∈ d ∧ p.2 ≤ v')
    (hle : AssocDP.leBool w out = true) :
    AssocDP.leBool w d = true := by
  unfold AssocDP.leBool at hle ⊢
  rw [List.all_eq_true] at hle ⊢
  intro kv hkv
  by_cases hneg : kv.2 ≤ NEG
  · rw [Bool.or_eq_true]; left; exact decide_eq_true hneg
  · have h1 := hle kv hkv
    rw [Bool.or_eq_true] at h1
    rcases h1 with hle' | hany
    · exact absurd (of_decide_eq_true hle') hneg
    · obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
      obtain ⟨v', hv'_mem, hv'_le⟩ := hsound p hp_mem (by omega)
      rw [Bool.or_eq_true]; right; rw [List.any_eq_true]
      exact ⟨(p.1, v'), hv'_mem, by simp [hp_ok.1, le_trans hp_ok.2 hv'_le]⟩

/-! ## Section 2: Witness-Free `extractRunToOpen6` (`Vec` → `List DP6`) -/

def extractOpen6VecList (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool) :
    Vec → List (Open6State × Int) → List (Open6State × Int)
  | .e, acc => acc
  | .c k vn tl, acc =>
    let sc_p : Int := (vn : Int) - 4096
    if sc_p ≤ NEG then extractOpen6VecList L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex tl acc
    else
      let s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
      let r_km1_op : Bool := has_L_km1 && !t_km2_ex
      let sc : Int :=
        sc_p +
        (if s_km2_op && k.cs then W_N else 0) +
        (if r_km1_op && k.cr then W_N else 0) +
        (if t_km2_ex && !k.xt && k.ct then W_N else 0)
      let cs_raw : Bool := has_R_km1 && (k.xq || k.xt)
      let k6 : Open6State := DP6.norm
        { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
      extractOpen6VecList L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex tl ((k6, sc) :: acc)

private lemma extractRunToOpen6_mem_of_entry
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool} {d : DP10} {k : State10} {sc_p : Int}
    (hm : (k, sc_p) ∈ d) (hng : ¬ sc_p ≤ NEG) :
    let s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
    let r_km1_op : Bool := has_L_km1 && !t_km2_ex
    let sc : Int :=
      sc_p + (if s_km2_op && k.cs then W_N else 0) +
      (if r_km1_op && k.cr then W_N else 0) + (if t_km2_ex && !k.xt && k.ct then W_N else 0)
    let k6 : Open6State := DP6.norm
      { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := has_R_km1 && (k.xq || k.xt), ne := k.ne } has_R_km1
    NEG < sc → ∃ v', (k6, v') ∈ extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d ∧ sc ≤ v' := by
  intro s_km2_op r_km1_op sc k6 hgt
  unfold extractRunToOpen6
  have hmono : ∀ (xs : DP10) (acc : DP6), (∃ v', (k6, v') ∈ acc ∧ sc ≤ v') →
      ∃ v', (k6, v') ∈ xs.foldl (fun acc kv =>
        let k := kv.1; let sc_p := kv.2
        if sc_p ≤ NEG then acc
        else
          let sc : Int := sc_p + (if (L4_ge_2 && has_R_km2 && !t_km2_ex) && k.cs then W_N else 0) +
            (if (has_L_km1 && !t_km2_ex) && k.cr then W_N else 0) + (if t_km2_ex && !k.xt && k.ct then W_N else 0)
          let k6 := DP6.norm { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := has_R_km1 && (k.xq || k.xt), ne := k.ne } has_R_km1
          DP6.insertMax k6 sc acc) acc ∧ sc ≤ v' := by
    intro xs; induction xs with
    | nil => intro _ h; exact h
    | cons hd tl ih =>
      intro acc h; simp only [List.foldl_cons]
      by_cases hc : hd.2 ≤ NEG
      · simp only [hc, ↓reduceIte]; exact ih _ h
      · simp only [hc, ↓reduceIte]; exact ih _ (dp6_insertMax_mono h)
  suffices ∀ (xs : DP10) (acc : DP6), (k, sc_p) ∈ xs →
      ∃ v', (k6, v') ∈ xs.foldl (fun acc kv =>
        let k := kv.1; let sc_p := kv.2
        if sc_p ≤ NEG then acc
        else
          let sc : Int := sc_p + (if (L4_ge_2 && has_R_km2 && !t_km2_ex) && k.cs then W_N else 0) +
            (if (has_L_km1 && !t_km2_ex) && k.cr then W_N else 0) + (if t_km2_ex && !k.xt && k.ct then W_N else 0)
          let k6 := DP6.norm { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := has_R_km1 && (k.xq || k.xt), ne := k.ne } has_R_km1
          DP6.insertMax k6 sc acc) acc ∧ sc ≤ v' from
    this d [] hm
  intro xs; induction xs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro acc h; simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · simp only [hng, ↓reduceIte]; exact hmono tl _ (dp6_insertMax_self hgt)
    · exact ih _ htl

def checkPoolExtractOpen6Fast (vecs : T16 Vec)
    (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool)
    (P_open : List DP6) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractOpen6VecList L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex (vecs.get svid) []
    P_open.any fun w => AssocDP.leBool w out

theorem checkPoolExtractOpen6Fast_sound {vecs : T16 Vec}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    {P_open : List DP6} {p1 : List Nat}
    (h : checkPoolExtractOpen6Fast vecs L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P_open p1 = true) :
    poolLeBool DP6.leBool P_open
      (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex (decodePoolList vecs p1)) = true := by
  unfold poolExtractRunToOpen6
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolList
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp h svid hsv_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, assocDP_leBool_of_list' ?_ hle⟩
  suffices ∀ (u : Vec) (acc : List (Open6State × Int)),
      (∀ k vn, (k, (vn : Int) - 4096) ∈ decodeVec 0 u → (k, (vn : Int) - 4096) ∈ decodeVec 0 (vecs.get svid)) →
      (∀ p ∈ acc, NEG < p.2 → ∃ v', (p.1, v') ∈ extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex (decodeVec 0 (vecs.get svid)) ∧ p.2 ≤ v') →
      ∀ p ∈ extractOpen6VecList L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex u acc,
        NEG < p.2 → ∃ v', (p.1, v') ∈ extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex (decodeVec 0 (vecs.get svid)) ∧ p.2 ≤ v' from
    this (vecs.get svid) [] (fun _ _ hm => hm) (fun _ hp => by cases hp)
  intro u; induction u with
  | e => intro acc _ hacc; exact hacc
  | c k vn tl ih =>
    intro acc hsub hacc
    unfold extractOpen6VecList
    by_cases hng : (vn : Int) - 4096 ≤ NEG
    · simp only [hng, ↓reduceIte]
      exact ih acc (fun k' vn' hm => hsub k' vn' (List.mem_cons_of_mem _ hm)) hacc
    · simp only [hng, ↓reduceIte]
      refine ih _ (fun k' vn' hm => hsub k' vn' (List.mem_cons_of_mem _ hm)) fun p hp hgt => ?_
      rcases List.mem_cons.mp hp with rfl | ha
      · exact extractRunToOpen6_mem_of_entry (hsub k vn (List.mem_cons_self ..)) hng hgt
      · exact hacc p ha hgt

/-! ## Section 3: Witness-Free `bridgeMid5ToRun` (`List DP6` → `Vec` pool) -/

def bridgeMid5List (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat)
    (d : DP6) : List (State10 × Int) :=
  d.foldl (fun acc kv =>
    mid5Choices.foldl (fun a ch =>
      match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
      | none => a
      | some p => p :: a) acc) []

def checkPoolBridgeMid5Fast (vecs : T16 Vec)
    (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat)
    (p_dst : List Nat) (P_open : List DP6) : Bool :=
  P_open.all fun d =>
    let out := bridgeMid5List has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d
    p_dst.any fun dvid => AssocDP.leBool (decodeVec 0 (vecs.get dvid)) out

theorem checkPoolBridgeMid5Fast_sound {vecs : T16 Vec}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    {p_dst : List Nat} {P_open : List DP6}
    (h : checkPoolBridgeMid5Fast vecs has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext p_dst P_open = true) :
    poolLeBool DP10.leBool (decodePoolList vecs p_dst)
      (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P_open) = true := by
  unfold poolBridgeMid5ToRun
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  obtain ⟨dvid, hdv_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨decodeVec 0 (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv_mem, rfl⟩, assocDP_leBool_of_list' ?_ hle⟩
  have houter_mono : ∀ (ys : DP6) (a : DP10) (k : State10) (v : Int),
      (∃ v', (k, v') ∈ a ∧ v ≤ v') →
      ∃ v', (k, v') ∈ ys.foldl (fun a kv =>
        mid5Choices.foldl (fun a' ch =>
          match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
          | none => a' | some (k', s') => DP10.insertMax k' s' a') a) a ∧ v ≤ v' := by
    intro ys; induction ys with
    | nil => intro _ _ _ h; exact h
    | cons y yt ih =>
      intro a k v h; simp only [List.foldl_cons]
      exact ih _ k v (foldl_opt_insertMax10_mono _ _ h)
  have hmem : ∀ {kv : Open6State × Int} {ch : Bool × Bool × Bool} {p : State10 × Int},
      kv ∈ d → ch ∈ mid5Choices →
      bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch = some p →
      NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d ∧ p.2 ≤ v' := by
    intro kv ch p hkv hch hf hgt
    unfold bridgeMid5ToRun
    suffices ∀ (xs : DP6) (acc : DP10), kv ∈ xs →
        ∃ v', (p.1, v') ∈ xs.foldl (fun a kv' =>
          mid5Choices.foldl (fun a' ch' =>
            match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv'.1 kv'.2 ch' with
            | none => a' | some (k', s') => DP10.insertMax k' s' a') a) acc ∧ p.2 ≤ v' from
      this d [] hkv
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons x xt ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · exact houter_mono xt _ p.1 p.2 (foldl_opt_insertMax10_mem _ hch hf hgt acc)
      · exact ih _ htl
  unfold bridgeMid5List
  suffices ∀ (xs : DP6) (acc : List (State10 × Int)),
      (∀ kv ∈ xs, kv ∈ d) →
      (∀ p ∈ acc, NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d ∧ p.2 ≤ v') →
      ∀ p ∈ xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
          | none => a | some q => q :: a) acc) acc,
        NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d ∧ p.2 ≤ v' from
    this d [] (fun _ h => h) (fun _ h => by cases h)
  intro xs; induction xs with
  | nil => intro acc _ hacc; exact hacc
  | cons kv tl ih =>
    intro acc hsub hacc; simp only [List.foldl_cons]
    refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
    have hkv_d : kv ∈ d := hsub kv (List.mem_cons_self ..)
    suffices ∀ (cs : List (Bool × Bool × Bool)) (a : List (State10 × Int)),
        (∀ c ∈ cs, c ∈ mid5Choices) →
        (∀ p ∈ a, NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d ∧ p.2 ≤ v') →
        ∀ p ∈ cs.foldl (fun a ch =>
          match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
          | none => a | some q => q :: a) a,
          NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d ∧ p.2 ≤ v' from
      this mid5Choices acc (fun _ h => h) hacc
    intro cs; induction cs with
    | nil => intro a _ ha; exact ha
    | cons ch ct ihc =>
      intro a hcs ha; simp only [List.foldl_cons]
      refine ihc _ (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) ?_
      cases hf : bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
      | none => exact ha
      | some q =>
        intro p hp hgt
        rcases List.mem_cons.mp hp with rfl | hpa
        · exact hmem hkv_d (hcs ch (List.mem_cons_self ..)) hf hgt
        · exact ha p hpa hgt

/-! ## Section 4: Witness-Free `bridgeMidNtStepA`, `bridgeMidNtToRun`, `bridgeMidNtToR0` -/

def bridgeMidNtStepAList (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat) (d : DP6) :
    List (MidNtState × Int) :=
  d.foldl (fun acc kv =>
    midNtStepAChoices.foldl (fun a ch =>
      match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
      | none => a | some p => p :: a) acc) []

def checkPoolBridgeMidNtStepAFast (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat)
    (P_mid : List DPMidNt) (P_open : List DP6) : Bool :=
  P_open.all fun d =>
    let out := bridgeMidNtStepAList L4_is_zero has_sL aqL sa ext_wa d
    P_mid.any fun w => AssocDP.leBool w out

theorem checkPoolBridgeMidNtStepAFast_sound
    {L4_is_zero has_sL aqL sa : Bool} {ext_wa : Nat} {P_mid : List DPMidNt} {P_open : List DP6}
    (h : checkPoolBridgeMidNtStepAFast L4_is_zero has_sL aqL sa ext_wa P_mid P_open = true) :
    poolLeBool DPMidNt.leBool P_mid
      (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P_open) = true := by
  unfold poolBridgeMidNtStepA
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, assocDP_leBool_of_list' ?_ hle⟩
  have houter_mono : ∀ (ys : DP6) (a : DPMidNt) (k : MidNtState) (v : Int),
      (∃ v', (k, v') ∈ a ∧ v ≤ v') →
      ∃ v', (k, v') ∈ ys.foldl (fun a kv =>
        midNtStepAChoices.foldl (fun a' ch =>
          match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
          | none => a' | some (k', s') => DPMidNt.insertMax k' s' a') a) a ∧ v ≤ v' := by
    intro ys; induction ys with
    | nil => intro _ _ _ h; exact h
    | cons y yt ih =>
      intro a k v h; simp only [List.foldl_cons]
      exact ih _ k v (foldl_opt_insertMaxMidNt_mono _ _ h)
  have hmem : ∀ {kv : Open6State × Int} {ch : Bool × Bool} {p : MidNtState × Int},
      kv ∈ d → ch ∈ midNtStepAChoices →
      bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch = some p →
      NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d ∧ p.2 ≤ v' := by
    intro kv ch p hkv hch hf hgt
    unfold bridgeMidNtStepA
    suffices ∀ (xs : DP6) (acc : DPMidNt), kv ∈ xs →
        ∃ v', (p.1, v') ∈ xs.foldl (fun a kv' =>
          midNtStepAChoices.foldl (fun a' ch' =>
            match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv'.1 kv'.2 ch' with
            | none => a' | some (k', s') => DPMidNt.insertMax k' s' a') a) acc ∧ p.2 ≤ v' from
      this d [] hkv
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons x xt ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · exact houter_mono xt _ p.1 p.2 (foldl_opt_insertMaxMidNt_mem _ hch hf hgt acc)
      · exact ih _ htl
  unfold bridgeMidNtStepAList
  suffices ∀ (xs : DP6) (acc : List (MidNtState × Int)),
      (∀ kv ∈ xs, kv ∈ d) →
      (∀ p ∈ acc, NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d ∧ p.2 ≤ v') →
      ∀ p ∈ xs.foldl (fun acc kv =>
        midNtStepAChoices.foldl (fun a ch =>
          match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
          | none => a | some q => q :: a) acc) acc,
        NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d ∧ p.2 ≤ v' from
    this d [] (fun _ h => h) (fun _ h => by cases h)
  intro xs; induction xs with
  | nil => intro acc _ hacc; exact hacc
  | cons kv tl ih =>
    intro acc hsub hacc; simp only [List.foldl_cons]
    refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
    have hkv_d : kv ∈ d := hsub kv (List.mem_cons_self ..)
    suffices ∀ (cs : List (Bool × Bool)) (a : List (MidNtState × Int)),
        (∀ c ∈ cs, c ∈ midNtStepAChoices) →
        (∀ p ∈ a, NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d ∧ p.2 ≤ v') →
        ∀ p ∈ cs.foldl (fun a ch =>
          match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
          | none => a | some q => q :: a) a,
          NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d ∧ p.2 ≤ v' from
      this midNtStepAChoices acc (fun _ h => h) hacc
    intro cs; induction cs with
    | nil => intro a _ ha; exact ha
    | cons ch ct ihc =>
      intro a hcs ha; simp only [List.foldl_cons]
      refine ihc _ (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) ?_
      cases hf : bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
      | none => exact ha
      | some q =>
        intro p hp hgt
        rcases List.mem_cons.mp hp with rfl | hpa
        · exact hmem hkv_d (hcs ch (List.mem_cons_self ..)) hf hgt
        · exact ha p hpa hgt

def bridgeMidNtToRunList (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat) (d : DPMidNt) :
    List (State10 × Int) :=
  d.foldl (fun acc kv =>
    mid5Choices.foldl (fun a ch =>
      match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
      | none => a | some p => p :: a) acc) []

def checkPoolBridgeMidNtToRunFast (vecs : T16 Vec)
    (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat)
    (p_dst : List Nat) (P_mid : List DPMidNt) : Bool :=
  P_mid.all fun d =>
    let out := bridgeMidNtToRunList has_rR aw aqR ra ext_wb qR1_ext d
    p_dst.any fun dvid => AssocDP.leBool (decodeVec 0 (vecs.get dvid)) out

theorem checkPoolBridgeMidNtToRunFast_sound {vecs : T16 Vec}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat} {p_dst : List Nat} {P_mid : List DPMidNt}
    (h : checkPoolBridgeMidNtToRunFast vecs has_rR aw aqR ra ext_wb qR1_ext p_dst P_mid = true) :
    poolLeBool DP10.leBool (decodePoolList vecs p_dst)
      (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext P_mid) = true := by
  unfold poolBridgeMidNtToRun
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  obtain ⟨dvid, hdv_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨decodeVec 0 (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv_mem, rfl⟩, assocDP_leBool_of_list' ?_ hle⟩
  have houter_mono : ∀ (ys : DPMidNt) (a : DP10) (k : State10) (v : Int),
      (∃ v', (k, v') ∈ a ∧ v ≤ v') →
      ∃ v', (k, v') ∈ ys.foldl (fun a kv =>
        mid5Choices.foldl (fun a' ch =>
          match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
          | none => a' | some (k', s') => DP10.insertMax k' s' a') a) a ∧ v ≤ v' := by
    intro ys; induction ys with
    | nil => intro _ _ _ h; exact h
    | cons y yt ih =>
      intro a k v h; simp only [List.foldl_cons]
      exact ih _ k v (foldl_opt_insertMax10_mono _ _ h)
  have hmem : ∀ {kv : MidNtState × Int} {ch : Bool × Bool × Bool} {p : State10 × Int},
      kv ∈ d → ch ∈ mid5Choices →
      bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch = some p →
      NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d ∧ p.2 ≤ v' := by
    intro kv ch p hkv hch hf hgt
    unfold bridgeMidNtToRun
    suffices ∀ (xs : DPMidNt) (acc : DP10), kv ∈ xs →
        ∃ v', (p.1, v') ∈ xs.foldl (fun a kv' =>
          mid5Choices.foldl (fun a' ch' =>
            match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv'.1 kv'.2 ch' with
            | none => a' | some (k', s') => DP10.insertMax k' s' a') a) acc ∧ p.2 ≤ v' from
      this d [] hkv
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons x xt ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · exact houter_mono xt _ p.1 p.2 (foldl_opt_insertMax10_mem _ hch hf hgt acc)
      · exact ih _ htl
  unfold bridgeMidNtToRunList
  suffices ∀ (xs : DPMidNt) (acc : List (State10 × Int)),
      (∀ kv ∈ xs, kv ∈ d) →
      (∀ p ∈ acc, NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d ∧ p.2 ≤ v') →
      ∀ p ∈ xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
          | none => a | some q => q :: a) acc) acc,
        NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d ∧ p.2 ≤ v' from
    this d [] (fun _ h => h) (fun _ h => by cases h)
  intro xs; induction xs with
  | nil => intro acc _ hacc; exact hacc
  | cons kv tl ih =>
    intro acc hsub hacc; simp only [List.foldl_cons]
    refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
    have hkv_d : kv ∈ d := hsub kv (List.mem_cons_self ..)
    suffices ∀ (cs : List (Bool × Bool × Bool)) (a : List (State10 × Int)),
        (∀ c ∈ cs, c ∈ mid5Choices) →
        (∀ p ∈ a, NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d ∧ p.2 ≤ v') →
        ∀ p ∈ cs.foldl (fun a ch =>
          match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
          | none => a | some q => q :: a) a,
          NEG < p.2 → ∃ v', (p.1, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d ∧ p.2 ≤ v' from
      this mid5Choices acc (fun _ h => h) hacc
    intro cs; induction cs with
    | nil => intro a _ ha; exact ha
    | cons ch ct ihc =>
      intro a hcs ha; simp only [List.foldl_cons]
      refine ihc _ (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) ?_
      cases hf : bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
      | none => exact ha
      | some q =>
        intro p hp hgt
        rcases List.mem_cons.mp hp with rfl | hpa
        · exact hmem hkv_d (hcs ch (List.mem_cons_self ..)) hf hgt
        · exact ha p hpa hgt

def bridgeMidNtToR0List (aw aqR : Bool) (ext_wb : Nat) (d : DPMidNt) : List (State13 × Int) :=
  d.foldl (fun acc kv =>
    mid5Choices.foldl (fun a ch =>
      let r := bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch
      if r.2 ≤ NEG then a else r :: a) acc) []

def checkPoolBridgeMidNtToR0Fast (aw aqR : Bool) (ext_wb : Nat)
    (P_out : List DP13) (P_mid : List DPMidNt) : Bool :=
  P_mid.all fun d =>
    let out := bridgeMidNtToR0List aw aqR ext_wb d
    P_out.any fun w => dp13LeList w out

private lemma foldl_max_ge_init_c {α : Type*} (l : List α) (f : α → Int) (a : Int) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_refl _
  | cons _ tl ih => exact le_trans (le_max_left _ _) (ih _)

private lemma foldl_max_ge_mem_c {α : Type*} {l : List α} {f : α → Int} {x : α}
    (hx : x ∈ l) (a : Int) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons _ tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init_c tl f _)
    · exact ih htl _

theorem checkPoolBridgeMidNtToR0Fast_sound
    {aw aqR : Bool} {ext_wb : Nat} {P_out : List DP13} {P_mid : List DPMidNt}
    (h : checkPoolBridgeMidNtToR0Fast aw aqR ext_wb P_out P_mid = true) :
    poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR ext_wb P_mid) = true := by
  unfold poolBridgeMidNtToR0
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, dp13_leBool_of_dp13LeList ?_
    (fun s => by unfold bridgeMidNtToR0; rw [DP13.get_ofFn]; exact foldl_max_ge_init_c _ _ NEG) hle⟩
  have hmem : ∀ {kv : MidNtState × Int} {ch : Bool × Bool × Bool},
      kv ∈ d → ch ∈ mid5Choices →
      let r := bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch
      r.2 ≤ (bridgeMidNtToR0 aw aqR ext_wb d).get r.1 := by
    intro kv ch hkv hch
    dsimp only
    unfold bridgeMidNtToR0
    rw [DP13.get_ofFn]
    have hpair : (kv, ch) ∈ d.flatMap (fun kv' => mid5Choices.map fun ch' => (kv', ch')) := by
      rw [List.mem_flatMap]; exact ⟨kv, hkv, List.mem_map.mpr ⟨ch, hch, rfl⟩⟩
    have hge := foldl_max_ge_mem_c (l := d.flatMap (fun kv' => mid5Choices.map fun ch' => (kv', ch')))
      (f := fun x => let (t, sc) := bridgeMidNtToR0Entry aw aqR ext_wb x.1.1 x.1.2 x.2
        if t == (bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch).1 then sc else NEG) hpair NEG
    simpa only [beq_self_eq_true, ↓reduceIte] using hge
  unfold bridgeMidNtToR0List
  suffices ∀ (xs : DPMidNt) (acc : List (State13 × Int)),
      (∀ kv ∈ xs, kv ∈ d) →
      (∀ p ∈ acc, p.2 ≤ (bridgeMidNtToR0 aw aqR ext_wb d).get p.1) →
      ∀ p ∈ xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          let r := bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch
          if r.2 ≤ NEG then a else r :: a) acc) acc,
        p.2 ≤ (bridgeMidNtToR0 aw aqR ext_wb d).get p.1 from
    this d [] (fun _ h => h) (fun _ h => by cases h)
  intro xs; induction xs with
  | nil => intro acc _ hacc; exact hacc
  | cons kv tl ih =>
    intro acc hsub hacc; simp only [List.foldl_cons]
    refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
    have hkv_d : kv ∈ d := hsub kv (List.mem_cons_self ..)
    suffices ∀ (cs : List (Bool × Bool × Bool)) (a : List (State13 × Int)),
        (∀ c ∈ cs, c ∈ mid5Choices) →
        (∀ p ∈ a, p.2 ≤ (bridgeMidNtToR0 aw aqR ext_wb d).get p.1) →
        ∀ p ∈ cs.foldl (fun a ch =>
          let r := bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch
          if r.2 ≤ NEG then a else r :: a) a,
          p.2 ≤ (bridgeMidNtToR0 aw aqR ext_wb d).get p.1 from
      this mid5Choices acc (fun _ h => h) hacc
    intro cs; induction cs with
    | nil => intro a _ ha; exact ha
    | cons ch ct ihc =>
      intro a hcs ha; simp only [List.foldl_cons]
      refine ihc _ (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) ?_
      intro p hp
      by_cases hneg : (bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch).2 ≤ NEG
      · simp only [hneg, ↓reduceIte] at hp; exact ha p hp
      · simp only [hneg, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hpa
        · exact hmem hkv_d (hcs ch (List.mem_cons_self ..))
        · exact ha p hpa

#print axioms checkPoolExtractOpen6Fast_sound
#print axioms checkPoolBridgeMid5Fast_sound
#print axioms checkPoolBridgeMidNtStepAFast_sound
#print axioms checkPoolBridgeMidNtToRunFast_sound
#print axioms checkPoolBridgeMidNtToR0Fast_sound

end Erdos1066.Lower19_72.CertRuleFast
