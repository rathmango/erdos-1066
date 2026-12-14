module

public import Erdos1066.Lower19_72_CertRule_Tails_Cap2Base

@[expose] public section

/-!
# Pure-Kernel Witnessed Checkers for Interior Corner Bridges (`mid5`, `midnt`)

Provides O(1)-entry witnessed checkers (`Eq.refl true` in Lean's kernel, zero `paretoMap`
expansion during proof checking) for:
- `poolBridgeMid5ToRun` (`DP6 → DP10` into `PoolRef`)
- `poolBridgeMidNtStepA` (`DP6 → DPMidNt`)
- `poolBridgeMidNtToRun` (`DPMidNt → DP10` into `PoolRef`)
- `poolBridgeMidNtToR0` + `closeJuncPoolNonNeg` (`DPMidNt → DP13` closed at `ra = 0`)
- `poolLeBool DP6.leBool` (`List DP6 → List DP6`)
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.OuterMergedT

def colIdx5 : V10ColState → Nat
  | .st2 => 0 | .st1L => 1 | .st1R => 2 | .st1X => 3 | .st0 => 4 | .st3 => 5

lemma colIdx5_lt {c : V10ColState} (h : c ≠ .st3) : colIdx5 c < 5 := by
  cases c with
  | st3 => exact absurd rfl h
  | _ => decide

lemma colIdx5_inj {c1 c2 : V10ColState} (h1 : c1 ≠ .st3) (h2 : c2 ≠ .st3) (he : colIdx5 c1 = colIdx5 c2) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp_all [colIdx5]

/-! ### 1. Generic `insertMax` Monotonicity & Membership Lemmas (`DP10`, `DPMidNt`) -/

private theorem dp10_insertMax_mono {k0 k : State10} {v0 v : Int} {dp : DP10}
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

private theorem dp10_insertMax_self {k0 : State10} {v0 : Int} {dp : DP10} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP10.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    unfold DP10.insertMax
    have hng : ¬ v0 ≤ NEG := not_le.mpr hgt
    simp only [hng, ↓reduceIte]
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

private theorem dpMidNt_insertMax_mono {k0 k : MidNtState} {v0 v : Int} {dp : DPMidNt}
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

private theorem dpMidNt_insertMax_self {k0 : MidNtState} {v0 : Int} {dp : DPMidNt} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DPMidNt.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    unfold DPMidNt.insertMax
    have hng : ¬ v0 ≤ NEG := not_le.mpr hgt
    simp only [hng, ↓reduceIte]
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

private theorem foldl_opt_insertMax10_mono {α : Type} (f : α → Option (State10 × Int))
    (xs : List α) {k : State10} {v : Int} {acc : DP10}
    (h : ∃ v', (k, v') ∈ acc ∧ v ≤ v') :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DP10.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x tl ih =>
    simp only [List.foldl_cons]
    cases hf : f x with
    | none => exact ih h
    | some ks => exact ih (dp10_insertMax_mono h)

private theorem foldl_opt_insertMax10_mem {α : Type} (f : α → Option (State10 × Int))
    {xs : List α} {x0 : α} (hx : x0 ∈ xs) {k : State10} {v : Int}
    (hf : f x0 = some (k, v)) (hgt : NEG < v) (acc : DP10) :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DP10.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hf]; exact foldl_opt_insertMax10_mono f tl (dp10_insertMax_self hgt)
    · exact ih htl _

private theorem foldl_opt_insertMaxMidNt_mono {α : Type} (f : α → Option (MidNtState × Int))
    (xs : List α) {k : MidNtState} {v : Int} {acc : DPMidNt}
    (h : ∃ v', (k, v') ∈ acc ∧ v ≤ v') :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DPMidNt.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x tl ih =>
    simp only [List.foldl_cons]
    cases hf : f x with
    | none => exact ih h
    | some ks => exact ih (dpMidNt_insertMax_mono h)

private theorem foldl_opt_insertMaxMidNt_mem {α : Type} (f : α → Option (MidNtState × Int))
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

/-! ### 2. Witnessed `poolBridgeMid5ToRun` (`DP6 → DP10` into `PoolRef`) -/

def checkBridgeMid5Entry (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat)
    (d : DP6) (k_tgt : State10) (v_tgt : Int) (src_idx ch_idx : Nat) : Bool :=
  if v_tgt ≤ NEG then true
  else
    match d[src_idx]?, mid5Choices[ch_idx]? with
    | some (k, sc0), some ch =>
      match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext k sc0 ch with
      | none => false
      | some (k10, sc) => (k10 == k_tgt) && decide (NEG < sc) && decide (v_tgt ≤ sc)
    | _, _ => false

def checkBridgeMid5DP (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat)
    (d : DP6) : DP10 → List (Nat × Nat) → Bool
  | [], _ => true
  | (k, v) :: rest, (si, ci) :: wRest =>
    checkBridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d k v si ci &&
    checkBridgeMid5DP has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d rest wRest
  | _ :: _, [] => false

def checkPoolBridgeMid5 (vecTree : T16 Vec)
    (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat) (wRef : PoolRef) :
    List DP6 → List (Nat × List (Nat × Nat)) → Bool
  | [], _ => true
  | d :: dRest, (wi, ew) :: wRest =>
    match wRef.getAt wi with
    | none => false
    | some (wid, off_w) =>
      checkBridgeMid5DP has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d
        (decodeVec off_w (vecTree.get wid)) ew &&
      checkPoolBridgeMid5 vecTree has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext wRef dRest wRest
  | _ :: _, [] => false

private theorem bridgeMid5ToRun_mem_of_wit
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    {d : DP6} {k_tgt : State10} {v_tgt : Int} {si ci : Nat}
    (hgt : NEG < v_tgt)
    (h : checkBridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d k_tgt v_tgt si ci = true) :
    ∃ v', (k_tgt, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d ∧ v_tgt ≤ v' := by
  unfold checkBridgeMid5Entry at h
  have hng : ¬ v_tgt ≤ NEG := not_le.mpr hgt
  simp only [hng, ↓reduceIte] at h
  cases hd : d[si]? with
  | none => simp [hd] at h
  | some kv =>
    cases hc : mid5Choices[ci]? with
    | none => simp [hd, hc] at h
    | some ch =>
      simp only [hd, hc] at h
      cases hb : bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
      | none => simp [hb] at h
      | some ks =>
        rcases ks with ⟨k1, v1⟩
        simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hk, hsc⟩, hle⟩ := h
        have hkeq : k1 = k_tgt := eq_of_beq hk; subst hkeq
        have hmem_d := List.mem_of_getElem? hd
        have hmem_c := List.mem_of_getElem? hc
        unfold bridgeMid5ToRun
        suffices ∀ (xs : List (Open6State × Int)) (acc : DP10),
            kv ∈ xs →
            ∃ v', (k1, v') ∈ xs.foldl (fun a kv' =>
              mid5Choices.foldl (fun a' ch' =>
                match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv'.1 kv'.2 ch' with
                | none => a' | some (k10, sc) => DP10.insertMax k10 sc a') a) acc ∧ v1 ≤ v' by
          obtain ⟨v', hm', hle'⟩ := this d [] hmem_d
          exact ⟨v', hm', le_trans hle hle'⟩
        intro xs
        induction xs with
        | nil => intro _ hm; cases hm
        | cons x tl ih =>
          intro acc hm
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hm with rfl | htl
          · have h1 := foldl_opt_insertMax10_mem
              (bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2)
              hmem_c hb hsc acc
            have hmono : ∀ (ys : List (Open6State × Int)) (a0 : DP10),
                (∃ v', (k1, v') ∈ a0 ∧ v1 ≤ v') →
                ∃ v', (k1, v') ∈ ys.foldl (fun a kv' =>
                  mid5Choices.foldl (fun a' ch' =>
                    match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv'.1 kv'.2 ch' with
                    | none => a' | some (k10, sc) => DP10.insertMax k10 sc a') a) a0 ∧ v1 ≤ v' := by
              intro ys; induction ys with
              | nil => intro _ h0; exact h0
              | cons z zs ihz =>
                intro a0 h0; simp only [List.foldl_cons]
                exact ihz _ (foldl_opt_insertMax10_mono _ mid5Choices h0)
            exact hmono tl _ h1
          · exact ih _ htl

theorem poolLeBool_bridgeMid5_of_wits {vecTree : T16 Vec}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    {wRef : PoolRef} {P_in : List DP6} {wits : List (Nat × List (Nat × Nat))}
    (h : checkPoolBridgeMid5 vecTree has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext wRef P_in wits = true) :
    poolLeBool DP10.leBool (decodePoolRef vecTree wRef)
      (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P_in) = true := by
  unfold poolBridgeMid5ToRun
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  induction P_in generalizing wits with
  | nil => intro _ hd; cases hd
  | cons d dRest ih =>
    cases wits with
    | nil => simp [checkPoolBridgeMid5] at h
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolBridgeMid5 at h
      cases hg : wRef.getAt wi with
      | none => simp [hg] at h
      | some wo =>
        rcases wo with ⟨wid, off_w⟩
        simp only [hg, Bool.and_eq_true] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]
          refine ⟨decodeVec off_w (vecTree.get wid), PoolRef.mem_decode_of_getAt hg, ?_⟩
          unfold DP10.leBool AssocDP.leBool; rw [List.all_eq_true]
          have hdp := h.1
          clear h hg ih
          generalize hw : decodeVec off_w (vecTree.get wid) = w at hdp ⊢
          clear hw
          induction w generalizing ew with
          | nil => intro _ hp; cases hp
          | cons kv wtl ihw =>
            rcases kv with ⟨k, v⟩
            cases ew with
            | nil => simp [checkBridgeMid5DP] at hdp
            | cons e1 eRest =>
              rcases e1 with ⟨si, ci⟩
              simp only [checkBridgeMid5DP, Bool.and_eq_true] at hdp
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hpt
              · rw [Bool.or_eq_true, decide_eq_true_eq]
                by_cases hv : v ≤ NEG
                · exact Or.inl hv
                · right
                  obtain ⟨v', hm', hle'⟩ := bridgeMid5ToRun_mem_of_wit (not_le.mp hv) hdp.1
                  rw [List.any_eq_true]; exact ⟨(k, v'), hm', by simp [hle']⟩
              · exact ihw eRest hdp.2 p hpt
        · exact ih h.2 x hrest

/-! ### 3. Witnessed `poolBridgeMidNtStepA` (`DP6 → DPMidNt`) -/

def checkBridgeMidNtStepAEntry (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat)
    (d : DP6) (k_tgt : MidNtState) (v_tgt : Int) (src_idx ch_idx : Nat) : Bool :=
  if v_tgt ≤ NEG then true
  else
    match d[src_idx]?, midNtStepAChoices[ch_idx]? with
    | some (k, sc0), some ch =>
      match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa k sc0 ch with
      | none => false
      | some (k5, sc) => (k5 == k_tgt) && decide (NEG < sc) && decide (v_tgt ≤ sc)
    | _, _ => false

def checkBridgeMidNtStepADP (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat)
    (d : DP6) : DPMidNt → List (Nat × Nat) → Bool
  | [], _ => true
  | (k, v) :: rest, (si, ci) :: wRest =>
    checkBridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa d k v si ci &&
    checkBridgeMidNtStepADP L4_is_zero has_sL aqL sa ext_wa d rest wRest
  | _ :: _, [] => false

def checkPoolBridgeMidNtStepA (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat) (P_out : List DPMidNt) :
    List DP6 → List (Nat × List (Nat × Nat)) → Bool
  | [], _ => true
  | d :: dRest, (wi, ew) :: wRest =>
    match P_out[wi]? with
    | none => false
    | some w =>
      checkBridgeMidNtStepADP L4_is_zero has_sL aqL sa ext_wa d w ew &&
      checkPoolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P_out dRest wRest
  | _ :: _, [] => false

private theorem bridgeMidNtStepA_mem_of_wit
    {L4_is_zero has_sL aqL sa : Bool} {ext_wa : Nat}
    {d : DP6} {k_tgt : MidNtState} {v_tgt : Int} {si ci : Nat}
    (hgt : NEG < v_tgt)
    (h : checkBridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa d k_tgt v_tgt si ci = true) :
    ∃ v', (k_tgt, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d ∧ v_tgt ≤ v' := by
  unfold checkBridgeMidNtStepAEntry at h
  have hng : ¬ v_tgt ≤ NEG := not_le.mpr hgt
  simp only [hng, ↓reduceIte] at h
  cases hd : d[si]? with
  | none => simp [hd] at h
  | some kv =>
    cases hc : midNtStepAChoices[ci]? with
    | none => simp [hd, hc] at h
    | some ch =>
      simp only [hd, hc] at h
      cases hb : bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
      | none => simp [hb] at h
      | some ks =>
        rcases ks with ⟨k1, v1⟩
        simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hk, hsc⟩, hle⟩ := h
        have hkeq : k1 = k_tgt := eq_of_beq hk; subst hkeq
        have hmem_d := List.mem_of_getElem? hd
        have hmem_c := List.mem_of_getElem? hc
        unfold bridgeMidNtStepA
        suffices ∀ (xs : List (Open6State × Int)) (acc : DPMidNt),
            kv ∈ xs →
            ∃ v', (k1, v') ∈ xs.foldl (fun a kv' =>
              midNtStepAChoices.foldl (fun a' ch' =>
                match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv'.1 kv'.2 ch' with
                | none => a' | some (k5, sc) => DPMidNt.insertMax k5 sc a') a) acc ∧ v1 ≤ v' by
          obtain ⟨v', hm', hle'⟩ := this d [] hmem_d
          exact ⟨v', hm', le_trans hle hle'⟩
        intro xs
        induction xs with
        | nil => intro _ hm; cases hm
        | cons x tl ih =>
          intro acc hm
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hm with rfl | htl
          · have h1 := foldl_opt_insertMaxMidNt_mem
              (bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2)
              hmem_c hb hsc acc
            have hmono : ∀ (ys : List (Open6State × Int)) (a0 : DPMidNt),
                (∃ v', (k1, v') ∈ a0 ∧ v1 ≤ v') →
                ∃ v', (k1, v') ∈ ys.foldl (fun a kv' =>
                  midNtStepAChoices.foldl (fun a' ch' =>
                    match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv'.1 kv'.2 ch' with
                    | none => a' | some (k5, sc) => DPMidNt.insertMax k5 sc a') a) a0 ∧ v1 ≤ v' := by
              intro ys; induction ys with
              | nil => intro _ h0; exact h0
              | cons z zs ihz =>
                intro a0 h0; simp only [List.foldl_cons]
                exact ihz _ (foldl_opt_insertMaxMidNt_mono _ midNtStepAChoices h0)
            exact hmono tl _ h1
          · exact ih _ htl

theorem poolLeBool_bridgeMidNtStepA_of_wits
    {L4_is_zero has_sL aqL sa : Bool} {ext_wa : Nat}
    {P_out : List DPMidNt} {P_in : List DP6} {wits : List (Nat × List (Nat × Nat))}
    (h : checkPoolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P_out P_in wits = true) :
    poolLeBool DPMidNt.leBool P_out
      (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P_in) = true := by
  unfold poolBridgeMidNtStepA
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  induction P_in generalizing wits with
  | nil => intro _ hd; cases hd
  | cons d dRest ih =>
    cases wits with
    | nil => simp [checkPoolBridgeMidNtStepA] at h
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolBridgeMidNtStepA at h
      cases hg : P_out[wi]? with
      | none => simp [hg] at h
      | some w =>
        simp only [hg, Bool.and_eq_true] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]
          refine ⟨w, List.mem_of_getElem? hg, ?_⟩
          unfold DPMidNt.leBool AssocDP.leBool; rw [List.all_eq_true]
          have hdp := h.1
          clear h hg ih
          induction w generalizing ew with
          | nil => intro _ hp; cases hp
          | cons kv wtl ihw =>
            rcases kv with ⟨k, v⟩
            cases ew with
            | nil => simp [checkBridgeMidNtStepADP] at hdp
            | cons e1 eRest =>
              rcases e1 with ⟨si, ci⟩
              simp only [checkBridgeMidNtStepADP, Bool.and_eq_true] at hdp
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hpt
              · rw [Bool.or_eq_true, decide_eq_true_eq]
                by_cases hv : v ≤ NEG
                · exact Or.inl hv
                · right
                  obtain ⟨v', hm', hle'⟩ := bridgeMidNtStepA_mem_of_wit (not_le.mp hv) hdp.1
                  rw [List.any_eq_true]; exact ⟨(k, v'), hm', by simp [hle']⟩
              · exact ihw eRest hdp.2 p hpt
        · exact ih h.2 x hrest

/-! ### 4. Witnessed `poolBridgeMidNtToRun` (`DPMidNt → DP10` into `PoolRef`) -/

def checkBridgeMidNtToRunEntry (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat)
    (d : DPMidNt) (k_tgt : State10) (v_tgt : Int) (src_idx ch_idx : Nat) : Bool :=
  if v_tgt ≤ NEG then true
  else
    match d[src_idx]?, mid5Choices[ch_idx]? with
    | some (k, sc0), some ch =>
      match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext k sc0 ch with
      | none => false
      | some (k10, sc) => (k10 == k_tgt) && decide (NEG < sc) && decide (v_tgt ≤ sc)
    | _, _ => false

def checkBridgeMidNtToRunDP (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat)
    (d : DPMidNt) : DP10 → List (Nat × Nat) → Bool
  | [], _ => true
  | (k, v) :: rest, (si, ci) :: wRest =>
    checkBridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext d k v si ci &&
    checkBridgeMidNtToRunDP has_rR aw aqR ra ext_wb qR1_ext d rest wRest
  | _ :: _, [] => false

def checkPoolBridgeMidNtToRun (vecTree : T16 Vec)
    (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat) (wRef : PoolRef) :
    List DPMidNt → List (Nat × List (Nat × Nat)) → Bool
  | [], _ => true
  | d :: dRest, (wi, ew) :: wRest =>
    match wRef.getAt wi with
    | none => false
    | some (wid, off_w) =>
      checkBridgeMidNtToRunDP has_rR aw aqR ra ext_wb qR1_ext d
        (decodeVec off_w (vecTree.get wid)) ew &&
      checkPoolBridgeMidNtToRun vecTree has_rR aw aqR ra ext_wb qR1_ext wRef dRest wRest
  | _ :: _, [] => false

private theorem bridgeMidNtToRun_mem_of_wit
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    {d : DPMidNt} {k_tgt : State10} {v_tgt : Int} {si ci : Nat}
    (hgt : NEG < v_tgt)
    (h : checkBridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext d k_tgt v_tgt si ci = true) :
    ∃ v', (k_tgt, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d ∧ v_tgt ≤ v' := by
  unfold checkBridgeMidNtToRunEntry at h
  have hng : ¬ v_tgt ≤ NEG := not_le.mpr hgt
  simp only [hng, ↓reduceIte] at h
  cases hd : d[si]? with
  | none => simp [hd] at h
  | some kv =>
    cases hc : mid5Choices[ci]? with
    | none => simp [hd, hc] at h
    | some ch =>
      simp only [hd, hc] at h
      cases hb : bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
      | none => simp [hb] at h
      | some ks =>
        rcases ks with ⟨k1, v1⟩
        simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hk, hsc⟩, hle⟩ := h
        have hkeq : k1 = k_tgt := eq_of_beq hk; subst hkeq
        have hmem_d := List.mem_of_getElem? hd
        have hmem_c := List.mem_of_getElem? hc
        unfold bridgeMidNtToRun
        suffices ∀ (xs : List (MidNtState × Int)) (acc : DP10),
            kv ∈ xs →
            ∃ v', (k1, v') ∈ xs.foldl (fun a kv' =>
              mid5Choices.foldl (fun a' ch' =>
                match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv'.1 kv'.2 ch' with
                | none => a' | some (k10, sc) => DP10.insertMax k10 sc a') a) acc ∧ v1 ≤ v' by
          obtain ⟨v', hm', hle'⟩ := this d [] hmem_d
          exact ⟨v', hm', le_trans hle hle'⟩
        intro xs
        induction xs with
        | nil => intro _ hm; cases hm
        | cons x tl ih =>
          intro acc hm
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hm with rfl | htl
          · have h1 := foldl_opt_insertMax10_mem
              (bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2)
              hmem_c hb hsc acc
            have hmono : ∀ (ys : List (MidNtState × Int)) (a0 : DP10),
                (∃ v', (k1, v') ∈ a0 ∧ v1 ≤ v') →
                ∃ v', (k1, v') ∈ ys.foldl (fun a kv' =>
                  mid5Choices.foldl (fun a' ch' =>
                    match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv'.1 kv'.2 ch' with
                    | none => a' | some (k10, sc) => DP10.insertMax k10 sc a') a) a0 ∧ v1 ≤ v' := by
              intro ys; induction ys with
              | nil => intro _ h0; exact h0
              | cons z zs ihz =>
                intro a0 h0; simp only [List.foldl_cons]
                exact ihz _ (foldl_opt_insertMax10_mono _ mid5Choices h0)
            exact hmono tl _ h1
          · exact ih _ htl

theorem poolLeBool_bridgeMidNtToRun_of_wits {vecTree : T16 Vec}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    {wRef : PoolRef} {P_in : List DPMidNt} {wits : List (Nat × List (Nat × Nat))}
    (h : checkPoolBridgeMidNtToRun vecTree has_rR aw aqR ra ext_wb qR1_ext wRef P_in wits = true) :
    poolLeBool DP10.leBool (decodePoolRef vecTree wRef)
      (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext P_in) = true := by
  unfold poolBridgeMidNtToRun
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  induction P_in generalizing wits with
  | nil => intro _ hd; cases hd
  | cons d dRest ih =>
    cases wits with
    | nil => simp [checkPoolBridgeMidNtToRun] at h
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolBridgeMidNtToRun at h
      cases hg : wRef.getAt wi with
      | none => simp [hg] at h
      | some wo =>
        rcases wo with ⟨wid, off_w⟩
        simp only [hg, Bool.and_eq_true] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]
          refine ⟨decodeVec off_w (vecTree.get wid), PoolRef.mem_decode_of_getAt hg, ?_⟩
          unfold DP10.leBool AssocDP.leBool; rw [List.all_eq_true]
          have hdp := h.1
          clear h hg ih
          generalize hw : decodeVec off_w (vecTree.get wid) = w at hdp ⊢
          clear hw
          induction w generalizing ew with
          | nil => intro _ hp; cases hp
          | cons kv wtl ihw =>
            rcases kv with ⟨k, v⟩
            cases ew with
            | nil => simp [checkBridgeMidNtToRunDP] at hdp
            | cons e1 eRest =>
              rcases e1 with ⟨si, ci⟩
              simp only [checkBridgeMidNtToRunDP, Bool.and_eq_true] at hdp
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hpt
              · rw [Bool.or_eq_true, decide_eq_true_eq]
                by_cases hv : v ≤ NEG
                · exact Or.inl hv
                · right
                  obtain ⟨v', hm', hle'⟩ := bridgeMidNtToRun_mem_of_wit (not_le.mp hv) hdp.1
                  rw [List.any_eq_true]; exact ⟨(k, v'), hm', by simp [hle']⟩
              · exact ihw eRest hdp.2 p hpt
        · exact ih h.2 x hrest

/-! ### 5. Witnessed `poolBridgeMidNtToR0` + `closeJuncPoolNonNeg` (`ra = 0`) -/

def checkBridgeMidNtToR0Close0One (aw aqR : Bool) (ext_wb : Nat) (d : DPMidNt) (si ci : Nat) : Bool :=
  match d[si]?, mid5Choices[ci]? with
  | some (k, sc0), some ch =>
    let r := bridgeMidNtToR0Entry aw aqR ext_wb k sc0 ch
    r.1.ne && decide (NEG < r.2) && decide (0 ≤ r.2 + closePen0 true r.1)
  | _, _ => false

def checkPoolBridgeMidNtToR0Close0 (aw aqR : Bool) (ext_wb : Nat) :
    List DPMidNt → List (Nat × Nat) → Bool
  | [], _ => true
  | d :: dRest, (si, ci) :: wRest =>
    checkBridgeMidNtToR0Close0One aw aqR ext_wb d si ci &&
    checkPoolBridgeMidNtToR0Close0 aw aqR ext_wb dRest wRest
  | _ :: _, [] => false

private theorem foldl_max_ge_of_mem {α : Type} (f : α → Int) {xs : List α} {x0 : α} (hx : x0 ∈ xs) (acc : Int) :
    f x0 ≤ xs.foldl (fun a x => max a (f x)) acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have hmono : ∀ (ys : List α) (a0 : Int), f x0 ≤ a0 → f x0 ≤ ys.foldl (fun a y => max a (f y)) a0 := by
        intro ys; induction ys with
        | nil => intro _ h0; exact h0
        | cons y ys' ihy => intro a0 h0; simp only [List.foldl_cons]; exact ihy _ (le_trans h0 (le_max_left _ _))
      exact hmono tl _ (le_max_right _ _)
    · exact ih htl _

theorem closeJuncPoolNonNeg_bridgeMidNtToR0_of_wits {aw aqR : Bool} {ext_wb : Nat}
    {P_in : List DPMidNt} {wits : List (Nat × Nat)}
    (h : checkPoolBridgeMidNtToR0Close0 aw aqR ext_wb P_in wits = true) :
    closeJuncPoolNonNeg (.std (poolBridgeMidNtToR0 aw aqR ext_wb P_in)) true 0 = true := by
  unfold closeJuncPoolNonNeg poolBridgeMidNtToR0 poolCloseRightAnchor13NonNeg
  dsimp only
  rw [List.all_eq_true]
  intro dp13 hmem
  obtain ⟨d, hd, rfl⟩ := mem_paretoMap hmem
  suffices ∀ (ps : List DPMidNt) (ws : List (Nat × Nat)),
      checkPoolBridgeMidNtToR0Close0 aw aqR ext_wb ps ws = true →
      ∀ d' ∈ ps, decide (0 ≤ closeRightAnchor13 (bridgeMidNtToR0 aw aqR ext_wb d') true 0) = true from
    this P_in wits h d hd
  intro ps
  induction ps with
  | nil => intro _ _ _ hm; cases hm
  | cons d0 tl ih =>
    intro ws hchk d' hm
    cases ws with
    | nil => simp [checkPoolBridgeMidNtToR0Close0] at hchk
    | cons w1 wt =>
      rcases w1 with ⟨si, ci⟩
      simp only [checkPoolBridgeMidNtToR0Close0, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hm with rfl | htl
      · have h1 := hchk.1
        unfold checkBridgeMidNtToR0Close0One at h1
        cases hds : d'[si]? with
        | none => simp [hds] at h1
        | some kv =>
          cases hcs : mid5Choices[ci]? with
          | none => simp [hds, hcs] at h1
          | some ch =>
            simp only [hds, hcs, Bool.and_eq_true, decide_eq_true_eq] at h1
            obtain ⟨⟨hne, hgt⟩, hge⟩ := h1
            set r := bridgeMidNtToR0Entry aw aqR ext_wb kv.1 kv.2 ch
            have hmem_pair : (kv, ch) ∈ (d'.flatMap fun kv' => mid5Choices.map fun ch' => (kv', ch')) := by
              rw [List.mem_flatMap]
              exact ⟨kv, List.mem_of_getElem? hds, List.mem_map.mpr ⟨ch, List.mem_of_getElem? hcs, rfl⟩⟩
            have hget : r.2 ≤ (bridgeMidNtToR0 aw aqR ext_wb d').get r.1 := by
              unfold bridgeMidNtToR0
              simp only [DP13.get_ofFn]
              have hle := foldl_max_ge_of_mem
                (fun x : (MidNtState × Int) × (Bool × Bool × Bool) =>
                  let (t, sc) := bridgeMidNtToR0Entry aw aqR ext_wb x.1.1 x.1.2 x.2
                  if t == r.1 then sc else NEG) hmem_pair NEG
              simpa [r] using hle
            exact decide_eq_true (closeRightAnchor13_zero_nonneg_of_state hne (by omega) (by omega))
      · exact ih wt hchk.2 d' htl

/-! ### 6. Witnessed `poolLeBool DP6.leBool` -/

def checkPoolLeDP6 (P_out : List DP6) : List DP6 → List Nat → Bool
  | [], _ => true
  | d :: dRest, wi :: wRest =>
    match P_out[wi]? with
    | none => false
    | some w => DP6.leBool w d && checkPoolLeDP6 P_out dRest wRest
  | _ :: _, [] => false

theorem poolLeBool_dp6_of_wits {P_out P_in : List DP6} {wits : List Nat}
    (h : checkPoolLeDP6 P_out P_in wits = true) :
    poolLeBool DP6.leBool P_out P_in = true := by
  unfold poolLeBool; rw [List.all_eq_true]
  induction P_in generalizing wits with
  | nil => intro _ hd; cases hd
  | cons d dRest ih =>
    cases wits with
    | nil => simp [checkPoolLeDP6] at h
    | cons wi wRest =>
      unfold checkPoolLeDP6 at h
      cases hg : P_out[wi]? with
      | none => simp [hg] at h
      | some w =>
        simp only [hg, Bool.and_eq_true] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]; exact ⟨w, List.mem_of_getElem? hg, h.1⟩
        · exact ih h.2 x hrest

#print axioms poolLeBool_bridgeMid5_of_wits
#print axioms poolLeBool_bridgeMidNtStepA_of_wits
#print axioms poolLeBool_bridgeMidNtToRun_of_wits
#print axioms closeJuncPoolNonNeg_bridgeMidNtToR0_of_wits
#print axioms poolLeBool_dp6_of_wits

end Erdos1066.Lower19_72.CertRuleTails
