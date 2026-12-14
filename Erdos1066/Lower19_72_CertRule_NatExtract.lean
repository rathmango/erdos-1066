module

public import Erdos1066.Lower19_72_CertRule_NatStep
public import Erdos1066.Lower19_72_OuterCertRunner

@[expose] public section

/-!
# Witness-Driven Pure-Kernel Exit & Tail-Closure Bridge (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel witness verifiers for:
1. `poolLeBool DP13.leBool P_out (poolExtractRunToFrontier ... (decodePoolRef vecTree uRef)) = true`
2. `poolLeBool DP13.leBool P_out (poolExtractRunToM1In ... (decodePoolRef vecTree uRef)) = true`
3. `closeJuncPoolNonNeg (.std (poolExtractRunToFrontier ... (decodePoolRef vecTree uRef))) true 0 = true`
   using ONLY **1 witness `(src_idx, ch)` per `d ∈ uRef`** (eliminating `P_out` storage across all
   `SingleIntervalRefuted` tails and finite holes!)
4. `poolLeBool DP6.leBool P_out (poolExtractRunToOpen6 ... (decodePoolRef vecTree uRef)) = true`
5. `poolLeBool DP10.leBool (decodePoolRef vecTree wRef) P_in = true` (entry domination).
-/

namespace Erdos1066.Lower19_72.CertRuleNat

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.CertRuleBase

private lemma foldl_max_ge_init' {α : Type*} (l : List α) (f : α → Int) (a : Int) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_refl _
  | cons hd tl ih => exact le_trans (le_max_left _ _) (ih _)

private lemma foldl_max_ge_mem' {α : Type*} {l : List α} {f : α → Int} {x : α}
    (hx : x ∈ l) (a : Int) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init' tl f _)
    · exact ih htl _

/-! ## Section 1: Reflexivity & `DP13.leBool` Helper -/

theorem dp13_leBool_refl (d : DP13) : DP13.leBool d d = true := by
  unfold DP13.leBool
  rw [List.all_eq_true]
  intro s _
  simp

theorem poolLeBool_dp13_refl (P : List DP13) : poolLeBool DP13.leBool P P = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  intro d hd
  rw [List.any_eq_true]
  exact ⟨d, hd, dp13_leBool_refl d⟩

theorem dp13_leBool_of_forall {w d : DP13} (h : ∀ s : State13, w.get s ≤ d.get s) :
    DP13.leBool w d = true := by
  unfold DP13.leBool
  rw [List.all_eq_true]
  intro s _
  simp [h s]

/-! ## Section 2: Witness-Verified `poolExtractRunToFrontier` & `poolExtractRunToM1In` -/

/-- Packed 13-state witness for one `DP10 → DP13` extraction: 13 packed 9-bit entries
`(src_idx << 3) | ch` (where `ch ∈ 0..3` for Frontier, `ch = 4` for M1In Branch B). -/
def checkExtractFrontier13 (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) (d : DP10) (w : DP13) (wits : List (State13 × Nat × Nat)) : Bool :=
  State13.all.all fun s =>
    if w.get s ≤ NEG then true
    else
      match wits.find? (fun e => e.1 == s) with
      | none => false
      | some (_, src_idx, ch) =>
        checkExtractEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s
          end_ext d s (w.get s) src_idx ch

theorem dp13_leBool_extractFrontier_of_wits
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {end_ext : Nat} {d : DP10} {w : DP13} {wits : List (State13 × Nat × Nat)}
    (h : checkExtractFrontier13 M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s
      end_ext d w wits = true) :
    DP13.leBool w (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d) = true := by
  apply dp13_leBool_of_forall
  intro s
  unfold checkExtractFrontier13 at h
  have hs := List.all_eq_true.mp h s (State13.mem_all s)
  split_ifs at hs with hv
  · exact extractRunToFrontier_ge_of_wit (src_idx := 0) (ch := 0) (by simp [checkExtractEntry, hv])
  · cases hf : wits.find? (fun e => e.1 == s) with
    | none => simp [hf] at hs
    | some e =>
      rcases e with ⟨_, src_idx, ch⟩
      rw [hf] at hs
      exact extractRunToFrontier_ge_of_wit hs

/-- Check `poolLeBool DP13.leBool P_out (poolExtractRunToFrontier ... (decodePoolRef vecTree uRef)) = true`. -/
def checkPoolExtractFrontier (vecTree : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) (P_out : List DP13) :
    PoolRef → List (Nat × List (State13 × Nat × Nat)) → Bool
  | .e, _ => true
  | .c uid off_u uRest, (wi, ew) :: wRest =>
    match P_out[wi]? with
    | none => false
    | some w =>
      checkExtractFrontier13 M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s
        end_ext (decodeVec off_u (vecTree.get uid)) w ew &&
      checkPoolExtractFrontier vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s
        end_ext P_out uRest wRest
  | .c _ _ _, [] => false

theorem poolLeBool_extractFrontier_of_wits {vecTree : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {end_ext : Nat} {P_out : List DP13} {uRef : PoolRef}
    {wits : List (Nat × List (State13 × Nat × Nat))}
    (h : checkPoolExtractFrontier vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s
      end_ext P_out uRef wits = true) :
    poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
        (decodePoolRef vecTree uRef)) = true := by
  unfold poolExtractRunToFrontier
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  induction uRef generalizing wits with
  | e => intro _ hd; cases hd
  | c uid off_u uRest ih =>
    cases wits with
    | nil => simp [checkPoolExtractFrontier] at h
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolExtractFrontier at h
      cases hw : P_out[wi]? with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Bool.and_eq_true] at h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hrest
        · rw [List.any_eq_true]
          exact ⟨w, List.mem_of_getElem? hw, dp13_leBool_extractFrontier_of_wits h.1⟩
        · exact ih h.2 d hrest

/-! ### `extractRunToM1In` Witness Bridge (`ch = 4` = Branch B at `.off true true true`) -/

private lemma extractRunM1BranchB_ge_of_mem
    {M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex : Bool} {d : DP10} {kv : State10 × Int}
    (hkv : kv ∈ d) (hv : NEG < kv.2) (hxq : kv.1.xq = false) :
    let k := kv.1; let v := kv.2
    let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
    let r_M_op : Bool := has_L_M && !t_Mm1_ex
    let sc_b : Int := v + (if s_Mm1_op && k.cs then W_N else 0) +
      (if r_M_op && k.cr then W_N else 0) + (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
    sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0) ≤
      extractRunM1BranchBScore M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex false d := by
  unfold extractRunM1BranchBScore
  simp only [Bool.false_eq_true, ↓reduceIte]
  set f : State10 × Int → Int := fun kv' =>
    if kv'.2 ≤ NEG || kv'.1.xq then NEG
    else
      let k := kv'.1; let v := kv'.2
      let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
      let r_M_op : Bool := has_L_M && !t_Mm1_ex
      let sc_b : Int := v + (if s_Mm1_op && k.cs then W_N else 0) +
        (if r_M_op && k.cr then W_N else 0) + (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
      sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
  have hmono : ∀ (xs : DP10) (a : Int), a ≤ xs.foldl (fun acc kv' =>
      if kv'.2 ≤ NEG || kv'.1.xq then acc
      else
        let k := kv'.1; let v := kv'.2
        let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
        let r_M_op : Bool := has_L_M && !t_Mm1_ex
        let sc_b : Int := v + (if s_Mm1_op && k.cs then W_N else 0) +
          (if r_M_op && k.cr then W_N else 0) + (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
        max acc (sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0))) a := by
    intro xs
    induction xs with
    | nil => intro a; exact le_refl _
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons]
      by_cases hc : (decide (hd.2 ≤ NEG) || hd.1.xq) = true
      · simp only [hc]; exact ih a
      · simp only [hc]; exact le_trans (le_max_left _ _) (ih _)
  suffices ∀ (xs : DP10) (a : Int), kv ∈ xs → f kv ≤ xs.foldl (fun acc kv' =>
      if kv'.2 ≤ NEG || kv'.1.xq then acc
      else
        let k := kv'.1; let v := kv'.2
        let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
        let r_M_op : Bool := has_L_M && !t_Mm1_ex
        let sc_b : Int := v + (if s_Mm1_op && k.cs then W_N else 0) +
          (if r_M_op && k.cr then W_N else 0) + (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
        max acc (sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0))) a by
    have h := this d NEG hkv
    have hng : ¬ (kv.2 ≤ NEG) := by omega
    simpa [f, hng, hxq] using h
  intro xs
  induction xs with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro a hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · have hng : ¬ (kv.2 ≤ NEG) := by omega
      simp only [f, hng, hxq, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact le_trans (le_max_right _ _) (hmono tl _)
    · exact ih _ htl

def checkExtractM1InEntry (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (d : DP10) (s_tgt : State13) (v_tgt : Int) (src_idx ch : Nat) : Bool :=
  if ch == 4 then
    if s_tgt != .off true true true || st_M_is_3 then false
    else
      match d[src_idx]? with
      | none => false
      | some (k, v) =>
        if v ≤ NEG || k.xq then false
        else
          let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
          let r_M_op : Bool := has_L_M && !t_Mm1_ex
          let sc_b : Int := v + (if s_Mm1_op && k.cs then W_N else 0) +
            (if r_M_op && k.cr then W_N else 0) + (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
          decide (v_tgt ≤ sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0))
  else
    checkExtractEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d s_tgt v_tgt src_idx ch

theorem extractRunToM1In_ge_of_wit
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {d : DP10} {s_tgt : State13} {v_tgt : Int} {src_idx ch : Nat}
    (h : checkExtractM1InEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
      d s_tgt v_tgt src_idx ch = true) :
    v_tgt ≤ (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d).get s_tgt := by
  unfold checkExtractM1InEntry at h
  unfold extractRunToM1In
  rw [DP13.get_ofFn]
  by_cases hch : (ch == 4) = true
  · simp only [hch, ↓reduceIte] at h
    by_cases hbad : (s_tgt != .off true true true || st_M_is_3) = true
    · simp only [hbad] at h; cases h
    · simp only [hbad] at h
      cases hd : d[src_idx]? with
      | none => simp [hd] at h
      | some kv =>
        rw [hd] at h
        dsimp only at h
        by_cases hbad2 : (decide (kv.2 ≤ NEG) || kv.1.xq) = true
        · simp only [hbad2] at h; cases h
        · simp only [hbad2] at h
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not, Bool.not_eq_true] at hbad
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, Bool.not_eq_true] at hbad2
          obtain ⟨rfl, rfl⟩ := hbad
          simp only [beq_self_eq_true, ↓reduceIte]
          have hsc : v_tgt ≤ _ := of_decide_eq_true h
          exact le_trans hsc (le_trans (extractRunM1BranchB_ge_of_mem (List.mem_of_getElem? hd) hbad2.1 hbad2.2)
            (le_max_right _ _))
  · simp only [hch] at h
    have hA := extractRunToFrontier_ge_of_wit h
    split_ifs
    · exact le_trans hA (le_max_left _ _)
    · exact hA

def checkExtractM1In13 (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (d : DP10) (w : DP13) (wits : List (State13 × Nat × Nat)) : Bool :=
  State13.all.all fun s =>
    if w.get s ≤ NEG then true
    else
      match wits.find? (fun e => e.1 == s) with
      | none => false
      | some (_, src_idx, ch) =>
        checkExtractM1InEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
          d s (w.get s) src_idx ch

def checkPoolExtractM1In (vecTree : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool) (P_out : List DP13) :
    PoolRef → List (Nat × List (State13 × Nat × Nat)) → Bool
  | .e, _ => true
  | .c uid off_u uRest, (wi, ew) :: wRest =>
    match P_out[wi]? with
    | none => false
    | some w =>
      checkExtractM1In13 M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
        (decodeVec off_u (vecTree.get uid)) w ew &&
      checkPoolExtractM1In vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P_out uRest wRest
  | .c _ _ _, [] => false

theorem poolLeBool_extractM1In_of_wits {vecTree : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {P_out : List DP13} {uRef : PoolRef}
    {wits : List (Nat × List (State13 × Nat × Nat))}
    (h : checkPoolExtractM1In vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P_out uRef wits = true) :
    poolLeBool DP13.leBool P_out
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
        (decodePoolRef vecTree uRef)) = true := by
  unfold poolExtractRunToM1In
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  induction uRef generalizing wits with
  | e => intro _ hd; cases hd
  | c uid off_u uRest ih =>
    cases wits with
    | nil => simp [checkPoolExtractM1In] at h
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolExtractM1In at h
      cases hw : P_out[wi]? with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Bool.and_eq_true] at h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hrest
        · rw [List.any_eq_true]
          refine ⟨w, List.mem_of_getElem? hw, dp13_leBool_of_forall fun s => ?_⟩
          have hs := List.all_eq_true.mp h.1 s (State13.mem_all s)
          split_ifs at hs with hv
          · exact extractRunToM1In_ge_of_wit (src_idx := 0) (ch := 0) (by simp [checkExtractM1InEntry, checkExtractEntry, hv])
          · cases hf : ew.find? (fun e => e.1 == s) with
            | none => simp [hf] at hs
            | some e =>
              rcases e with ⟨_, src_idx, ch⟩
              rw [hf] at hs
              exact extractRunToM1In_ge_of_wit hs
        · exact ih h.2 d hrest

/-! ## Section 3: 1-Witness Tail Closure (`closeJuncPoolNonNeg` at `ra = 0`) -/

/-- Right-closure penalty of `State13` at `ra = 0` (`closeS` + `closeRightScore tL (if tL then 1 else 2)`). -/
def closePen0 (tL : Bool) (s : State13) : Int :=
  (if s.cs then W_N else 0) +
  (if s.xp then (if tL then 1 else 2) * W_N else if s.cp then W_N else 0) +
  (if tL && s.cq then W_N else 0)

private lemma closeS_ge_of_state (d : DP13) (s : State13) (hgt : NEG < d.get s) :
    match s with
    | .empty => d.get .empty ≤ d.closeS.get .empty
    | .off cp cq cs => d.get (.off cp cq cs) + (if cs then W_N else 0) ≤ d.closeS.get (.off cp cq false)
    | .on cq cs => d.get (.on cq cs) + (if cs then W_N else 0) ≤ d.closeS.get (.on cq false) := by
  cases s with
  | empty => simp only [DP13.closeS, DP13.get_ofFn]; exact le_refl _
  | off cp cq cs =>
    cases cs <;> simp [DP13.closeS, hgt]
  | on cq cs =>
    cases cs <;> simp [DP13.closeS, hgt]

theorem closeRightAnchor13_zero_nonneg_of_state {d : DP13} {tL : Bool} {s : State13}
    (hne : s.ne = true) (hgt : NEG < d.get s) (hpos : 0 ≤ d.get s + closePen0 tL s) :
    0 ≤ closeRightAnchor13 d tL 0 := by
  unfold closeRightAnchor13
  simp only [beq_self_eq_true, ↓reduceIte]
  unfold DP13.closeRightScore
  set s0 : State13 := match s with
    | .empty => .empty
    | .off cp cq _ => .off cp cq false
    | .on cq _ => .on cq false
  have hmem : s0 ∈ State13.all := State13.mem_all s0
  have hfold := foldl_max_ge_mem' (f := fun st : State13 =>
    if !st.ne then NEG
    else
      let v := d.closeS.closeS.get st
      if v ≤ NEG then NEG
      else
        let cP : Int := if st.xp then ((if tL then 1 else 2 : Nat) : Int) * W_N else if st.cp then W_N else 0
        let cQ : Int := if tL && st.cq then W_N else 0
        v + cP + cQ) hmem NEG
  refine le_trans ?_ hfold
  clear hfold hmem
  cases s with
  | empty => simp [State13.ne] at hne
  | off cp cq cs =>
    have h1 : d.get (.off cp cq cs) + (if cs then W_N else 0) ≤ d.closeS.get (.off cp cq false) :=
      closeS_ge_of_state d (.off cp cq cs) hgt
    have h2 : d.closeS.get (.off cp cq false) ≤ d.closeS.closeS.get (.off cp cq false) := by
      simp only [DP13.closeS, DP13.get_ofFn]
      exact le_max_left _ _
    have hge : d.get (.off cp cq cs) + (if cs then W_N else 0) ≤ d.closeS.closeS.get (.off cp cq false) :=
      le_trans h1 h2
    have hgt2 : ¬ (d.closeS.closeS.get (.off cp cq false) ≤ NEG) := by
      simp only [closePen0, State13.xp, State13.cp, State13.cq, State13.cs, W_N, NEG] at hge hpos ⊢
      cases tL <;> cases cp <;> cases cq <;> cases cs <;> simp at hge hpos ⊢ <;> omega
    dsimp only [s0]
    simp only [State13.ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt2,
      State13.xp, State13.cp, State13.cq]
    simp only [closePen0, State13.xp, State13.cp, State13.cq, State13.cs, W_N] at hge hpos ⊢
    cases tL <;> cases cp <;> cases cq <;> cases cs <;> simp at hge hpos ⊢ <;> omega
  | on cq cs =>
    have h1 : d.get (.on cq cs) + (if cs then W_N else 0) ≤ d.closeS.get (.on cq false) :=
      closeS_ge_of_state d (.on cq cs) hgt
    have h2 : d.closeS.get (.on cq false) ≤ d.closeS.closeS.get (.on cq false) := by
      simp only [DP13.closeS, DP13.get_ofFn]
      exact le_max_left _ _
    have hge : d.get (.on cq cs) + (if cs then W_N else 0) ≤ d.closeS.closeS.get (.on cq false) :=
      le_trans h1 h2
    have hgt2 : ¬ (d.closeS.closeS.get (.on cq false) ≤ NEG) := by
      simp only [closePen0, State13.xp, State13.cp, State13.cq, State13.cs, W_N, NEG] at hge hpos ⊢
      cases tL <;> cases cq <;> cases cs <;> simp at hge hpos ⊢ <;> omega
    dsimp only [s0]
    simp only [State13.ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt2,
      State13.xp, State13.cq]
    simp only [closePen0, State13.xp, State13.cp, State13.cq, State13.cs, W_N] at hge hpos ⊢
    cases tL <;> cases cq <;> cases cs <;> simp at hge hpos ⊢ <;> omega

/-- 1-witness check verifying `0 ≤ closeRightAnchor13 (extractRunToFrontier ... d) true 0`! -/
def checkExtractClose0One (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (d : DP10) (src_idx ch : Nat) : Bool :=
  match d[src_idx]? with
  | none => false
  | some (k, v) =>
    let xp_b := decide (2 ≤ ch)
    let xp_end := decide (ch % 2 = 1)
    let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false k v xp_b
    if r1.2 ≤ NEG || (r1.1.xp && xp_end) then false
    else
      let r2 := stepPbToEndEdge r1.1 r1.2 0 xp_end
      r2.1.ne && decide (NEG < r2.2) && decide (0 ≤ r2.2 + closePen0 true r2.1)

def checkPoolExtractClose0 (vecTree : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool) :
    PoolRef → List (Nat × Nat) → Bool
  | .e, _ => true
  | .c uid off_u uRest, (src_idx, ch) :: wRest =>
    checkExtractClose0One M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
      (decodeVec off_u (vecTree.get uid)) src_idx ch &&
    checkPoolExtractClose0 vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 uRest wRest
  | .c _ _ _, [] => false

theorem closeJuncPoolNonNeg_extractFrontier_of_wits {vecTree : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool} {uRef : PoolRef}
    {wits : List (Nat × Nat)}
    (h : checkPoolExtractClose0 vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 uRef wits = true) :
    closeJuncPoolNonNeg
      (.std (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0
        (decodePoolRef vecTree uRef))) true 0 = true := by
  unfold closeJuncPoolNonNeg poolCloseRightAnchor13NonNeg poolExtractRunToFrontier
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨d, hd, rfl⟩ := mem_paretoMap hy
  simp only [decide_eq_true_eq]
  suffices ∀ (pr : PoolRef) (ws : List (Nat × Nat)),
      checkPoolExtractClose0 vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 pr ws = true →
      ∀ d' ∈ decodePoolRef vecTree pr,
        0 ≤ closeRightAnchor13
          (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d') true 0 from
    this uRef wits h d hd
  intro pr
  induction pr with
  | e => intro _ _ _ hmem; cases hmem
  | c uid off_u uRest ih =>
    intro ws hchk d' hmem
    cases ws with
    | nil => simp [checkPoolExtractClose0] at hchk
    | cons wt wRest =>
      rcases wt with ⟨src_idx, ch⟩
      simp only [checkPoolExtractClose0, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have h1 := hchk.1
        unfold checkExtractClose0One at h1
        cases hd' : (decodeVec off_u (vecTree.get uid))[src_idx]? with
        | none => simp [hd'] at h1
        | some kv =>
          rw [hd'] at h1
          dsimp only at h1
          split_ifs at h1 with hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          set r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false
            kv.1 kv.2 (decide (2 ≤ ch))
          set r2 := stepPbToEndEdge r1.1 r1.2 0 (decide (ch % 2 = 1))
          have hge : r2.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0
              (decodeVec off_u (vecTree.get uid))).get r2.1 := by
            apply extractRunToFrontier_ge_of_wit (src_idx := src_idx) (ch := ch)
            unfold checkExtractEntry
            have hng : ¬ r2.2 ≤ NEG := by omega
            simp only [hng, ↓reduceIte, hd']
            rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad)]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨rfl, le_refl _⟩
          exact closeRightAnchor13_zero_nonneg_of_state h1.1.1 (lt_of_lt_of_le h1.1.2 hge) (by omega)
      · exact ih wRest hchk.2 d' hrest

/-! ## Section 4: `stepPlain 0 tL true false` + `extractRunToFrontier ... 1` Witness Bridge (`m5e`/`mnte`/`doubleEnd`) -/

private lemma stepPlain_ge_of_edge {d : DP13} {ext_next : Nat} {edge_is_tri prev_q_alive merge_q : Bool}
    (s : State13) (xp_n : Bool) :
    let r := DP13.stepPlainEdge s (d.closeS.get s) ext_next edge_is_tri prev_q_alive merge_q xp_n
    r.2 ≤ (d.stepPlain ext_next edge_is_tri prev_q_alive merge_q).get r.1 := by
  intro r
  unfold DP13.stepPlain
  rw [DP13.get_ofFn]
  have hmem : (s, xp_n) ∈ DP13.stateBoolPairs := by
    unfold DP13.stateBoolPairs
    rw [List.mem_flatMap]
    refine ⟨s, State13.mem_all s, ?_⟩
    cases xp_n <;> simp
  have h := foldl_max_ge_mem' (f := fun sb : State13 × Bool =>
    let (t, sc) := DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2
    if t == r.1 then sc else NEG) hmem NEG
  simpa [r] using h

private lemma stepPlainEdge_mono {s : State13} {v₁ v₂ : Int} (hle : v₁ ≤ v₂)
    (ext_next : Nat) (edge_is_tri prev_q_alive merge_q xp_n : Bool)
    (hgt : NEG < v₁) (hno : (s.xp && xp_n) = false) :
    (DP13.stepPlainEdge s v₁ ext_next edge_is_tri prev_q_alive merge_q xp_n).1 =
      (DP13.stepPlainEdge s v₂ ext_next edge_is_tri prev_q_alive merge_q xp_n).1 ∧
    (DP13.stepPlainEdge s v₁ ext_next edge_is_tri prev_q_alive merge_q xp_n).2 ≤
      (DP13.stepPlainEdge s v₂ ext_next edge_is_tri prev_q_alive merge_q xp_n).2 := by
  have h1 : ¬ v₁ ≤ NEG := by omega
  have h2 : ¬ v₂ ≤ NEG := by omega
  unfold DP13.stepPlainEdge
  simp [h1, h2, hno]
  omega

/-- Single-entry witness for `(extractRunToFrontier ... false 1 d).stepPlain 0 tL true false`,
with `ch = 4 * xp_b + 2 * xp_end + xp_n ∈ 0..7` (note `leave_s = false` implies `r2.1.cs = false`). -/
def checkExtractPlainEntry (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool)
    (d : DP10) (s_tgt : State13) (v_tgt : Int) (src_idx ch : Nat) : Bool :=
  if v_tgt ≤ NEG then true
  else
    match d[src_idx]? with
    | none => false
    | some (k, v) =>
      let xp_b := decide (4 ≤ ch)
      let xp_end := decide ((ch / 2) % 2 = 1)
      let xp_n := decide (ch % 2 = 1)
      let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false k v xp_b
      if r1.2 ≤ NEG || (r1.1.xp && xp_end) then false
      else
        let r2 := stepPbToEndEdge r1.1 r1.2 1 xp_end
        if r2.2 ≤ NEG || r2.1.cs || (r2.1.xp && xp_n) then false
        else
          let r3 := DP13.stepPlainEdge r2.1 r2.2 0 tL true false xp_n
          (r3.1 == s_tgt) && decide (v_tgt ≤ r3.2)

private lemma closeS_ge_of_cs_false (d : DP13) (s : State13) (hcs : s.cs = false) :
    d.get s ≤ d.closeS.get s := by
  cases s with
  | empty => simp only [DP13.closeS, DP13.get_ofFn]; exact le_refl _
  | off cp cq cs =>
    simp [State13.cs] at hcs; subst hcs
    simp only [DP13.closeS, DP13.get_ofFn]; exact le_max_left _ _
  | on cq cs =>
    simp [State13.cs] at hcs; subst hcs
    simp only [DP13.closeS, DP13.get_ofFn]; exact le_max_left _ _

theorem stepPlain_extractFrontier_ge_of_wit
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool}
    {d : DP10} {s_tgt : State13} {v_tgt : Int} {src_idx ch : Nat}
    (h : checkExtractPlainEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL
      d s_tgt v_tgt src_idx ch = true) :
    v_tgt ≤ ((extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d).stepPlain
      0 tL true false).get s_tgt := by
  unfold checkExtractPlainEntry at h
  by_cases hv : v_tgt ≤ NEG
  · simp only [hv, ↓reduceIte] at h
    unfold DP13.stepPlain
    rw [DP13.get_ofFn]
    exact le_trans hv (foldl_max_ge_init' _ _ NEG)
  · simp only [hv, ↓reduceIte] at h
    cases hd : d[src_idx]? with
    | none => simp [hd] at h
    | some kv =>
      rw [hd] at h
      dsimp only at h
      set xp_b := decide (4 ≤ ch)
      set xp_end := decide ((ch / 2) % 2 = 1)
      set xp_n := decide (ch % 2 = 1)
      set r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 xp_b
      by_cases hbad1 : (decide (r1.2 ≤ NEG) || (r1.1.xp && xp_end)) = true
      · rw [ite_eq_left_iff.mpr (fun hb => absurd hbad1 hb)] at h; cases h
      · rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad1)] at h
        set r2 := stepPbToEndEdge r1.1 r1.2 1 xp_end
        by_cases hbad2 : (decide (r2.2 ≤ NEG) || r2.1.cs || (r2.1.xp && xp_n)) = true
        · rw [ite_eq_left_iff.mpr (fun hb => absurd hbad2 hb)] at h; cases h
        · rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad2)] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, Bool.not_eq_true] at hbad2
          have hge2 : r2.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d).get r2.1 := by
            apply extractRunToFrontier_ge_of_wit (src_idx := src_idx) (ch := (if xp_b then 2 else 0) + (if xp_end then 1 else 0))
            unfold checkExtractEntry
            have hng : ¬ r2.2 ≤ NEG := by omega
            have hxb : decide (2 ≤ (if xp_b then 2 else 0) + (if xp_end then 1 else 0)) = xp_b := by
              cases xp_b <;> cases xp_end <;> rfl
            have hxe : decide (((if xp_b then 2 else 0) + (if xp_end then 1 else 0)) % 2 = 1) = xp_end := by
              cases xp_b <;> cases xp_end <;> rfl
            simp only [hng, ↓reduceIte, hd, hxb, hxe]
            rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad1)]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨rfl, le_refl _⟩
          have hcs : r2.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d).closeS.get r2.1 :=
            le_trans hge2 (closeS_ge_of_cs_false _ r2.1 hbad2.1.2)
          obtain ⟨heq3, hle3⟩ := stepPlainEdge_mono hcs 0 tL true false xp_n hbad2.1.1 hbad2.2
          have hsp := stepPlain_ge_of_edge
            (d := extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d)
            (ext_next := 0) (edge_is_tri := tL) (prev_q_alive := true) (merge_q := false) r2.1 xp_n
          rw [← h.1, heq3]
          exact le_trans h.2 (le_trans hle3 hsp)

/-- 1-witness check verifying `closeJuncPoolNonNeg (.std (poolStepPlain13 0 tL true false (poolExtractRunToFrontier ... false 1 P))) tL 0 = true`! -/
def checkExtractPlainClose0One (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool)
    (d : DP10) (src_idx ch : Nat) : Bool :=
  match d[src_idx]? with
  | none => false
  | some (k, v) =>
    let xp_b := decide (4 ≤ ch)
    let xp_end := decide ((ch / 2) % 2 = 1)
    let xp_n := decide (ch % 2 = 1)
    let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false k v xp_b
    if r1.2 ≤ NEG || (r1.1.xp && xp_end) then false
    else
      let r2 := stepPbToEndEdge r1.1 r1.2 1 xp_end
      if r2.2 ≤ NEG || r2.1.cs || (r2.1.xp && xp_n) then false
      else
        let r3 := DP13.stepPlainEdge r2.1 r2.2 0 tL true false xp_n
        r3.1.ne && decide (NEG < r3.2) && decide (0 ≤ r3.2 + closePen0 tL r3.1)

def checkPoolExtractPlainClose0 (vecTree : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool) :
    PoolRef → List (Nat × Nat) → Bool
  | .e, _ => true
  | .c uid off_u uRest, (src_idx, ch) :: wRest =>
    checkExtractPlainClose0One M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL
      (decodeVec off_u (vecTree.get uid)) src_idx ch &&
    checkPoolExtractPlainClose0 vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL uRest wRest
  | .c _ _ _, [] => false

theorem closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits {vecTree : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool} {uRef : PoolRef}
    {wits : List (Nat × Nat)}
    (h : checkPoolExtractPlainClose0 vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL uRef wits = true) :
    closeJuncPoolNonNeg
      (.std (DPEval.poolStepPlain13 0 tL true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1
          (decodePoolRef vecTree uRef)))) tL 0 = true := by
  unfold closeJuncPoolNonNeg poolCloseRightAnchor13NonNeg DPEval.poolStepPlain13 poolExtractRunToFrontier
  rw [List.all_eq_true]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_paretoMap hz
  obtain ⟨d, hd, rfl⟩ := mem_paretoMap hy
  simp only [decide_eq_true_eq]
  suffices ∀ (pr : PoolRef) (ws : List (Nat × Nat)),
      checkPoolExtractPlainClose0 vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL pr ws = true →
      ∀ d' ∈ decodePoolRef vecTree pr,
        0 ≤ closeRightAnchor13
          ((extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d').stepPlain 0 tL true false) tL 0 from
    this uRef wits h d hd
  intro pr
  induction pr with
  | e => intro _ _ _ hmem; cases hmem
  | c uid off_u uRest ih =>
    intro ws hchk d' hmem
    cases ws with
    | nil => simp [checkPoolExtractPlainClose0] at hchk
    | cons wt wRest =>
      rcases wt with ⟨src_idx, ch⟩
      simp only [checkPoolExtractPlainClose0, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have h1 := hchk.1
        unfold checkExtractPlainClose0One at h1
        cases hd' : (decodeVec off_u (vecTree.get uid))[src_idx]? with
        | none => simp [hd'] at h1
        | some kv =>
          rw [hd'] at h1
          dsimp only at h1
          set xp_b := decide (4 ≤ ch)
          set xp_end := decide ((ch / 2) % 2 = 1)
          set xp_n := decide (ch % 2 = 1)
          set r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 xp_b
          by_cases hbad1 : (decide (r1.2 ≤ NEG) || (r1.1.xp && xp_end)) = true
          · rw [ite_eq_left_iff.mpr (fun hb => absurd hbad1 hb)] at h1; cases h1
          · rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad1)] at h1
            set r2 := stepPbToEndEdge r1.1 r1.2 1 xp_end
            by_cases hbad2 : (decide (r2.2 ≤ NEG) || r2.1.cs || (r2.1.xp && xp_n)) = true
            · rw [ite_eq_left_iff.mpr (fun hb => absurd hbad2 hb)] at h1; cases h1
            · rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad2)] at h1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
              set r3 := DP13.stepPlainEdge r2.1 r2.2 0 tL true false xp_n
              have hge3 : r3.2 ≤ ((extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1
                  (decodeVec off_u (vecTree.get uid))).stepPlain 0 tL true false).get r3.1 := by
                apply stepPlain_extractFrontier_ge_of_wit (src_idx := src_idx) (ch := ch)
                unfold checkExtractPlainEntry
                have hng : ¬ r3.2 ≤ NEG := by omega
                simp only [hng, ↓reduceIte, hd']
                rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad1)]
                rw [ite_eq_right_iff.mpr (fun hb => absurd hb hbad2)]
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                exact ⟨rfl, le_refl _⟩
              exact closeRightAnchor13_zero_nonneg_of_state h1.1.1 (lt_of_lt_of_le h1.1.2 hge3) (by omega)
      · exact ih wRest hchk.2 d' hrest

/-! ## Section 5: Chunked `EdgeChkL` Concatenation (Arbitrary `T.closedOK` Splitting) -/

def EdgeChkL.append : EdgeChkL → EdgeChkL → EdgeChkL
  | .e, b => b
  | .c c1 c2 p pw tl, b => .c c1 c2 p pw (tl.append b)

theorem EdgeChkL.toEdges_append (a b : EdgeChkL) :
    (a.append b).toEdges = a.toEdges ++ b.toEdges := by
  induction a with
  | e => rfl
  | c c1 c2 p pw tl ih => simp [EdgeChkL.append, EdgeChkL.toEdges, ih]

theorem checkEdgeChkL_append {N : Nat} {vecTree : T16 Vec} {nodeTree : T16 PoolRef}
    {a b : EdgeChkL}
    (ha : checkEdgeChkL N vecTree nodeTree a = true)
    (hb : checkEdgeChkL N vecTree nodeTree b = true) :
    checkEdgeChkL N vecTree nodeTree (a.append b) = true := by
  induction a with
  | e => exact hb
  | c c1 c2 p pw tl ih =>
    unfold EdgeChkL.append checkEdgeChkL
    unfold checkEdgeChkL at ha
    cases hc1 : Nat.ble (Nat.add c1 1) N with
    | false => simp [hc1] at ha
    | true =>
      rw [hc1] at ha
      cases hc2 : Nat.ble (Nat.add c2 1) N with
      | false => simp [hc2] at ha
      | true =>
        rw [hc2] at ha
        cases hs : checkPoolStepNat vecTree p (nodeTree.get c2) (nodeTree.get c1) pw with
        | false => simp [hs] at ha
        | true =>
          rw [hs] at ha
          exact ih ha

/-! ## Section 6: `poolStepPlain13 ∘ poolExtractRunToFrontier`, `DP10` Entry & `PoolRef` Domination -/

def checkExtractPlain13 (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool)
    (d : DP10) (w : DP13) (wits : List (State13 × Nat × Nat)) : Bool :=
  State13.all.all fun s =>
    if w.get s ≤ NEG then true
    else
      match wits.find? (fun e => e.1 == s) with
      | none => false
      | some (_, src_idx, ch) =>
        checkExtractPlainEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL
          d s (w.get s) src_idx ch

def checkPoolExtractPlain (vecTree : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool) (P_out : List DP13) :
    PoolRef → List (Nat × List (State13 × Nat × Nat)) → Bool
  | .e, _ => true
  | .c uid off_u uRest, (wi, ew) :: wRest =>
    match P_out[wi]? with
    | none => false
    | some w =>
      checkExtractPlain13 M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL
        (decodeVec off_u (vecTree.get uid)) w ew &&
      checkPoolExtractPlain vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL P_out uRest wRest
  | .c _ _ _, [] => false

theorem poolLeBool_stepPlain_extractFrontier_of_wits {vecTree : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL : Bool}
    {P_out : List DP13} {uRef : PoolRef}
    {wits : List (Nat × List (State13 × Nat × Nat))}
    (h : checkPoolExtractPlain vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL P_out uRef wits = true) :
    poolLeBool DP13.leBool P_out
      (DPEval.poolStepPlain13 0 tL true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1
          (decodePoolRef vecTree uRef))) = true := by
  unfold DPEval.poolStepPlain13 poolExtractRunToFrontier
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨d, hd, rfl⟩ := mem_paretoMap hy
  suffices ∀ (pr : PoolRef) (ws : List (Nat × List (State13 × Nat × Nat))),
      checkPoolExtractPlain vecTree M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 tL P_out pr ws = true →
      ∀ d' ∈ decodePoolRef vecTree pr,
        P_out.any (fun w => DP13.leBool w
          ((extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d').stepPlain 0 tL true false)) = true from
    this uRef wits h d hd
  intro pr
  induction pr with
  | e => intro _ _ _ hm; cases hm
  | c uid off_u uRest ih =>
    intro ws hchk d' hm
    cases ws with
    | nil => simp [checkPoolExtractPlain] at hchk
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolExtractPlain at hchk
      cases hw : P_out[wi]? with
      | none => simp [hw] at hchk
      | some w =>
        simp only [hw, Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hm with rfl | hrest
        · rw [List.any_eq_true]
          refine ⟨w, List.mem_of_getElem? hw, dp13_leBool_of_forall fun s => ?_⟩
          have hs := List.all_eq_true.mp hchk.1 s (State13.mem_all s)
          split_ifs at hs with hv
          · exact stepPlain_extractFrontier_ge_of_wit (src_idx := 0) (ch := 0) (by simp [checkExtractPlainEntry, hv])
          · cases hf : ew.find? (fun e => e.1 == s) with
            | none => simp [hf] at hs
            | some e =>
              rcases e with ⟨_, src_idx, ch⟩
              rw [hf] at hs
              exact stepPlain_extractFrontier_ge_of_wit hs
        · exact ih wt hchk.2 d' hrest

/-- Witnessed `DP10` entry domination: `poolLeBool DP10.leBool (decodePoolRef vecTree wRef) P_in = true`. -/
def checkPoolLeDP10 (vecTree : T16 Vec) (wRef : PoolRef) : List DP10 → List Nat → Bool
  | [], _ => true
  | d :: dRest, wi :: wRest =>
    match wRef.getAt wi with
    | none => false
    | some (wid, off_w) =>
      DP10.leBool (decodeVec off_w (vecTree.get wid)) d &&
      checkPoolLeDP10 vecTree wRef dRest wRest
  | _ :: _, [] => false

theorem poolLeBool_dp10_of_wits {vecTree : T16 Vec} {wRef : PoolRef}
    {P_in : List DP10} {wits : List Nat}
    (h : checkPoolLeDP10 vecTree wRef P_in wits = true) :
    poolLeBool DP10.leBool (decodePoolRef vecTree wRef) P_in = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  induction P_in generalizing wits with
  | nil => intro _ hd; cases hd
  | cons d dRest ih =>
    cases wits with
    | nil => simp [checkPoolLeDP10] at h
    | cons wi wRest =>
      unfold checkPoolLeDP10 at h
      cases hg : wRef.getAt wi with
      | none => simp [hg] at h
      | some wo =>
        rcases wo with ⟨wid, off_w⟩
        simp only [hg, Bool.and_eq_true] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [List.any_eq_true]
          exact ⟨decodeVec off_w (vecTree.get wid), PoolRef.mem_decode_of_getAt hg, h.1⟩
        · exact ih h.2 x hrest

/-- Pure-`Nat` `Vec` domination check (`decodeVec off_w xw ≤ decodeVec off_u xu`). -/
def checkVecMemGe (xu : Vec) (off_u : Nat) (stgt : State10) (v_tgt off_w : Nat) : Bool :=
  let rec go : Vec → Bool
    | .e => false
    | .c s v tl =>
      if s == stgt then
        match Nat.ble (Nat.add v_tgt off_w) (Nat.add v off_u) with
        | true => true
        | false => go tl
      else go tl
  go xu

private lemma checkVecMemGe_sound {xu : Vec} {off_u v_tgt off_w : Nat} {stgt : State10}
    (h : checkVecMemGe xu off_u stgt v_tgt off_w = true) :
    ∃ q ∈ decodeVec off_u xu, q.1 = stgt ∧ (v_tgt : Int) + (off_w : Int) - 4096 ≤ q.2 := by
  unfold checkVecMemGe at h
  induction xu with
  | e => simp [checkVecMemGe.go] at h
  | c s v tl ih =>
    unfold checkVecMemGe.go at h
    by_cases hs : (s == stgt) = true
    · simp only [hs, ↓reduceIte] at h
      cases hb : Nat.ble (Nat.add v_tgt off_w) (Nat.add v off_u) with
      | true =>
        have hle := Nat.le_of_ble_eq_true hb
        change v_tgt + off_w ≤ v + off_u at hle
        have hcast := Int.ofNat_le.mpr hle
        push_cast at hcast
        exact ⟨(s, (v : Int) + (off_u : Int) - 4096), List.mem_cons_self .., eq_of_beq hs, by omega⟩
      | false =>
        rw [hb] at h
        obtain ⟨q, hqm, hq1, hq2⟩ := ih h
        exact ⟨q, List.mem_cons_of_mem _ hqm, hq1, hq2⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q, hqm, hq1, hq2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hqm, hq1, hq2⟩

def checkVecLeNat (xu : Vec) (off_u off_w : Nat) : Vec → Bool
  | .e => true
  | .c stgt v_tgt rest =>
    match checkVecMemGe xu off_u stgt v_tgt off_w with
    | true => checkVecLeNat xu off_u off_w rest
    | false => false

theorem checkVecLeNat_sound {xu xw : Vec} {off_u off_w : Nat}
    (h : checkVecLeNat xu off_u off_w xw = true) :
    DP10.leBool (decodeVec off_w xw) (decodeVec off_u xu) = true := by
  unfold DP10.leBool AssocDP.leBool
  rw [List.all_eq_true]
  induction xw with
  | e => intro _ hp; cases hp
  | c stgt v_tgt rest ih =>
    unfold checkVecLeNat at h
    cases hm : checkVecMemGe xu off_u stgt v_tgt off_w with
    | false => simp [hm] at h
    | true =>
      rw [hm] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · obtain ⟨q, hqm, hq1, hq2⟩ := checkVecMemGe_sound hm
        rw [Bool.or_eq_true]
        right
        rw [List.any_eq_true]
        refine ⟨q, hqm, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hq1, hq2⟩
      · exact ih h p hrest

def checkPoolRefLe (vecTree : T16 Vec) (wRef : PoolRef) : PoolRef → List Nat → Bool
  | .e, _ => true
  | .c uid off_u uRest, wi :: wRest =>
    match wRef.getAt wi with
    | none => false
    | some (wid, off_w) =>
      match checkVecLeNat (vecTree.get uid) off_u off_w (vecTree.get wid) with
      | true => checkPoolRefLe vecTree wRef uRest wRest
      | false => false
  | .c _ _ _, [] => false

theorem poolLeBool_poolRef_of_wits {vecTree : T16 Vec} {wRef uRef : PoolRef} {wits : List Nat}
    (h : checkPoolRefLe vecTree wRef uRef wits = true) :
    poolLeBool DP10.leBool (decodePoolRef vecTree wRef) (decodePoolRef vecTree uRef) = true := by
  unfold poolLeBool
  rw [List.all_eq_true]
  induction uRef generalizing wits with
  | e => intro _ hd; cases hd
  | c uid off_u uRest ih =>
    cases wits with
    | nil => simp [checkPoolRefLe] at h
    | cons wi wRest =>
      unfold checkPoolRefLe at h
      cases hg : wRef.getAt wi with
      | none => simp [hg] at h
      | some wo =>
        rcases wo with ⟨wid, off_w⟩
        rw [hg] at h; dsimp only at h
        cases hc : checkVecLeNat (vecTree.get uid) off_u off_w (vecTree.get wid) with
        | false => simp [hc] at h
        | true =>
          rw [hc] at h
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hrest
          · rw [List.any_eq_true]
            exact ⟨decodeVec off_w (vecTree.get wid), PoolRef.mem_decode_of_getAt hg, checkVecLeNat_sound hc⟩
          · exact ih h d hrest

/-! ## Section 7: Witness-Verified `poolExtractRunToOpen6` (`m5i`/`mnti` Left-to-Corner Bridge) -/

private lemma dp6_insertMax_mem_old {k0 : Open6State} {v0 : Int} {dp : DP6} {k : Open6State} {v : Int}
    (hmem : (k, v) ∈ dp) :
    ∃ v', (k, v') ∈ DP6.insertMax k0 v0 dp ∧ v ≤ v' := by
  induction dp with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP6.insertMax
    rcases List.mem_cons.mp hmem with hEq | htl
    · injection hEq with hk hv; subst hk; subst hv
      by_cases hb : (k0 == k) = true
      · simp only [hb, ↓reduceIte]; exact ⟨max v0 v, List.mem_cons_self .., le_max_right _ _⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨v, List.mem_cons_self .., le_refl _⟩
    · by_cases hb : (k0 == kh) = true
      · simp only [hb, ↓reduceIte]; exact ⟨v, List.mem_cons_of_mem _ htl, le_refl _⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨v', hv'm, hv'le⟩ := ih htl
        exact ⟨v', List.mem_cons_of_mem _ hv'm, hv'le⟩

private lemma dp6_insertMax_mem_new {k0 : Open6State} {v0 : Int} {dp : DP6} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP6.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    unfold DP6.insertMax
    have hng : ¬ v0 ≤ NEG := not_le.mpr hgt
    simp only [hng, ↓reduceIte]
    exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP6.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      have hk : k0 = kh := eq_of_beq hb; subst hk
      exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v', hv'm, hv'le⟩ := ih
      exact ⟨v', List.mem_cons_of_mem _ hv'm, hv'le⟩

def checkExtractOpen6Entry (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool)
    (d : DP10) (k_tgt : Open6State) (v_tgt : Int) (src_idx : Nat) : Bool :=
  if v_tgt ≤ NEG then true
  else
    match d[src_idx]? with
    | none => false
    | some (k, sc_p) =>
      if sc_p ≤ NEG then false
      else
        let s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
        let r_km1_op : Bool := has_L_km1 && !t_km2_ex
        let sc : Int := sc_p +
          (if s_km2_op && k.cs then W_N else 0) +
          (if r_km1_op && k.cr then W_N else 0) +
          (if t_km2_ex && !k.xt && k.ct then W_N else 0)
        let cs_raw : Bool := has_R_km1 && (k.xq || k.xt)
        let k6 : Open6State := DP6.norm
          { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
        (k6 == k_tgt) && decide (NEG < sc) && decide (v_tgt ≤ sc)

theorem extractRunToOpen6_mem_of_wit
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    {d : DP10} {k_tgt : Open6State} {v_tgt : Int} {src_idx : Nat}
    (hgt : NEG < v_tgt)
    (h : checkExtractOpen6Entry L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d k_tgt v_tgt src_idx = true) :
    ∃ v', (k_tgt, v') ∈ extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d ∧ v_tgt ≤ v' := by
  unfold checkExtractOpen6Entry at h
  have hng : ¬ v_tgt ≤ NEG := not_le.mpr hgt
  simp only [hng, ↓reduceIte] at h
  cases hd : d[src_idx]? with
  | none => simp [hd] at h
  | some kv =>
    rw [hd] at h; dsimp only at h
    by_cases hbad : kv.2 ≤ NEG
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, ↓reduceIte] at h
      have ⟨h1, hle⟩ := Bool.and_eq_true _ _ |>.mp h
      have ⟨hk6_b, hsc_b⟩ := Bool.and_eq_true _ _ |>.mp h1
      have hk6 := eq_of_beq hk6_b
      have hsc_gt := of_decide_eq_true hsc_b
      have hle' := of_decide_eq_true hle
      have hmem := List.mem_of_getElem? hd
      unfold extractRunToOpen6
      set s_km2_op := L4_ge_2 && has_R_km2 && !t_km2_ex
      set r_km1_op := has_L_km1 && !t_km2_ex
      set step : DP6 → State10 × Int → DP6 := fun acc kv' =>
        let k := kv'.1; let sc_p := kv'.2
        if sc_p ≤ NEG then acc
        else
          let sc : Int := sc_p +
            (if s_km2_op && k.cs then W_N else 0) +
            (if r_km1_op && k.cr then W_N else 0) +
            (if t_km2_ex && !k.xt && k.ct then W_N else 0)
          let cs_raw : Bool := has_R_km1 && (k.xq || k.xt)
          let k6 : Open6State := DP6.norm
            { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
          DP6.insertMax k6 sc acc
      have hpres : ∀ (xs : DP10) (acc : DP6) (v : Int), (k_tgt, v) ∈ acc →
          ∃ v', (k_tgt, v') ∈ xs.foldl step acc ∧ v ≤ v' := by
        intro xs
        induction xs with
        | nil => intro acc v hm; exact ⟨v, hm, le_refl _⟩
        | cons hd' tl ih =>
          intro acc v hm
          simp only [List.foldl_cons]
          by_cases hneg : hd'.2 ≤ NEG
          · have hst : step acc hd' = acc := by simp [step, hneg]
            rw [hst]; exact ih acc v hm
          · have hst : step acc hd' = DP6.insertMax
                (DP6.norm { xp := hd'.1.xp, xq := hd'.1.xq, cp := hd'.1.cp, cq := hd'.1.cq,
                            cs := has_R_km1 && (hd'.1.xq || hd'.1.xt), ne := hd'.1.ne } has_R_km1)
                (hd'.2 + (if s_km2_op && hd'.1.cs then W_N else 0) +
                  (if r_km1_op && hd'.1.cr then W_N else 0) +
                  (if t_km2_ex && !hd'.1.xt && hd'.1.ct then W_N else 0)) acc := by
              simp only [step, hneg, ↓reduceIte]
            rw [hst]
            obtain ⟨v1, hm1, hle1⟩ := dp6_insertMax_mem_old hm
            obtain ⟨v2, hm2, hle2⟩ := ih _ v1 hm1
            exact ⟨v2, hm2, le_trans hle1 hle2⟩
      suffices ∀ (xs : DP10) (acc : DP6), kv ∈ xs →
          ∃ v', (k_tgt, v') ∈ xs.foldl step acc ∧ v_tgt ≤ v' by
        have hstep_eq : (fun acc (kv' : State10 × Int) =>
          have k := kv'.1; have sc_p := kv'.2
          if sc_p ≤ NEG then acc
          else
            have sc := ((sc_p + if (s_km2_op && k.cs) = true then W_N else 0) +
              if (r_km1_op && k.cr) = true then W_N else 0) +
              if (t_km2_ex && !k.xt && k.ct) = true then W_N else 0
            have cs_raw := has_R_km1 && (k.xq || k.xt)
            have k6 := DP6.norm { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
            DP6.insertMax k6 sc acc) = step := by
          funext acc kv'; rfl
        simpa only [hstep_eq] using this d [] hmem
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons hd' tl ih =>
        intro acc hm
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · have hst : step acc kv = DP6.insertMax k_tgt
              (kv.2 + (if s_km2_op && kv.1.cs then W_N else 0) +
                (if r_km1_op && kv.1.cr then W_N else 0) +
                (if t_km2_ex && !kv.1.xt && kv.1.ct then W_N else 0)) acc := by
            simp only [step, hbad, ↓reduceIte, hk6]
          rw [hst]
          obtain ⟨v1, hm1, hle1⟩ := dp6_insertMax_mem_new (dp := acc) hsc_gt
          obtain ⟨v2, hm2, hle2⟩ := hpres tl _ v1 hm1
          exact ⟨v2, hm2, le_trans hle' (le_trans hle1 hle2)⟩
        · exact ih _ htl

def checkExtractOpen6DP (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool)
    (d : DP10) : DP6 → List Nat → Bool
  | [], _ => true
  | (k, v) :: rest, si :: sRest =>
    checkExtractOpen6Entry L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d k v si &&
    checkExtractOpen6DP L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d rest sRest
  | _ :: _, [] => false

theorem dp6_leBool_extractOpen6_of_wits
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    {d : DP10} {w : DP6} {wits : List Nat}
    (h : checkExtractOpen6DP L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d w wits = true) :
    DP6.leBool w (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d) = true := by
  unfold DP6.leBool AssocDP.leBool
  rw [List.all_eq_true]
  induction w generalizing wits with
  | nil => intro _ hp; cases hp
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    cases wits with
    | nil => simp [checkExtractOpen6DP] at h
    | cons si sRest =>
      simp only [checkExtractOpen6DP, Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · rw [Bool.or_eq_true, decide_eq_true_eq]
        by_cases hv : v ≤ NEG
        · exact Or.inl hv
        · right
          obtain ⟨v', hv'm, hv'le⟩ := extractRunToOpen6_mem_of_wit (not_le.mp hv) h.1
          rw [List.any_eq_true]
          exact ⟨(k, v'), hv'm, by simp [hv'le]⟩
      · exact ih h.2 p hrest

def checkPoolExtractOpen6 (vecTree : T16 Vec)
    (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool) (P_out : List DP6) :
    PoolRef → List (Nat × List Nat) → Bool
  | .e, _ => true
  | .c uid off_u uRest, (wi, ew) :: wRest =>
    match P_out[wi]? with
    | none => false
    | some w =>
      checkExtractOpen6DP L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex
        (decodeVec off_u (vecTree.get uid)) w ew &&
      checkPoolExtractOpen6 vecTree L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P_out uRest wRest
  | .c _ _ _, [] => false

theorem poolLeBool_extractOpen6_of_wits {vecTree : T16 Vec}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    {P_out : List DP6} {uRef : PoolRef} {wits : List (Nat × List Nat)}
    (h : checkPoolExtractOpen6 vecTree L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P_out uRef wits = true) :
    poolLeBool DP6.leBool P_out
      (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex
        (decodePoolRef vecTree uRef)) = true := by
  unfold poolExtractRunToOpen6
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  induction uRef generalizing wits with
  | e => intro _ hd; cases hd
  | c uid off_u uRest ih =>
    cases wits with
    | nil => simp [checkPoolExtractOpen6] at h
    | cons ww wt =>
      rcases ww with ⟨wi, ew⟩
      unfold checkPoolExtractOpen6 at h
      cases hw : P_out[wi]? with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Bool.and_eq_true] at h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hrest
        · rw [List.any_eq_true]
          exact ⟨w, List.mem_of_getElem? hw, dp6_leBool_extractOpen6_of_wits h.1⟩
        · exact ih h.2 d hrest

/-! ## Section 8: `O(1)`-Edge-Lookup `T16`-Adjacency `FixPoolTable` (`mkFixTableAdj`) -/

/-- Witnessed outgoing edge list for a single source node `c1` (kept `private` in cert shards). -/
inductive AdjWits where
  | e : AdjWits
  | c (c2 : Nat) (p : RunColParams) (pw : PairWits) (tl : AdjWits) : AdjWits

/-- Check that `adj : List (Nat × RunColParams)` matches `aw : AdjWits` entry-for-entry and that
every outgoing edge `(c1 → c2, p)` passes `checkPoolStepNat` with `c2 < N`. -/
def checkAdjNode (N : Nat) (vecTree : T16 Vec) (nodeTree : T16 PoolRef) (uRef : PoolRef) :
    List (Nat × RunColParams) → AdjWits → Bool
  | [], .e => true
  | (c2, p) :: adjRest, .c c2' p' pw awRest =>
    match Nat.beq c2 c2' with
    | false => false
    | true =>
    match p == p' with
    | false => false
    | true =>
    match Nat.ble (Nat.add c2 1) N with
    | false => false
    | true =>
    match checkPoolStepNat vecTree p (nodeTree.get c2) uRef pw with
    | true => checkAdjNode N vecTree nodeTree uRef adjRest awRest
    | false => false
  | _, _ => false

/-- Check `len` consecutive nodes starting at `c1 = start` (`start, start+1, ..., start+len-1`). -/
def checkAdjChunk (N : Nat) (vecTree : T16 Vec) (nodeTree : T16 PoolRef)
    (adjTree : T16 (List (Nat × RunColParams))) (witTree : T16 AdjWits) :
    Nat → Nat → Bool
  | _, 0 => true
  | start, len + 1 =>
    match checkAdjNode N vecTree nodeTree (nodeTree.get start) (adjTree.get start) (witTree.get start) with
    | true => checkAdjChunk N vecTree nodeTree adjTree witTree (start + 1) len
    | false => false

/-- Zero-expansion `FixPoolTable` backed by `T16` node pools and `T16` adjacency lists (`O(1)` edge membership!). -/
def mkFixTableAdj (N : Nat) (vecTree : T16 Vec) (nodeTree : T16 PoolRef)
    (adjTree : T16 (List (Nat × RunColParams))) : FixPoolTable where
  pools := List.ofFn (fun i : Fin N => decodePoolRef vecTree (nodeTree.get i.1))
  edges := (List.range N).flatMap fun c1 => (adjTree.get c1).map fun e => (c1, e.1, e.2)

theorem mkFixTableAdj_poolAt {N c : Nat} {vecTree : T16 Vec} {nodeTree : T16 PoolRef}
    {adjTree : T16 (List (Nat × RunColParams))} (hc : c < N) :
    (mkFixTableAdj N vecTree nodeTree adjTree).poolAt c = decodePoolRef vecTree (nodeTree.get c) := by
  unfold FixPoolTable.poolAt mkFixTableAdj
  simp [List.getD_eq_getElem?_getD, hc]

theorem mkFixTableAdj_mem_edges {N c1 c2 : Nat} {p : RunColParams}
    {vecTree : T16 Vec} {nodeTree : T16 PoolRef} {adjTree : T16 (List (Nat × RunColParams))}
    (hc1 : c1 < N) (h : (adjTree.get c1).any (fun e => e.1 == c2 && e.2 == p) = true) :
    (c1, c2, p) ∈ (mkFixTableAdj N vecTree nodeTree adjTree).edges := by
  obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he_eq
  unfold mkFixTableAdj
  rw [List.mem_flatMap]
  refine ⟨c1, List.mem_range.mpr hc1, List.mem_map.mpr ⟨e, he_mem, ?_⟩⟩
  rcases e with ⟨e1, e2⟩
  dsimp only at he_eq ⊢
  rw [he_eq.1, he_eq.2]

private theorem checkAdjNode_sound {N c1 : Nat} {vecTree : T16 Vec} {nodeTree : T16 PoolRef}
    {adjTree : T16 (List (Nat × RunColParams))} {adj : List (Nat × RunColParams)} {aw : AdjWits}
    (hc1 : c1 < N)
    (h : checkAdjNode N vecTree nodeTree (nodeTree.get c1) adj aw = true) :
    ∀ e ∈ adj, checkFixEdge (mkFixTableAdj N vecTree nodeTree adjTree).poolAt c1 e.1 e.2 = true := by
  induction adj generalizing aw with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨c2, p⟩
    cases aw with
    | e => simp [checkAdjNode] at h
    | c c2' p' pw awRest =>
      unfold checkAdjNode at h
      cases hbeq : Nat.beq c2 c2' with
      | false => simp [hbeq] at h
      | true =>
        rw [hbeq] at h
        cases hpeq : (p == p') with
        | false => simp [hpeq] at h
        | true =>
          rw [hpeq] at h
          cases hc2 : Nat.ble (Nat.add c2 1) N with
          | false => simp [hc2] at h
          | true =>
            rw [hc2] at h
            cases hst : checkPoolStepNat vecTree p (nodeTree.get c2) (nodeTree.get c1) pw with
            | false => simp [hst] at h
            | true =>
              rw [hst] at h
              intro e he
              rcases List.mem_cons.mp he with rfl | hrest
              · have hlt2 : c2 < N := by
                  have h2 := Nat.le_of_ble_eq_true hc2; change c2 + 1 ≤ N at h2; omega
                unfold checkFixEdge
                rw [mkFixTableAdj_poolAt hc1, mkFixTableAdj_poolAt hlt2, List.all_eq_true]
                exact checkPoolStepNat_sound hst
              · exact ih h e hrest

theorem checkAdjChunk_sound {N start len : Nat} {vecTree : T16 Vec} {nodeTree : T16 PoolRef}
    {adjTree : T16 (List (Nat × RunColParams))} {witTree : T16 AdjWits}
    (h : checkAdjChunk N vecTree nodeTree adjTree witTree start len = true) :
    ∀ c1, start ≤ c1 → c1 < start + len → c1 < N →
      ∀ e ∈ adjTree.get c1, checkFixEdge (mkFixTableAdj N vecTree nodeTree adjTree).poolAt c1 e.1 e.2 = true := by
  induction len generalizing start with
  | zero => intro c1 hlo hhi; omega
  | succ len ih =>
    unfold checkAdjChunk at h
    cases hn : checkAdjNode N vecTree nodeTree (nodeTree.get start) (adjTree.get start) (witTree.get start) with
    | false => simp [hn] at h
    | true =>
      rw [hn] at h
      intro c1 hlo hhi hc1 e he
      by_cases h0 : c1 = start
      · subst h0; exact checkAdjNode_sound hc1 hn e he
      · exact ih h c1 (by omega) (by omega) hc1 e he

theorem mkFixTableAdj_closedOK_of_nodes {N : Nat} {vecTree : T16 Vec} {nodeTree : T16 PoolRef}
    {adjTree : T16 (List (Nat × RunColParams))}
    (h : ∀ c1 < N, ∀ e ∈ adjTree.get c1,
      checkFixEdge (mkFixTableAdj N vecTree nodeTree adjTree).poolAt c1 e.1 e.2 = true) :
    (mkFixTableAdj N vecTree nodeTree adjTree).closedOK = true := by
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  intro edge hedge
  unfold mkFixTableAdj at hedge
  rw [List.mem_flatMap] at hedge
  obtain ⟨c1, hc1_mem, he_map⟩ := hedge
  have hc1 : c1 < N := List.mem_range.mp hc1_mem
  obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp he_map
  exact h c1 hc1 e he_mem

/-! ## Section 9: O(live-leaves) Sparse `T16 Nat` Invertibility Checker (`checkT16Inv`) -/

/-- Check sparse `T16 Nat` invertibility visiting ONLY non-default (`cid < N`) leaves! -/
def checkT16Inv (N codeMax : Nat) (codeOf : T16 Nat) : T16 Nat → Nat → Nat → Bool
  | .l cid, base, stride =>
    match Nat.ble (Nat.add cid 1) N with
    | false => true
    | true => Nat.beq (codeOf.get cid) base && Nat.ble codeMax (Nat.add base stride)
  | .n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, base, stride =>
    let s16 := Nat.mul 16 stride
    checkT16Inv N codeMax codeOf c0 base s16 &&
    checkT16Inv N codeMax codeOf c1 (Nat.add base stride) s16 &&
    checkT16Inv N codeMax codeOf c2 (Nat.add base (Nat.mul 2 stride)) s16 &&
    checkT16Inv N codeMax codeOf c3 (Nat.add base (Nat.mul 3 stride)) s16 &&
    checkT16Inv N codeMax codeOf c4 (Nat.add base (Nat.mul 4 stride)) s16 &&
    checkT16Inv N codeMax codeOf c5 (Nat.add base (Nat.mul 5 stride)) s16 &&
    checkT16Inv N codeMax codeOf c6 (Nat.add base (Nat.mul 6 stride)) s16 &&
    checkT16Inv N codeMax codeOf c7 (Nat.add base (Nat.mul 7 stride)) s16 &&
    checkT16Inv N codeMax codeOf c8 (Nat.add base (Nat.mul 8 stride)) s16 &&
    checkT16Inv N codeMax codeOf c9 (Nat.add base (Nat.mul 9 stride)) s16 &&
    checkT16Inv N codeMax codeOf c10 (Nat.add base (Nat.mul 10 stride)) s16 &&
    checkT16Inv N codeMax codeOf c11 (Nat.add base (Nat.mul 11 stride)) s16 &&
    checkT16Inv N codeMax codeOf c12 (Nat.add base (Nat.mul 12 stride)) s16 &&
    checkT16Inv N codeMax codeOf c13 (Nat.add base (Nat.mul 13 stride)) s16 &&
    checkT16Inv N codeMax codeOf c14 (Nat.add base (Nat.mul 14 stride)) s16 &&
    checkT16Inv N codeMax codeOf c15 (Nat.add base (Nat.mul 15 stride)) s16

private lemma checkT16Inv_sound_aux {N codeMax : Nat} {codeOf : T16 Nat}
    (t : T16 Nat) :
    ∀ (base stride k : Nat),
      checkT16Inv N codeMax codeOf t base stride = true →
      base + stride * k < codeMax →
      t.get k < N →
      codeOf.get (t.get k) = base + stride * k := by
  induction t with
  | l cid =>
    intro base stride k h hlt hcid
    unfold checkT16Inv at h
    have hb : Nat.ble (Nat.add cid 1) N = true := by
      rw [Nat.ble_eq]; change cid + 1 ≤ N; exact hcid
    rw [hb] at h
    simp only [Bool.and_eq_true] at h
    have heq : codeOf.get cid = base := Nat.eq_of_beq_eq_true h.1
    have hge : codeMax ≤ base + stride := Nat.le_of_ble_eq_true h.2
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
      have hmul : stride * 1 ≤ stride * k := Nat.mul_le_mul_left stride hk1
      omega
    subst hk0
    simpa [T16.get] using heq
  | n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    intro base stride k h hlt hcid
    unfold checkT16Inv at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
    set q := k / 16
    set r := k % 16
    have hr_lt : r < 16 := Nat.mod_lt k (by decide)
    have hkq : k = r + 16 * q := by
      have := Nat.div_add_mod k 16; omega
    have hstep : ∀ (d : Nat) (cd : T16 Nat)
        (ih : ∀ b s k', checkT16Inv N codeMax codeOf cd b s = true → b + s * k' < codeMax → cd.get k' < N → codeOf.get (cd.get k') = b + s * k'),
        r = d →
        checkT16Inv N codeMax codeOf cd (Nat.add base (Nat.mul d stride)) (Nat.mul 16 stride) = true →
        cd.get q < N →
        codeOf.get (cd.get q) = base + stride * k := by
      intro d cd ih hrd hcd hqlt
      have hrew : (base + d * stride) + (16 * stride) * q = base + stride * k := by
        rw [hkq, hrd]; ring
      have hrec := ih (Nat.add base (Nat.mul d stride)) (Nat.mul 16 stride) q hcd
        (by change (base + d * stride) + (16 * stride) * q < codeMax; rw [hrew]; exact hlt) hqlt
      simpa [Nat.add_eq, Nat.mul_eq, hrew] using hrec
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c0.get q := by
        rw [T16.get, show Nat.mod k 16 = 0 from hr]; rfl
      rw [hget] at hcid ⊢
      exact hstep 0 c0 ih0 hr (by simpa [Nat.mul_eq, Nat.add_eq] using h0) hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c1.get q := by
        rw [T16.get, show Nat.mod k 16 = 1 from hr]; rfl
      rw [hget] at hcid ⊢
      exact hstep 1 c1 ih1 hr (by simpa [Nat.mul_eq, Nat.add_eq] using h1) hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c2.get q := by
        rw [T16.get, show Nat.mod k 16 = 2 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 2 c2 ih2 hr h2 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c3.get q := by
        rw [T16.get, show Nat.mod k 16 = 3 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 3 c3 ih3 hr h3 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c4.get q := by
        rw [T16.get, show Nat.mod k 16 = 4 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 4 c4 ih4 hr h4 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c5.get q := by
        rw [T16.get, show Nat.mod k 16 = 5 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 5 c5 ih5 hr h5 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c6.get q := by
        rw [T16.get, show Nat.mod k 16 = 6 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 6 c6 ih6 hr h6 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c7.get q := by
        rw [T16.get, show Nat.mod k 16 = 7 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 7 c7 ih7 hr h7 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c8.get q := by
        rw [T16.get, show Nat.mod k 16 = 8 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 8 c8 ih8 hr h8 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c9.get q := by
        rw [T16.get, show Nat.mod k 16 = 9 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 9 c9 ih9 hr h9 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c10.get q := by
        rw [T16.get, show Nat.mod k 16 = 10 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 10 c10 ih10 hr h10 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c11.get q := by
        rw [T16.get, show Nat.mod k 16 = 11 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 11 c11 ih11 hr h11 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c12.get q := by
        rw [T16.get, show Nat.mod k 16 = 12 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 12 c12 ih12 hr h12 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c13.get q := by
        rw [T16.get, show Nat.mod k 16 = 13 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 13 c13 ih13 hr h13 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c14.get q := by
        rw [T16.get, show Nat.mod k 16 = 14 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 14 c14 ih14 hr h14 hcid
    · have hget : (T16.n c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get k = c15.get q := by
        rw [T16.get, show Nat.mod k 16 = 15 from hr]; rfl
      rw [hget] at hcid ⊢; exact hstep 15 c15 ih15 hr h15 hcid

theorem checkT16Inv_sound {N codeMax : Nat} {codeOf t : T16 Nat}
    (h : checkT16Inv N codeMax codeOf t 0 1 = true) {k : Nat}
    (hk : k < codeMax) (hlt : t.get k < N) :
    codeOf.get (t.get k) = k := by
  simpa using checkT16Inv_sound_aux t 0 1 k h (by simpa using hk) hlt

#print axioms poolLeBool_dp13_refl
#print axioms poolLeBool_extractFrontier_of_wits
#print axioms poolLeBool_extractM1In_of_wits
#print axioms closeJuncPoolNonNeg_extractFrontier_of_wits
#print axioms stepPlain_extractFrontier_ge_of_wit
#print axioms closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits
#print axioms checkEdgeChkL_append
#print axioms poolLeBool_stepPlain_extractFrontier_of_wits
#print axioms poolLeBool_dp10_of_wits
#print axioms poolLeBool_poolRef_of_wits
#print axioms poolLeBool_extractOpen6_of_wits
#print axioms mkFixTableAdj_poolAt
#print axioms mkFixTableAdj_mem_edges
#print axioms checkAdjChunk_sound
#print axioms mkFixTableAdj_closedOK_of_nodes
#print axioms checkT16Inv_sound

end Erdos1066.Lower19_72.CertRuleNat
