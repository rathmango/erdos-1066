module

public import Erdos1066.Lower19_72_CertData_Edges

@[expose] public section

namespace Erdos1066.Lower19_72.CertData

open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterCertFast

def checkStateAlignedAux
    (V : Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (ruleGet : Nat → Option RuleSpec)
    (u : Nat) (seen : Nat) :
    List (Nat × Nat × Nat × Nat) → List BaseEdge → Bool
  | _, [] => true
  | ovs, e :: rest =>
    if decide (phi u ≤ e.fl) then true
    else
      match ovs with
      | [] => false
      | (j', em', tag, payload) :: ovRest =>
        decide (e.em < 4) &&
        (j' == e.j) && (em' == e.em) &&
        !(seen.testBit (e.j * 4 + e.em)) &&
        checkTransition V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
          u e.j e.em e.we tag payload &&
        checkStateAlignedAux V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
          u (seen ||| (1 <<< (e.j * 4 + e.em))) ovRest rest

def checkStateAligned
    (V : Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (ruleGet : Nat → Option RuleSpec)
    (u : Nat) (ovs : List (Nat × Nat × Nat × Nat)) (es : List BaseEdge) : Bool :=
  checkStateAlignedAux V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet u 0 ovs es

private lemma findOverride_append_of_seen
    {j em seen : Nat} {pref ovs : List (Nat × Nat × Nat × Nat)}
    (hseen : ∀ x ∈ pref, seen.testBit (x.1 * 4 + x.2.1) = true)
    (hnot : seen.testBit (j * 4 + em) = false) :
    findOverride j em (pref ++ ovs) = findOverride j em ovs := by
  induction pref with
  | nil => rfl
  | cons x tl ih =>
    rcases x with ⟨xj, xem, xtag, xpay⟩
    simp only [List.cons_append, findOverride]
    have hne : (xj == j && xem == em) = false := by
      cases h : (xj == j && xem == em) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have ht := hseen (xj, xem, xtag, xpay) (List.mem_cons_self ..)
        dsimp only at ht
        rw [h.1, h.2, hnot] at ht
        exact absurd ht (by decide)
    rw [hne]
    exact ih (fun y hy => hseen y (List.mem_cons_of_mem _ hy))

private lemma checkStateSorted_of_alignedAux
    {V : Nat} {rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat}
    {W_node phi : Nat → Int} {ruleGet : Nat → Option RuleSpec}
    {u : Nat} :
    ∀ (es : List BaseEdge) (pref ovs : List (Nat × Nat × Nat × Nat)) (seen : Nat),
      (∀ x ∈ pref, seen.testBit (x.1 * 4 + x.2.1) = true) →
      checkStateAlignedAux V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
        u seen ovs es = true →
      checkStateSorted V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
        u (pref ++ ovs) es = true
  | [], _, _, _, _, _ => rfl
  | e :: rest, pref, ovs, seen, hseen, hchk => by
    unfold checkStateAlignedAux at hchk
    unfold checkStateSorted
    by_cases hle : phi u ≤ e.fl
    · simp [hle]
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      cases ovs with
      | nil => simp at hchk
      | cons hd ovRest =>
        rcases hd with ⟨j', em', tag, payload⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨⟨_hem4, hj_eq⟩, hem_eq⟩, hnot⟩, htr⟩, hrec⟩ := hchk
        have hfind : findOverride e.j e.em (pref ++ (j', em', tag, payload) :: ovRest) = some (tag, payload) := by
          rw [findOverride_append_of_seen hseen hnot]
          simp [findOverride, hj_eq, hem_eq]
        rw [hfind]
        simp only [Bool.and_eq_true]
        refine ⟨htr, ?_⟩
        have happ : pref ++ (j', em', tag, payload) :: ovRest = (pref ++ [(j', em', tag, payload)]) ++ ovRest := by
          simp [List.append_assoc]
        rw [happ]
        apply checkStateSorted_of_alignedAux rest (pref ++ [(j', em', tag, payload)]) ovRest
          (seen ||| (1 <<< (e.j * 4 + e.em))) _ hrec
        intro x hx
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases List.mem_append.mp hx with hp | hlast
        · exact Or.inl (hseen x hp)
        · simp only [List.mem_singleton] at hlast
          subst hlast
          right
          dsimp only
          rw [hj_eq, hem_eq, Nat.testBit_shiftLeft]
          simp

theorem checkStateSorted_of_aligned
    {V : Nat} {rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat}
    {W_node phi : Nat → Int} {ruleGet : Nat → Option RuleSpec}
    {u : Nat} {ovs : List (Nat × Nat × Nat × Nat)} {es : List BaseEdge}
    (h : checkStateAligned V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet u ovs es = true) :
    checkStateSorted V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet u ovs es = true :=
  checkStateSorted_of_alignedAux es [] ovs 0 (fun _ hm => by cases hm) h

end Erdos1066.Lower19_72.CertData
