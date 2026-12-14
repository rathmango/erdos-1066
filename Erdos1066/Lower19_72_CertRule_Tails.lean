module

public import Erdos1066.Lower19_72_CertRule_Tails_Clean0
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1
public import Erdos1066.Lower19_72_CertRule_Tails_EndA
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B
public import Erdos1066.Lower19_72_CertRule_Tails_CornerL
public import Erdos1066.Lower19_72_CertRule_Tails_M5i
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti

@[expose] public section

/-!
# Umbrella Module for All Single-Interval Tail Certificates (`SingleIntervalRefuted`)

Re-exports all 8 pure-kernel single-interval tail certificate modules (`Clean0`, `Clean1`,
`EndA`, `Ch2A`, `Ch2B`, `CornerL`, `M5i`, `Mnti`) together with transitivity lemmas for
composing `cornerL_open6` with `m5iR_open6Of` and `mntiR_open6Of`.
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck
open Erdos1066.Lower19_72.DPEval

theorem assocDP_leBool_trans {K : Type} [DecidableEq K] {a b c : List (K × Int)}
    (hab : AssocDP.leBool a b = true) (hbc : AssocDP.leBool b c = true) :
    AssocDP.leBool a c = true := by
  unfold AssocDP.leBool at hab hbc ⊢
  rw [List.all_eq_true] at hab hbc ⊢
  intro p hp
  have h1 := hab p hp
  rw [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
  rcases h1 with hleN | hany1
  · exact Or.inl hleN
  · obtain ⟨q, hq_mem, hq_cond⟩ := List.any_eq_true.mp hany1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq_cond
    have h2 := hbc q hq_mem
    rw [Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with hqN | hany2
    · exact Or.inl (le_trans hq_cond.2 hqN)
    · right
      obtain ⟨r, hr_mem, hr_cond⟩ := List.any_eq_true.mp hany2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hr_cond
      rw [List.any_eq_true]
      exact ⟨r, hr_mem, by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨hr_cond.1.trans hq_cond.1, le_trans hq_cond.2 hr_cond.2⟩⟩

theorem poolLeBool_trans {α : Type} {leB : α → α → Bool}
    (htrans : ∀ a b c, leB a b = true → leB b c = true → leB a c = true)
    {P₁ P₂ P₃ : List α}
    (h12 : poolLeBool leB P₁ P₂ = true) (h23 : poolLeBool leB P₂ P₃ = true) :
    poolLeBool leB P₁ P₃ = true := by
  unfold poolLeBool at h12 h23 ⊢
  rw [List.all_eq_true] at h12 h23 ⊢
  intro c hc
  obtain ⟨b, hb_mem, hbc⟩ := List.any_eq_true.mp (h23 c hc)
  obtain ⟨a, ha_mem, hab⟩ := List.any_eq_true.mp (h12 b hb_mem)
  rw [List.any_eq_true]
  exact ⟨a, ha_mem, htrans a b c hab hbc⟩

theorem poolLeBool_dp6_trans {P₁ P₂ P₃ : List DP6}
    (h12 : poolLeBool DP6.leBool P₁ P₂ = true) (h23 : poolLeBool DP6.leBool P₂ P₃ = true) :
    poolLeBool DP6.leBool P₁ P₃ = true :=
  poolLeBool_trans (leB := DP6.leBool) (fun _ _ _ h1 h2 => assocDP_leBool_trans h1 h2) h12 h23

theorem poolLeBool_dp10_trans {P₁ P₂ P₃ : List DP10}
    (h12 : poolLeBool DP10.leBool P₁ P₂ = true) (h23 : poolLeBool DP10.leBool P₂ P₃ = true) :
    poolLeBool DP10.leBool P₁ P₃ = true :=
  poolLeBool_trans (leB := DP10.leBool) (fun _ _ _ h1 h2 => assocDP_leBool_trans h1 h2) h12 h23

theorem poolLeBool_dpMidNt_trans {P₁ P₂ P₃ : List DPMidNt}
    (h12 : poolLeBool DPMidNt.leBool P₁ P₂ = true) (h23 : poolLeBool DPMidNt.leBool P₂ P₃ = true) :
    poolLeBool DPMidNt.leBool P₁ P₃ = true :=
  poolLeBool_trans (leB := DPMidNt.leBool) (fun _ _ _ h1 h2 => assocDP_leBool_trans h1 h2) h12 h23

#print axioms poolLeBool_dp6_trans
#print axioms poolLeBool_dp10_trans
#print axioms poolLeBool_dpMidNt_trans

end Erdos1066.Lower19_72.CertRuleTails
