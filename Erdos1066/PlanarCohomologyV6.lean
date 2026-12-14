module

public import Erdos1066.CohomologyV6
public import Erdos1066.ShellBounds
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# End-to-End Theorem V6 (Cycle-Walk Decomposition + Planar Stokes Induction),
# `19/72` Bridge, Spin-Class Parameterization & Cycle 12 Lemmas (`C12-1`, `C12-2`)

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization closing the planar
cycle-basis / Stokes layer noted in Opus Gate 11A and adding the Cycle 12 algebraic/geometric
foundations:

1. **Closed-Walk to Simple-Cycle Decomposition (`walkSum_eq_zero_of_simple_cycles`):**
   On any simple graph `G` with an antisymmetric `ZMod 3` cochain `ψ`, zero circulation on every
   simple cycle (`length ≥ 3`, `support.tail.Nodup`) implies zero holonomy on ALL closed walks.
2. **List-Algebra Stokes Additivity (`cycleSum`, `area2`, `cycleSum_chainSplit`, `area2_chainSplit`):**
   Splitting any oriented closed vertex list `u :: mid1 ++ v :: mid2` along an internal simple
   chain `γ` into `L₁ = u :: mid1 ++ [v] ++ γ.reverse` and `L₂ = u :: γ ++ v :: mid2` satisfies
   exact additivity for BOTH `cycleSum ψ` (any antisymmetric `ZMod 3` cochain) and twice signed
   area `area2`.
3. **End-to-End Theorem V6 & V6b Bridges (`end_to_end_V6_three_colorable`,
   `end_to_end_V6_indepNum`, `nineteen_seventy_seconds_of_vd3_le_5_24`):**
   Combines `psiEdge_triangle_zero`, `psiEdge_rhombus_zero`, finite-set positive-area chain-split
   induction, `walkSum_eq_zero_of_simple_cycles`, and `coboundary_three_colorable` into an
   end-to-end 3-coloring and independence-number theorem for finite penny sets.
4. **Spin-Class Parameterization & Universal 1-or-2-Flip Lemma (`spinCochain`,
   `spin_two_class_zeroing` — Lemma `C12-2` Algebraic Core).**
5. **No Parallel Edges on Chord-Free Strictly Convex Penny 5-Faces (`penny_five_cycle_no_antiparallel`
   & `penny_five_cycle_no_same_dir` — Lemma `C12-1`).**
-/

namespace Erdos1066.PlanarCohomologyV6

open SimpleGraph
open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: Closed-Walk to Simple-Cycle Decomposition -/

/-- Any non-simple walk `q : G.Walk a b` (`¬ q.support.Nodup`) splits into a prefix `q₁`,
a non-empty closed subwalk `c`, and a suffix `q₂` with exact additive `walkSum` and length. -/
lemma walk_split_at_dup {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (ψ : V → V → ZMod 3) {a b : V} (q : G.Walk a b) (hnd : ¬ q.support.Nodup) :
    ∃ (x : V) (q₁ : G.Walk a x) (c : G.Walk x x) (q₂ : G.Walk x b),
      1 ≤ c.length ∧
      q₁.length + c.length + q₂.length = q.length ∧
      walkSum ψ q = walkSum ψ q₁ + walkSum ψ c + walkSum ψ q₂ := by
  induction q with
  | nil =>
    exact False.elim (hnd (by simp))
  | @cons a v b h r ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases ha : a ∈ r.support
    · let c : G.Walk a a := SimpleGraph.Walk.cons h (r.takeUntil a ha)
      let q₂ : G.Walk a b := r.dropUntil a ha
      have hspec : (r.takeUntil a ha).append q₂ = r := SimpleGraph.Walk.take_spec r ha
      refine ⟨a, SimpleGraph.Walk.nil, c, q₂, by simp [c], ?_, ?_⟩
      · have hlen := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hlen
        simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons, c]
        omega
      · have hsum : walkSum ψ ((r.takeUntil a ha).append q₂) = walkSum ψ r :=
          congrArg (walkSum ψ) hspec
        rw [walkSum_append] at hsum
        simp only [walkSum, c, zero_add]
        rw [← hsum, add_assoc]
    · obtain ⟨x, r₁, c, r₂, hc_pos, hlen, hsum⟩ := ih (hnd ha)
      refine ⟨x, SimpleGraph.Walk.cons h r₁, c, r₂, hc_pos, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [walkSum, hsum, add_assoc]

/-- **Simple-Cycle Basis for Zero Holonomy:**
If `ψ` is antisymmetric on `G` and has zero `walkSum` on every simple cycle (`length ≥ 3` and
`support.tail.Nodup`), then `walkSum ψ p = 0` on EVERY closed walk `p : G.Walk u u`. -/
theorem walkSum_eq_zero_of_simple_cycles {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (ψ : V → V → ZMod 3)
    (hanti : ∀ u v, G.Adj u v → ψ v u = -ψ u v)
    (hsimple : ∀ u (p : G.Walk u u), 3 ≤ p.length → p.support.tail.Nodup → walkSum ψ p = 0) :
    ∀ u (p : G.Walk u u), walkSum ψ p = 0 := by
  intro u p
  suffices h : ∀ n : ℕ, ∀ (v : V) (q : G.Walk v v), q.length = n → walkSum ψ q = 0 from
    h p.length u p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v q hlen
    cases q with
    | nil => simp [walkSum]
    | @cons _ w _ h1 r =>
      cases r with
      | nil =>
        exact False.elim (G.ne_of_adj h1 rfl)
      | @cons _ z _ h2 r' =>
        cases r' with
        | nil =>
          simp only [walkSum, add_zero, hanti v w h1, add_neg_cancel]
        | @cons _ t _ h3 r'' =>
          let qfull : G.Walk v v := .cons h1 (.cons h2 (.cons h3 r''))
          have hqlen : 3 ≤ qfull.length := by simp [qfull]
          by_cases hnd : qfull.support.tail.Nodup
          · exact hsimple v qfull hqlen hnd
          · let rsub : G.Walk w v := .cons h2 (.cons h3 r'')
            have hrnd : ¬ rsub.support.Nodup := by
              simpa [qfull, rsub] using hnd
            obtain ⟨x, q₁, c, q₂, hc_pos, hsub_len, hsub_sum⟩ := walk_split_at_dup ψ rsub hrnd
            have hqfull_len : qfull.length = n := hlen
            have hrsub_len : rsub.length + 1 = n := by
              simpa [qfull, rsub] using hqfull_len
            have hc_lt : c.length < n := by omega
            let qshort : G.Walk v v := (SimpleGraph.Walk.cons h1 q₁).append q₂
            have hshort_lt : qshort.length < n := by
              simp only [qshort, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
              omega
            have hc0 : walkSum ψ c = 0 := ih c.length hc_lt x c rfl
            have hs0 : walkSum ψ qshort = 0 := ih qshort.length hshort_lt v qshort rfl
            have hshort_eq : walkSum ψ qshort = ψ v w + walkSum ψ q₁ + walkSum ψ q₂ := by
              simp only [qshort, walkSum_append, walkSum, add_assoc]
            change ψ v w + walkSum ψ rsub = 0
            rw [hsub_sum, hc0, add_zero]
            simpa [add_assoc] using (hshort_eq.symm.trans hs0)

/-! ## Section 2: List-Algebra `cycleSum` & `area2` Chain-Split Additivity -/

/-- Sum of `ψ` along an open list chain `[a₀, a₁, ..., a_r]`. -/
def chainSum (ψ : Plane → Plane → ZMod 3) : List Plane → ZMod 3
  | a :: b :: rest => ψ a b + chainSum ψ (b :: rest)
  | _ => 0

/-- Closed cycle sum of `ψ` around a vertex list `l` (including closing edge `getLast → head`). -/
def cycleSum (ψ : Plane → Plane → ZMod 3) : List Plane → ZMod 3
  | [] => 0
  | a :: rest => chainSum ψ (a :: rest) + ψ ((a :: rest).getLast (List.cons_ne_nil a rest)) a

lemma chainSum_append (ψ : Plane → Plane → ZMod 3) (l₁ : List Plane) (a : Plane) (l₂ : List Plane) :
    chainSum ψ (l₁ ++ a :: l₂) = chainSum ψ (l₁ ++ [a]) + chainSum ψ (a :: l₂) := by
  induction l₁ with
  | nil => simp [chainSum]
  | cons hd tl ih =>
    cases tl with
    | nil => simp [chainSum]
    | cons b tl' =>
      simp only [List.cons_append, chainSum] at ih ⊢
      rw [ih, add_assoc]

lemma chainSum_reverse (ψ : Plane → Plane → ZMod 3)
    (hanti : ∀ x y, x ≠ y → ψ y x = -ψ x y)
    (l : List Plane) (hnd : l.Nodup) :
    chainSum ψ l.reverse = -chainSum ψ l := by
  induction l with
  | nil => simp [chainSum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainSum]
    | cons b tl =>
      have hnd_r : (b :: tl).Nodup := (List.nodup_cons.mp hnd).2
      have hab : a ≠ b := by
        have hna := (List.nodup_cons.mp hnd).1
        exact fun h => hna (h ▸ List.mem_cons_self)
      have h1 : (a :: b :: tl).reverse = (b :: tl).reverse ++ [a] := by simp
      have h2 : (b :: tl).reverse = tl.reverse ++ [b] := by simp
      rw [h1, h2, List.append_assoc, List.singleton_append, chainSum_append, ← h2, ih hnd_r]
      simp only [chainSum, add_zero, hanti a b hab]
      ring

/-- Reversal negates `cycleSum` on any `Nodup` list of length `≥ 2`. -/
lemma cycleSum_reverse (ψ : Plane → Plane → ZMod 3)
    (hanti : ∀ x y, x ≠ y → ψ y x = -ψ x y)
    (l : List Plane) (hlen : 2 ≤ l.length) (hnd : l.Nodup) :
    cycleSum ψ l.reverse = -cycleSum ψ l := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b tl =>
      have hne : a :: b :: tl ≠ [] := by simp
      have hrev_ne : (a :: b :: tl).reverse ≠ [] := by simp
      cases hr : (a :: b :: tl).reverse with
      | nil => exact False.elim (hrev_ne hr)
      | cons hd tail =>
        have hhd : hd = (a :: b :: tl).getLast hne := by
          have := List.getLast_eq_head_reverse hne
          simp only [hr, List.head_cons] at this
          exact this.symm
        have htl : (hd :: tail).getLast (by simp) = a := by
          have := List.getLast_reverse (l := a :: b :: tl) (h := hrev_ne)
          simp only [hr] at this
          exact this
        have ha_ne_last : a ≠ (a :: b :: tl).getLast hne := by
          have hmem : (b :: tl).getLast (by simp) ∈ b :: tl := List.getLast_mem (by simp)
          have hlast_eq : (a :: b :: tl).getLast hne = (b :: tl).getLast (by simp) :=
            List.getLast_cons (by simp)
          have hna := (List.nodup_cons.mp hnd).1
          intro heq
          exact hna (heq ▸ hlast_eq ▸ hmem)
        have hsum_rev := chainSum_reverse ψ hanti (a :: b :: tl) hnd
        rw [hr] at hsum_rev
        simp only [cycleSum]
        rw [hsum_rev, htl, hhd, hanti a ((a :: b :: tl).getLast hne) ha_ne_last]
        ring

/-- Exact `ZMod 3` Stokes/chain-split additivity for ANY antisymmetric cochain `ψ` and ANY
internal simple chain `γ` between `u` and `v`. -/
theorem cycleSum_chainSplit (ψ : Plane → Plane → ZMod 3)
    (hanti : ∀ x y, x ≠ y → ψ y x = -ψ x y)
    (u v : Plane) (mid₁ mid₂ γ : List Plane)
    (hγ_nd : (u :: γ ++ [v]).Nodup) :
    cycleSum ψ (u :: (mid₁ ++ v :: mid₂)) =
      cycleSum ψ (u :: (mid₁ ++ [v] ++ γ.reverse)) +
      cycleSum ψ (u :: (γ ++ v :: mid₂)) := by
  have hlast_P : (u :: (mid₁ ++ v :: mid₂)).getLast (by simp) =
      (u :: (γ ++ v :: mid₂)).getLast (by simp) := by
    have hne : v :: mid₂ ≠ [] := by simp
    calc (u :: (mid₁ ++ v :: mid₂)).getLast (by simp)
        = ((u :: mid₁) ++ (v :: mid₂)).getLast (by simp) := rfl
      _ = (v :: mid₂).getLast hne := List.getLast_append_of_ne_nil _ hne
      _ = ((u :: γ) ++ (v :: mid₂)).getLast (by simp) := (List.getLast_append_of_ne_nil _ hne).symm
      _ = (u :: (γ ++ v :: mid₂)).getLast (by simp) := rfl
  have hrev_eq : (u :: (γ ++ [v])).reverse = v :: γ.reverse ++ [u] := by simp
  have hchain_rev : chainSum ψ (v :: γ.reverse ++ [u]) = -chainSum ψ (u :: (γ ++ [v])) := by
    rw [← hrev_eq]
    exact chainSum_reverse ψ hanti (u :: (γ ++ [v])) (by simpa [List.cons_append] using hγ_nd)
  simp only [cycleSum, hlast_P]
  have hP : chainSum ψ (u :: (mid₁ ++ v :: mid₂)) =
      chainSum ψ (u :: (mid₁ ++ [v])) + chainSum ψ (v :: mid₂) := by
    simpa [List.cons_append] using chainSum_append ψ (u :: mid₁) v mid₂
  have hL2 : chainSum ψ (u :: (γ ++ v :: mid₂)) =
      chainSum ψ (u :: (γ ++ [v])) + chainSum ψ (v :: mid₂) := by
    simpa [List.cons_append] using chainSum_append ψ (u :: γ) v mid₂
  have hL1_append : chainSum ψ (u :: (mid₁ ++ [v] ++ γ.reverse)) =
      chainSum ψ (u :: (mid₁ ++ [v])) + chainSum ψ (v :: γ.reverse) := by
    have heq : u :: (mid₁ ++ [v] ++ γ.reverse) = (u :: mid₁) ++ v :: γ.reverse := by simp
    rw [heq]
    exact chainSum_append ψ (u :: mid₁) v γ.reverse
  have hL1_last : (u :: (mid₁ ++ [v] ++ γ.reverse)).getLast (by simp) =
      (v :: γ.reverse).getLast (by simp) := by
    have heq : u :: (mid₁ ++ [v] ++ γ.reverse) = (u :: mid₁) ++ (v :: γ.reverse) := by simp
    exact (List.getLast_congr (by simp) (by simp) heq).trans (List.getLast_append_of_ne_nil (by simp) (by simp))
  have hL1_close : chainSum ψ (v :: γ.reverse) + ψ ((v :: γ.reverse).getLast (by simp)) u =
      chainSum ψ (v :: γ.reverse ++ [u]) := by
    cases hgr : γ.reverse with
    | nil => simp [chainSum]
    | cons g rest =>
      have hne : g :: rest ≠ [] := by simp
      have hsplit : v :: (g :: rest) ++ [u] =
          (v :: (g :: rest).dropLast) ++ (g :: rest).getLast hne :: [u] := by
        have := List.dropLast_append_getLast hne
        have : (v :: (g :: rest)) ++ [u] = v :: ((g :: rest).dropLast ++ [(g :: rest).getLast hne]) ++ [u] := by
          rw [this]
        simpa [List.append_assoc] using this
      have hsplit2 : v :: (g :: rest) = (v :: (g :: rest).dropLast) ++ [(g :: rest).getLast hne] := by
        have := List.dropLast_append_getLast hne
        calc v :: (g :: rest) = v :: ((g :: rest).dropLast ++ [(g :: rest).getLast hne]) := by rw [this]
          _ = (v :: (g :: rest).dropLast) ++ [(g :: rest).getLast hne] := by simp
      rw [hsplit, chainSum_append, ← hsplit2]
      simp [chainSum]
  rw [hP, hL2, hL1_append, hL1_last]
  have hc1 : chainSum ψ (u :: (mid₁ ++ [v])) + chainSum ψ (v :: γ.reverse) +
      ψ ((v :: γ.reverse).getLast (by simp)) u =
      chainSum ψ (u :: (mid₁ ++ [v])) + chainSum ψ (v :: γ.reverse ++ [u]) := by
    rw [add_assoc, hL1_close]
  rw [hc1, hchain_rev]
  ring

/-- Twice signed area along an open polygonal chain `[a₀, a₁, ..., a_r]`. -/
noncomputable def chainArea2 : List Plane → ℝ
  | a :: b :: rest => cross2 a b + chainArea2 (b :: rest)
  | _ => 0

/-- Twice signed area of a closed polygon vertex list `l`. -/
noncomputable def area2 : List Plane → ℝ
  | [] => 0
  | a :: rest => chainArea2 (a :: rest) + cross2 ((a :: rest).getLast (List.cons_ne_nil a rest)) a

lemma chainArea2_append (l₁ : List Plane) (a : Plane) (l₂ : List Plane) :
    chainArea2 (l₁ ++ a :: l₂) = chainArea2 (l₁ ++ [a]) + chainArea2 (a :: l₂) := by
  induction l₁ with
  | nil => simp [chainArea2]
  | cons hd tl ih =>
    cases tl with
    | nil => simp [chainArea2]
    | cons b tl' =>
      simp only [List.cons_append, chainArea2] at ih ⊢
      rw [ih, add_assoc]

lemma chainArea2_reverse (l : List Plane) :
    chainArea2 l.reverse = -chainArea2 l := by
  induction l with
  | nil => simp [chainArea2]
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainArea2]
    | cons b tl =>
      have h1 : (a :: b :: tl).reverse = (b :: tl).reverse ++ [a] := by simp
      have h2 : (b :: tl).reverse = tl.reverse ++ [b] := by simp
      rw [h1, h2, List.append_assoc, List.singleton_append, chainArea2_append, ← h2, ih]
      simp only [chainArea2, add_zero, cross2_anticomm b a]
      ring

/-- Exact additivity of twice signed area under ANY chain split! -/
theorem area2_chainSplit (u v : Plane) (mid₁ mid₂ γ : List Plane) :
    area2 (u :: (mid₁ ++ v :: mid₂)) =
      area2 (u :: (mid₁ ++ [v] ++ γ.reverse)) + area2 (u :: (γ ++ v :: mid₂)) := by
  have hlast_P : (u :: (mid₁ ++ v :: mid₂)).getLast (by simp) =
      (u :: (γ ++ v :: mid₂)).getLast (by simp) := by
    have hne : v :: mid₂ ≠ [] := by simp
    calc (u :: (mid₁ ++ v :: mid₂)).getLast (by simp)
        = ((u :: mid₁) ++ (v :: mid₂)).getLast (by simp) := rfl
      _ = (v :: mid₂).getLast hne := List.getLast_append_of_ne_nil _ hne
      _ = ((u :: γ) ++ (v :: mid₂)).getLast (by simp) := (List.getLast_append_of_ne_nil _ hne).symm
      _ = (u :: (γ ++ v :: mid₂)).getLast (by simp) := rfl
  have hrev_eq : (u :: (γ ++ [v])).reverse = v :: γ.reverse ++ [u] := by simp
  have hchain_rev : chainArea2 (v :: γ.reverse ++ [u]) = -chainArea2 (u :: (γ ++ [v])) := by
    rw [← hrev_eq]
    exact chainArea2_reverse (u :: (γ ++ [v]))
  simp only [area2, hlast_P]
  have hP : chainArea2 (u :: (mid₁ ++ v :: mid₂)) =
      chainArea2 (u :: (mid₁ ++ [v])) + chainArea2 (v :: mid₂) := by
    simpa [List.cons_append] using chainArea2_append (u :: mid₁) v mid₂
  have hL2 : chainArea2 (u :: (γ ++ v :: mid₂)) =
      chainArea2 (u :: (γ ++ [v])) + chainArea2 (v :: mid₂) := by
    simpa [List.cons_append] using chainArea2_append (u :: γ) v mid₂
  have hL1_append : chainArea2 (u :: (mid₁ ++ [v] ++ γ.reverse)) =
      chainArea2 (u :: (mid₁ ++ [v])) + chainArea2 (v :: γ.reverse) := by
    have heq : u :: (mid₁ ++ [v] ++ γ.reverse) = (u :: mid₁) ++ v :: γ.reverse := by simp
    rw [heq]
    exact chainArea2_append (u :: mid₁) v γ.reverse
  have hL1_last : (u :: (mid₁ ++ [v] ++ γ.reverse)).getLast (by simp) =
      (v :: γ.reverse).getLast (by simp) := by
    have heq : u :: (mid₁ ++ [v] ++ γ.reverse) = (u :: mid₁) ++ (v :: γ.reverse) := by simp
    exact (List.getLast_congr (by simp) (by simp) heq).trans (List.getLast_append_of_ne_nil (by simp) (by simp))
  have hL1_close : chainArea2 (v :: γ.reverse) + cross2 ((v :: γ.reverse).getLast (by simp)) u =
      chainArea2 (v :: γ.reverse ++ [u]) := by
    cases hgr : γ.reverse with
    | nil => simp [chainArea2]
    | cons g rest =>
      have hne : g :: rest ≠ [] := by simp
      have hsplit : v :: (g :: rest) ++ [u] =
          (v :: (g :: rest).dropLast) ++ (g :: rest).getLast hne :: [u] := by
        have := List.dropLast_append_getLast hne
        have : (v :: (g :: rest)) ++ [u] = v :: ((g :: rest).dropLast ++ [(g :: rest).getLast hne]) ++ [u] := by
          rw [this]
        simpa [List.append_assoc] using this
      have hsplit2 : v :: (g :: rest) = (v :: (g :: rest).dropLast) ++ [(g :: rest).getLast hne] := by
        have := List.dropLast_append_getLast hne
        calc v :: (g :: rest) = v :: ((g :: rest).dropLast ++ [(g :: rest).getLast hne]) := by rw [this]
          _ = (v :: (g :: rest).dropLast) ++ [(g :: rest).getLast hne] := by simp
      rw [hsplit, chainArea2_append, ← hsplit2]
      simp [chainArea2]
  rw [hP, hL2, hL1_append, hL1_last]
  have hc1 : chainArea2 (u :: (mid₁ ++ [v])) + chainArea2 (v :: γ.reverse) +
      cross2 ((v :: γ.reverse).getLast (by simp)) u =
      chainArea2 (u :: (mid₁ ++ [v])) + chainArea2 (v :: γ.reverse ++ [u]) := by
    rw [add_assoc, hL1_close]
  rw [hc1, hchain_rev]
  ring

/-- Reversal negates `area2`. -/
lemma area2_reverse (l : List Plane) : area2 l.reverse = -area2 l := by
  cases l with
  | nil => simp [area2]
  | cons a rest =>
    cases rest with
    | nil => simp [area2, chainArea2, cross2_self]
    | cons b tl =>
      have hne : a :: b :: tl ≠ [] := by simp
      have hrev_ne : (a :: b :: tl).reverse ≠ [] := by simp
      cases hr : (a :: b :: tl).reverse with
      | nil => exact False.elim (hrev_ne hr)
      | cons hd tail =>
        have hhd : hd = (a :: b :: tl).getLast hne := by
          have := List.getLast_eq_head_reverse hne
          simp only [hr, List.head_cons] at this
          exact this.symm
        have htl : (hd :: tail).getLast (by simp) = a := by
          have := List.getLast_reverse (l := a :: b :: tl) (h := hrev_ne)
          simp only [hr] at this
          exact this
        have hsum_rev := chainArea2_reverse (a :: b :: tl)
        rw [hr] at hsum_rev
        simp only [area2]
        rw [hsum_rev, htl, hhd, cross2_anticomm a ((a :: b :: tl).getLast hne)]
        ring

/-! ## Section 3: Walk-to-List Bridge & End-to-End Theorem V6 -/

/-- Consecutive pairs in an open list all have Euclidean distance `1`. -/
def IsUnitChain : List Plane → Prop
  | a :: b :: rest => dist a b = 1 ∧ IsUnitChain (b :: rest)
  | _ => True

/-- Every consecutive pair in `l` (including closing edge `getLast → head`) has distance `1`. -/
def IsUnitCycle : List Plane → Prop
  | [] => True
  | a :: rest => IsUnitChain (a :: rest) ∧ dist ((a :: rest).getLast (List.cons_ne_nil a rest)) a = 1

lemma isUnitChain_append {l₁ l₂ : List Plane} {a : Plane}
    (h1 : IsUnitChain (l₁ ++ [a])) (h2 : IsUnitChain (a :: l₂)) :
    IsUnitChain (l₁ ++ a :: l₂) := by
  induction l₁ with
  | nil => simpa using h2
  | cons hd tl ih =>
    cases tl with
    | nil => exact ⟨h1.1, h2⟩
    | cons b tl' => exact ⟨h1.1, ih h1.2⟩

lemma isUnitChain_reverse {l : List Plane} (h : IsUnitChain l) : IsUnitChain l.reverse := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      have h1 : (a :: b :: tl).reverse = (b :: tl).reverse ++ [a] := by simp
      have h2 : (b :: tl).reverse = tl.reverse ++ [b] := by simp
      rw [h1, h2, List.append_assoc, List.singleton_append]
      apply isUnitChain_append
      · rw [← h2]; exact ih h.2
      · exact ⟨by rw [dist_comm]; exact h.1, trivial⟩

lemma isUnitCycle_reverse {l : List Plane} (h : IsUnitCycle l) : IsUnitCycle l.reverse := by
  cases l with
  | nil => trivial
  | cons a rest =>
    cases rest with
    | nil => simp [IsUnitCycle, IsUnitChain] at h ⊢
    | cons b tl =>
      have hne : a :: b :: tl ≠ [] := by simp
      have hrev_ne : (a :: b :: tl).reverse ≠ [] := by simp
      cases hr : (a :: b :: tl).reverse with
      | nil => exact False.elim (hrev_ne hr)
      | cons hd tail =>
        have hhd : hd = (a :: b :: tl).getLast hne := by
          have := List.getLast_eq_head_reverse hne
          simp only [hr, List.head_cons] at this
          exact this.symm
        have htl : (hd :: tail).getLast (by simp) = a := by
          have := List.getLast_reverse (l := a :: b :: tl) (h := hrev_ne)
          simp only [hr] at this
          exact this
        refine ⟨?_, ?_⟩
        · rw [← hr]; exact isUnitChain_reverse h.1
        · rw [htl, hhd, dist_comm]; exact h.2

/-- A simple unit cycle in a finite point set `X`. -/
def IsSimpleUnitCycle (X : Finset Plane) (l : List Plane) : Prop :=
  3 ≤ l.length ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ X) ∧ IsUnitCycle l

lemma isSimpleUnitCycle_reverse {X : Finset Plane} {l : List Plane}
    (h : IsSimpleUnitCycle X l) : IsSimpleUnitCycle X l.reverse :=
  ⟨by rw [List.length_reverse]; exact h.1,
   List.nodup_reverse.mpr h.2.1,
   fun x hx => h.2.2.1 x (List.mem_reverse.mp hx),
   isUnitCycle_reverse h.2.2.2⟩

/-- Connecting `walkSum` of a `UnitDistancePlaneGraph` walk to `chainSum` of its mapped support. -/
lemma walkSum_eq_chainSum_support {S : Set Plane} (ψ : Plane → Plane → ZMod 3)
    {u v : {x : Plane // x ∈ S}} (p : (UnitDistancePlaneGraph S).Walk u v) :
    walkSum (fun a b => ψ a.1 b.1) p = chainSum ψ (p.support.map Subtype.val) := by
  induction p with
  | nil => simp [walkSum, chainSum]
  | @cons a b c h r ih =>
    cases r with
    | nil => simp [walkSum, chainSum]
    | cons h2 r' =>
      simp only [walkSum, SimpleGraph.Walk.support_cons, List.map_cons, chainSum] at ih ⊢
      rw [ih]

lemma walk_support_isUnitChain {S : Set Plane}
    {u v : {x : Plane // x ∈ S}} (p : (UnitDistancePlaneGraph S).Walk u v) :
    IsUnitChain (p.support.map Subtype.val) := by
  induction p with
  | nil => simp [IsUnitChain]
  | @cons a b c h r ih =>
    cases r with
    | nil => exact ⟨h, trivial⟩
    | cons h2 r' => exact ⟨h, ih⟩

/-- For any non-empty closed walk `p : G.Walk u u`, `walkSum` equals `cycleSum` of
`p.support.tail.map Subtype.val`, and that list satisfies `IsUnitCycle`. -/
lemma closed_walk_to_cycleSum {S : Set Plane} (ψ : Plane → Plane → ZMod 3)
    {u : {x : Plane // x ∈ S}} (p : (UnitDistancePlaneGraph S).Walk u u)
    (hlen : 1 ≤ p.length) :
    walkSum (fun a b => ψ a.1 b.1) p = cycleSum ψ (p.support.tail.map Subtype.val) ∧
    IsUnitCycle (p.support.tail.map Subtype.val) ∧
    (p.support.tail.map Subtype.val).length = p.length := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ h r =>
    have htail : (SimpleGraph.Walk.cons h r).support.tail = r.support := rfl
    rw [htail]
    have hne : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
    have hlast_r : r.support.getLast hne = u := SimpleGraph.Walk.getLast_support r
    have hhead_r : r.support.head hne = w := SimpleGraph.Walk.head_support r
    cases hr : r.support with
    | nil => exact False.elim (hne hr)
    | cons hd tl =>
      have hhd : hd = w := by simpa [hr] using hhead_r
      have hlst : (hd :: tl).getLast (by simp) = u := by simpa [hr] using hlast_r
      have hlast_map : (hd.1 :: tl.map Subtype.val).getLast (by simp) = u.1 := by
        calc (hd.1 :: tl.map Subtype.val).getLast (by simp)
            = ((hd :: tl).map Subtype.val).getLast (by simp) := rfl
          _ = ((hd :: tl).getLast (by simp)).1 := List.getLast_map (by simp)
          _ = u.1 := congrArg Subtype.val hlst
      refine ⟨?_, ?_, ?_⟩
      · simp only [walkSum, List.map_cons, cycleSum]
        rw [walkSum_eq_chainSum_support ψ r, hr, List.map_cons, hlast_map, hhd, add_comm]
      · simp only [List.map_cons, IsUnitCycle]
        refine ⟨?_, ?_⟩
        · have hu := walk_support_isUnitChain r
          rwa [hr, List.map_cons] at hu
        · rw [hlast_map, hhd]; exact h
      · rw [List.length_map, ← hr, SimpleGraph.Walk.length_support]
        simp

/-- Triangle base case (`|l| = 3`): `cycleSum (psiEdge θ₀) l = 0`. -/
lemma psiEdge_cycleSum_three (θ₀ : ℝ) {l : List Plane}
    (hlen : l.length = 3) (hunit : IsUnitCycle l) :
    cycleSum (psiEdge θ₀) l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hlen
  simp only [IsUnitCycle, IsUnitChain] at hunit
  simp only [cycleSum, chainSum, List.getLast_cons_cons, List.getLast_singleton, add_zero]
  simpa [add_assoc] using psiEdge_triangle_zero θ₀ hunit.1.1 hunit.1.2.1 hunit.2

/-- Rhombus base case (`|l| = 4`, `l.Nodup`): `cycleSum (psiEdge θ₀) l = 0`. -/
lemma psiEdge_cycleSum_four (θ₀ : ℝ) {l : List Plane}
    (hlen : l.length = 4) (hnd : l.Nodup) (hunit : IsUnitCycle l) :
    cycleSum (psiEdge θ₀) l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [IsUnitCycle, IsUnitChain] at hunit
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hac : a ≠ c := hnd.1.2.1
  have hbd : b ≠ d := hnd.2.1.2
  simp only [cycleSum, chainSum, List.getLast_cons_cons, List.getLast_singleton, add_zero]
  have h0 := psiEdge_rhombus_zero θ₀ hunit.1.1 hunit.1.2.1 hunit.1.2.2.1 hunit.2 hac hbd
  linear_combination h0

/-- Explicit finite set containing every `Nodup` list of elements from `X : Finset Plane`. -/
noncomputable def allListsIn (X : Finset Plane) : Finset (List Plane) :=
  (Finset.range (X.card + 1)).biUnion fun k =>
    (Fintype.piFinset (fun _ : Fin k => X)).image List.ofFn

lemma mem_allListsIn {X : Finset Plane} {l : List Plane}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ X) : l ∈ allListsIn X := by
  classical
  have hlen : l.length ≤ X.card := by
    have h1 : l.toFinset.card ≤ X.card :=
      Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))
    rwa [List.toFinset_card_of_nodup hnd] at h1
  unfold allListsIn
  rw [Finset.mem_biUnion]
  refine ⟨l.length, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_image]
  refine ⟨fun i : Fin l.length => l.get i, ?_, List.ofFn_get l⟩
  rw [Fintype.mem_piFinset]
  intro i
  exact hsub _ (List.get_mem l i)

/-- **Planar Tri-Rhombus Positive-Area Decomposition Property (`IsTriRhombusDecomposable X`):**
Every simple unit cycle `l` in `X` has nonzero signed area (`area2 l ≠ 0` — always true for simple
polygons in `ℝ²`), and every positively oriented simple unit cycle `l` of length `≥ 5` admits an
interior simple unit-edge chain split (`u :: mid₁ ++ v :: mid₂` split along `γ`) into two
positively oriented simple unit cycles `L₁, L₂` in `X`. -/
def IsTriRhombusDecomposable (X : Finset Plane) : Prop :=
  (∀ l, IsSimpleUnitCycle X l → area2 l ≠ 0) ∧
  (∀ l, IsSimpleUnitCycle X l → 0 < area2 l → 5 ≤ l.length →
    ∃ (u v : Plane) (mid₁ mid₂ γ : List Plane),
      l = u :: (mid₁ ++ v :: mid₂) ∧
      (u :: γ ++ [v]).Nodup ∧
      IsSimpleUnitCycle X (u :: (mid₁ ++ [v] ++ γ.reverse)) ∧
      IsSimpleUnitCycle X (u :: (γ ++ v :: mid₂)) ∧
      0 < area2 (u :: (mid₁ ++ [v] ++ γ.reverse)) ∧
      0 < area2 (u :: (γ ++ v :: mid₂)))

/-- **Generalized Stokes Zero-Circulation on ALL Simple Unit Cycles (Localized to `X`):**
For ANY cochain `ψ` that is antisymmetric on `X` and vanishes on unit triangles and
non-degenerate unit 4-cycles with vertices in `X` (e.g., `psiEdge θ₀` OR ANY spin-class
cochain `spinCochain (psiEdge θ₀) cls σ`), if `X` is tri-rhombus-decomposable then
`cycleSum ψ l = 0` for EVERY simple unit cycle `l` in `X`. -/
theorem cycleSum_zero_of_decomposable (ψ : Plane → Plane → ZMod 3)
    (X : Finset Plane)
    (hanti : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ψ y x = -ψ x y)
    (htri : ∀ {a b c : Plane}, a ∈ X → b ∈ X → c ∈ X →
      dist a b = 1 → dist b c = 1 → dist c a = 1 →
      ψ a b + ψ b c + ψ c a = 0)
    (hrhomb : ∀ {a b c d : Plane}, a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      dist a b = 1 → dist b c = 1 → dist c d = 1 → dist d a = 1 →
      a ≠ c → b ≠ d → ψ a b + ψ b c + ψ c d + ψ d a = 0)
    (hdec : IsTriRhombusDecomposable X) :
    ∀ l, IsSimpleUnitCycle X l → cycleSum ψ l = 0 := by
  classical
  -- Extend `ψ` outside `X` by `0` so global `hanti` applies to list-algebra helpers while agreeing on `X`
  let ψX : Plane → Plane → ZMod 3 := fun x y => if x ∈ X ∧ y ∈ X then ψ x y else 0
  have hantiX : ∀ x y, x ≠ y → ψX y x = -ψX x y := by
    intro x y hxy
    dsimp only [ψX]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [hx, hy]
    exact hanti x hx y hy hxy
  have hchain_eq : ∀ l : List Plane, (∀ x ∈ l, x ∈ X) → chainSum ψX l = chainSum ψ l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl =>
        have ha : a ∈ X := hl a List.mem_cons_self
        have hb : b ∈ X := hl b (List.mem_cons_of_mem a List.mem_cons_self)
        have hrest : ∀ x ∈ b :: tl, x ∈ X := fun x hx => hl x (List.mem_cons_of_mem a hx)
        simp only [chainSum, ψX, ha, hb, and_self, ite_true, ih hrest]
  have hcycle_eq : ∀ l : List Plane, (∀ x ∈ l, x ∈ X) → cycleSum ψX l = cycleSum ψ l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons a rest =>
      have ha : a ∈ X := hl a List.mem_cons_self
      have hlst : (a :: rest).getLast (by simp) ∈ X := hl _ (List.getLast_mem (by simp))
      simp only [cycleSum, hchain_eq (a :: rest) hl, ψX, ha, hlst, and_self, ite_true]
  have h3_zero : ∀ {l : List Plane}, l.length = 3 → (∀ x ∈ l, x ∈ X) → IsUnitCycle l → cycleSum ψX l = 0 := by
    intro l hlen hsub hunit
    rw [hcycle_eq l hsub]
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hlen
    have ha : a ∈ X := hsub a (by simp)
    have hb : b ∈ X := hsub b (by simp)
    have hc : c ∈ X := hsub c (by simp)
    simp only [IsUnitCycle, IsUnitChain] at hunit
    simp only [cycleSum, chainSum, List.getLast_cons_cons, List.getLast_singleton, add_zero]
    simpa [add_assoc] using htri ha hb hc hunit.1.1 hunit.1.2.1 hunit.2
  have h4_zero : ∀ {l : List Plane}, l.length = 4 → l.Nodup → (∀ x ∈ l, x ∈ X) → IsUnitCycle l → cycleSum ψX l = 0 := by
    intro l hlen hnd hsub hunit
    rw [hcycle_eq l hsub]
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp at hlen
    have ha : a ∈ X := hsub a (by simp)
    have hb : b ∈ X := hsub b (by simp)
    have hc : c ∈ X := hsub c (by simp)
    have hd : d ∈ X := hsub d (by simp)
    simp only [IsUnitCycle, IsUnitChain] at hunit
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    simp only [cycleSum, chainSum, List.getLast_cons_cons, List.getLast_singleton, add_zero]
    have h0 := hrhomb ha hb hc hd hunit.1.1 hunit.1.2.1 hunit.1.2.2.1 hunit.2 hnd.1.2.1 hnd.2.1.2
    linear_combination h0
  let areas : Finset ℝ := (allListsIn X).image area2
  have hpos : ∀ r : ℕ, ∀ l, IsSimpleUnitCycle X l → 0 < area2 l →
      (areas.filter (· < area2 l)).card = r → cycleSum ψX l = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro l hl harea hrank
      by_cases h5 : 5 ≤ l.length
      · obtain ⟨u, v, mid₁, mid₂, γ, hl_eq, hγ_nd, hL1, hL2, ha1, ha2⟩ := hdec.2 l hl harea h5
        set L₁ := u :: (mid₁ ++ [v] ++ γ.reverse)
        set L₂ := u :: (γ ++ v :: mid₂)
        have hadd : area2 l = area2 L₁ + area2 L₂ := by
          rw [hl_eq]; exact area2_chainSplit u v mid₁ mid₂ γ
        have ha1_lt : area2 L₁ < area2 l := by linarith
        have ha2_lt : area2 L₂ < area2 l := by linarith
        have hmem1 : area2 L₁ ∈ areas :=
          Finset.mem_image.mpr ⟨L₁, mem_allListsIn hL1.2.1 hL1.2.2.1, rfl⟩
        have hmem2 : area2 L₂ ∈ areas :=
          Finset.mem_image.mpr ⟨L₂, mem_allListsIn hL2.2.1 hL2.2.2.1, rfl⟩
        have hr1 : (areas.filter (· < area2 L₁)).card < r := by
          rw [← hrank]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨area2 L₁, Finset.mem_filter.mpr ⟨hmem1, ha1_lt⟩, by simp⟩
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 ha1_lt⟩
        have hr2 : (areas.filter (· < area2 L₂)).card < r := by
          rw [← hrank]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨area2 L₂, Finset.mem_filter.mpr ⟨hmem2, ha2_lt⟩, by simp⟩
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 ha2_lt⟩
        have hc1 : cycleSum ψX L₁ = 0 := ih _ hr1 L₁ hL1 ha1 rfl
        have hc2 : cycleSum ψX L₂ = 0 := ih _ hr2 L₂ hL2 ha2 rfl
        rw [hl_eq, cycleSum_chainSplit ψX hantiX u v mid₁ mid₂ γ hγ_nd, hc1, hc2, add_zero]
      · have h34 : l.length = 3 ∨ l.length = 4 := by have := hl.1; omega
        rcases h34 with h3 | h4
        · exact h3_zero h3 hl.2.2.1 hl.2.2.2
        · exact h4_zero h4 hl.2.1 hl.2.2.1 hl.2.2.2
  intro l hl
  rw [← hcycle_eq l hl.2.2.1]
  have hne : area2 l ≠ 0 := hdec.1 l hl
  rcases lt_or_gt_of_ne hne with hneg | hgt
  · have hlrev : IsSimpleUnitCycle X l.reverse := isSimpleUnitCycle_reverse hl
    have harev : 0 < area2 l.reverse := by rw [area2_reverse]; linarith
    have hc_rev : cycleSum ψX l.reverse = 0 := hpos _ l.reverse hlrev harev rfl
    rw [cycleSum_reverse ψX hantiX l (by have := hl.1; omega) hl.2.1] at hc_rev
    exact neg_eq_zero.mp hc_rev
  · exact hpos _ l hl hgt rfl

/-- **End-to-End Zero Circulation for `psiEdge θ₀` (`Theorem V6` Stokes Induction):** -/
theorem psiEdge_cycleSum_zero_of_decomposable (θ₀ : ℝ) (X : Finset Plane)
    (hdec : IsTriRhombusDecomposable X) :
    ∀ l, IsSimpleUnitCycle X l → cycleSum (psiEdge θ₀) l = 0 :=
  cycleSum_zero_of_decomposable (psiEdge θ₀) X
    (fun _ _ _ _ hxy => psiEdge_antisymm θ₀ hxy)
    (fun _ _ _ hab hbc hca => psiEdge_triangle_zero θ₀ hab hbc hca)
    (fun _ _ _ _ hab hbc hcd hda hac hbd => psiEdge_rhombus_zero θ₀ hab hbc hcd hda hac hbd)
    hdec

/-- **Generalized End-to-End Theorem V6 (Localized to `X`, Supporting Spin Cochains Directly!):**
Modulo `IsTriRhombusDecomposable X`, any cochain `ψ` that is antisymmetric and nonzero on unit
edges of `X` and vanishes on unit triangles and non-degenerate unit 4-cycles in `X` yields a
proper 3-coloring of `UnitDistancePlaneGraph X`. -/
theorem end_to_end_V6_of_cochain (ψ : Plane → Plane → ZMod 3)
    (X : Finset Plane)
    (hanti : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ψ y x = -ψ x y)
    (hnz : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → ψ x y ≠ 0)
    (htri : ∀ {a b c : Plane}, a ∈ X → b ∈ X → c ∈ X →
      dist a b = 1 → dist b c = 1 → dist c a = 1 →
      ψ a b + ψ b c + ψ c a = 0)
    (hrhomb : ∀ {a b c d : Plane}, a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      dist a b = 1 → dist b c = 1 → dist c d = 1 → dist d a = 1 →
      a ≠ c → b ≠ d → ψ a b + ψ b c + ψ c d + ψ d a = 0)
    (hdec : IsTriRhombusDecomposable X) :
    ∃ c : {x : Plane // x ∈ (X : Set Plane)} → ZMod 3,
      ∀ u v, dist u.1 v.1 = 1 → c u ≠ c v := by
  classical
  let G := UnitDistancePlaneGraph (X : Set Plane)
  let ψG : {x : Plane // x ∈ (X : Set Plane)} → {x : Plane // x ∈ (X : Set Plane)} → ZMod 3 :=
    fun u v => ψ u.1 v.1
  have hantiG : ∀ u v, G.Adj u v → ψG v u = -ψG u v := by
    intro u v huv
    have hne : u.1 ≠ v.1 := fun h => G.ne_of_adj huv (Subtype.ext h)
    exact hanti u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) hne
  have hnzG : ∀ u v, G.Adj u v → ψG u v ≠ 0 :=
    fun u v huv => hnz u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) huv
  have hsimple : ∀ u (p : G.Walk u u), 3 ≤ p.length → p.support.tail.Nodup → walkSum ψG p = 0 := by
    intro u p hlen hnd
    obtain ⟨hsum, hunit, hmlen⟩ := closed_walk_to_cycleSum ψ p (by omega)
    rw [hsum]
    apply cycleSum_zero_of_decomposable ψ X hanti htri hrhomb hdec
    refine ⟨by omega, ?_, ?_, hunit⟩
    · exact hnd.map (fun _ _ h => Subtype.ext h)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Finset.mem_coe.mp y.2
  exact coboundary_three_colorable G ψG hantiG hnzG
    (walkSum_eq_zero_of_simple_cycles G ψG hantiG hsimple)

/-- **END-TO-END THEOREM V6 (3-Colorability via `psiEdge 0`):**
Modulo `IsTriRhombusDecomposable X`, `UnitDistancePlaneGraph X` admits a proper 3-coloring. -/
theorem end_to_end_V6_three_colorable (X : Finset Plane)
    (hdec : IsTriRhombusDecomposable X) :
    ∃ c : {x : Plane // x ∈ (X : Set Plane)} → ZMod 3,
      ∀ u v, dist u.1 v.1 = 1 → c u ≠ c v :=
  end_to_end_V6_of_cochain (psiEdge 0) X
    (fun _ _ _ _ hxy => psiEdge_antisymm 0 hxy)
    (fun x _ y _ _ => psiEdge_ne_zero 0 x y)
    (fun _ _ _ hab hbc hca => psiEdge_triangle_zero 0 hab hbc hca)
    (fun _ _ _ _ hab hbc hcd hda hac hbd => psiEdge_rhombus_zero 0 hab hbc hcd hda hac hbd)
    hdec

/-- **END-TO-END THEOREM V6 (Independence Number Corollary `|X| ≤ 3 α(G)`):** -/
theorem end_to_end_V6_indepNum (X : Finset Plane)
    (hdec : IsTriRhombusDecomposable X) :
    X.card ≤ 3 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  obtain ⟨c, hc⟩ := end_to_end_V6_three_colorable X hdec
  have h := indepNum_ge_of_vd3 X ∅ (Finset.empty_subset X)
    (fun x => c ⟨x.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp x.2).1⟩)
    (fun u v huv => hc _ _ huv)
  simpa using h

/-- **END-TO-END THEOREM V6b (`X \ T` Tri-Rhombus-Decomposable → `|X| - |T| ≤ 3 α(X)`):** -/
theorem end_to_end_V6b_indepNum (X T : Finset Plane) (hTX : T ⊆ X)
    (hdec : IsTriRhombusDecomposable (X \ T)) :
    X.card - T.card ≤ 3 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  obtain ⟨c, hc⟩ := end_to_end_V6_three_colorable (X \ T) hdec
  exact indepNum_ge_of_vd3 X T hTX
    (fun x => c ⟨x.1, Finset.mem_coe.mpr x.2⟩)
    (fun u v huv => hc _ _ huv)

/-- **`19/72 > 5/19` Safety-Valve Corollary:** `24 * |T| ≤ 5 * |X|` with `X \ T` 3-colorable
implies `19 * |X| ≤ 72 * α(G)` (`19/72 = 0.26388... > 5/19 = 0.26315...`). -/
theorem nineteen_seventy_seconds_of_vd3_le_5_24 (X T : Finset Plane) (hTX : T ⊆ X)
    (hT : 24 * T.card ≤ 5 * X.card)
    (c : {x : Plane // x ∈ X \ T} → ZMod 3)
    (hc : ∀ u v : {x : Plane // x ∈ X \ T}, dist u.1 v.1 = 1 → c u ≠ c v) :
    19 * X.card ≤ 72 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  have h := indepNum_ge_of_vd3 X T hTX c hc
  have hTXc : T.card ≤ X.card := Finset.card_le_card hTX
  omega

/-! ## Section 4: Spin-Class Parameterization & Universal 1-or-2-Flip Lemma (`Lemma C12-2` Core) -/

/-- Spin-class cochain `ψ_σ(u → v) = σ(cls u v) * ψ₀(u → v)`. -/
def spinCochain {V R : Type*} (ψ₀ : V → V → ZMod 3) (cls : V → V → R)
    (σ : R → ZMod 3) (u v : V) : ZMod 3 :=
  σ (cls u v) * ψ₀ u v

lemma spinCochain_ne_zero {V R : Type*} {ψ₀ : V → V → ZMod 3} {cls : V → V → R}
    {σ : R → ZMod 3} {u v : V}
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1) (hψ : ψ₀ u v ≠ 0) :
    spinCochain ψ₀ cls σ u v ≠ 0 := by
  unfold spinCochain
  rcases hσ (cls u v) with h | h <;> rw [h]
  · simpa using hψ
  · simpa using hψ

lemma spinCochain_antisymm {V R : Type*} {ψ₀ : V → V → ZMod 3} {cls : V → V → R}
    {σ : R → ZMod 3} {u v : V}
    (hcls : cls v u = cls u v) (hanti : ψ₀ v u = -ψ₀ u v) :
    spinCochain ψ₀ cls σ v u = -spinCochain ψ₀ cls σ u v := by
  unfold spinCochain
  rw [hcls, hanti, mul_neg]

lemma spinCochain_triangle_zero {V R : Type*} {ψ₀ : V → V → ZMod 3} {cls : V → V → R}
    {σ : R → ZMod 3} {a b c : V}
    (h1 : cls b c = cls a b) (h2 : cls c a = cls a b)
    (htri : ψ₀ a b + ψ₀ b c + ψ₀ c a = 0) :
    spinCochain ψ₀ cls σ a b + spinCochain ψ₀ cls σ b c + spinCochain ψ₀ cls σ c a = 0 := by
  unfold spinCochain
  rw [h1, h2]
  calc σ (cls a b) * ψ₀ a b + σ (cls a b) * ψ₀ b c + σ (cls a b) * ψ₀ c a
      = σ (cls a b) * (ψ₀ a b + ψ₀ b c + ψ₀ c a) := by ring
    _ = 0 := by rw [htri, mul_zero]

lemma spinCochain_rhombus_zero {V R : Type*} {ψ₀ : V → V → ZMod 3} {cls : V → V → R}
    {σ : R → ZMod 3} {a b c d : V}
    (h13 : cls c d = cls a b) (h24 : cls d a = cls b c)
    (hp1 : ψ₀ a b + ψ₀ c d = 0) (hp2 : ψ₀ b c + ψ₀ d a = 0) :
    spinCochain ψ₀ cls σ a b + spinCochain ψ₀ cls σ b c +
      spinCochain ψ₀ cls σ c d + spinCochain ψ₀ cls σ d a = 0 := by
  unfold spinCochain
  rw [h13, h24]
  calc σ (cls a b) * ψ₀ a b + σ (cls b c) * ψ₀ b c +
        σ (cls a b) * ψ₀ c d + σ (cls b c) * ψ₀ d a
      = σ (cls a b) * (ψ₀ a b + ψ₀ c d) + σ (cls b c) * (ψ₀ b c + ψ₀ d a) := by ring
    _ = 0 := by rw [hp1, hp2, mul_zero, mul_zero, add_zero]

/-- **Gate 12A Fix (`end_to_end_V6_of_spinCochain`):**
Directly instantiates `end_to_end_V6_of_cochain` with ANY spin-class cochain
`spinCochain (psiEdge θ₀) cls σ` whose spin classes `cls` are symmetric on `X`, constant on
unit triangles in `X`, and equal on opposite sides of unit rhombi in `X`! -/
theorem end_to_end_V6_of_spinCochain {R : Type*} (θ₀ : ℝ) (X : Finset Plane)
    (cls : Plane → Plane → R) (σ : R → ZMod 3)
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1)
    (hcls_symm : ∀ x ∈ X, ∀ y ∈ X, cls y x = cls x y)
    (hcls_tri : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      dist a b = 1 → dist b c = 1 → dist c a = 1 →
      cls b c = cls a b ∧ cls c a = cls a b)
    (hcls_rhomb : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      dist a b = 1 → dist b c = 1 → dist c d = 1 → dist d a = 1 →
      a ≠ c → b ≠ d → cls c d = cls a b ∧ cls d a = cls b c)
    (hdec : IsTriRhombusDecomposable X) :
    ∃ c : {x : Plane // x ∈ (X : Set Plane)} → ZMod 3,
      ∀ u v, dist u.1 v.1 = 1 → c u ≠ c v := by
  apply end_to_end_V6_of_cochain (spinCochain (psiEdge θ₀) cls σ) X
  · intro x hx y hy hxy
    exact spinCochain_antisymm (hcls_symm x hx y hy) (psiEdge_antisymm θ₀ hxy)
  · intro x _ y _ _
    exact spinCochain_ne_zero hσ (psiEdge_ne_zero θ₀ x y)
  · intro a b c ha hb hc hab hbc hca
    have ht := hcls_tri a ha b hb c hc hab hbc hca
    exact spinCochain_triangle_zero ht.1 ht.2 (psiEdge_triangle_zero θ₀ hab hbc hca)
  · intro a b c d ha hb hc hd hab hbc hcd hda hac hbd
    have hr := hcls_rhomb a ha b hb c hc d hd hab hbc hcd hda hac hbd
    obtain ⟨hpar1, hpar2⟩ := unit_quad_is_parallelogram hab hbc hcd hda hac hbd
    have hab_ne : a ≠ b := fun h => by subst h; simp at hab
    have hbc_ne : b ≠ c := fun h => by subst h; simp at hbc
    have hp1 : psiEdge θ₀ a b + psiEdge θ₀ c d = 0 := by
      have hcd_eq : d - c = -(b - a) := by rw [hpar1]; simp
      have e1 : psiEdge θ₀ c d = -psiEdge θ₀ a b := by
        have : psiEdge θ₀ c d = psiEdge θ₀ b a := by unfold psiEdge; rw [hcd_eq]; simp
        rw [this, psiEdge_antisymm θ₀ hab_ne]
      rw [e1]; ring
    have hp2 : psiEdge θ₀ b c + psiEdge θ₀ d a = 0 := by
      have hda_eq : a - d = -(c - b) := by rw [hpar2]; simp
      have e2 : psiEdge θ₀ d a = -psiEdge θ₀ b c := by
        have : psiEdge θ₀ d a = psiEdge θ₀ c b := by unfold psiEdge; rw [hda_eq]; simp
        rw [this, psiEdge_antisymm θ₀ hbc_ne]
      rw [e2]; ring
    exact spinCochain_rhombus_zero hr.1 hr.2 hp1 hp2
  · exact hdec

/-- **Homological End-to-End Theorem V6b (Resolving Gate 12A Caveat 1.3b):**
Works for ANY cochain `ψ` (in particular ANY spin cochain `spinCochain (psiEdge θ₀) cls σ`)
and ANY deletion set `T ⊆ X` such that `cycleSum ψ l = 0` on every simple unit cycle of `X \ T`
— directly covering `ℤ/3ℤ`-merged pockets of length `≥ 5` WITHOUT requiring `X \ T` to be
tri-rhombus decomposable! Yields both `X.card - T.card ≤ 3 * α(X)` and (when `24 * |T| ≤ 5 * |X|`)
`19 * |X| ≤ 72 * α(X)`! -/
theorem end_to_end_V6b_homological (ψ : Plane → Plane → ZMod 3)
    (X T : Finset Plane) (hTX : T ⊆ X)
    (hanti : ∀ x ∈ X \ T, ∀ y ∈ X \ T, x ≠ y → ψ y x = -ψ x y)
    (hnz : ∀ x ∈ X \ T, ∀ y ∈ X \ T, dist x y = 1 → ψ x y ≠ 0)
    (hzero : ∀ l, IsSimpleUnitCycle (X \ T) l → cycleSum ψ l = 0) :
    (∃ c : {x : Plane // x ∈ X \ T} → ZMod 3,
      ∀ u v : {x : Plane // x ∈ X \ T}, dist u.1 v.1 = 1 → c u ≠ c v) ∧
    X.card - T.card ≤ 3 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  classical
  let Y := X \ T
  let G := UnitDistancePlaneGraph (Y : Set Plane)
  let ψG : {x : Plane // x ∈ (Y : Set Plane)} → {x : Plane // x ∈ (Y : Set Plane)} → ZMod 3 :=
    fun u v => ψ u.1 v.1
  have hantiG : ∀ u v, G.Adj u v → ψG v u = -ψG u v := by
    intro u v huv
    have hne : u.1 ≠ v.1 := fun h => G.ne_of_adj huv (Subtype.ext h)
    exact hanti u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) hne
  have hnzG : ∀ u v, G.Adj u v → ψG u v ≠ 0 :=
    fun u v huv => hnz u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) huv
  have hsimple : ∀ u (p : G.Walk u u), 3 ≤ p.length → p.support.tail.Nodup → walkSum ψG p = 0 := by
    intro u p hlen hnd
    obtain ⟨hsum, hunit, hmlen⟩ := closed_walk_to_cycleSum ψ p (by omega)
    rw [hsum]
    apply hzero
    refine ⟨by omega, ?_, ?_, hunit⟩
    · exact hnd.map (fun _ _ h => Subtype.ext h)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Finset.mem_coe.mp y.2
  obtain ⟨c, hc⟩ := coboundary_three_colorable G ψG hantiG hnzG
    (walkSum_eq_zero_of_simple_cycles G ψG hantiG hsimple)
  refine ⟨⟨fun x => c ⟨x.1, Finset.mem_coe.mpr x.2⟩, fun u v huv => hc _ _ huv⟩, ?_⟩
  exact indepNum_ge_of_vd3 X T hTX
    (fun x => c ⟨x.1, Finset.mem_coe.mpr x.2⟩)
    (fun u v huv => hc _ _ huv)

/-- **Homological `19/72 > 5/19` Corollary for Arbitrary Spin Cochains (`Gate 12A §1.3b` Closed):** -/
theorem end_to_end_V6b_homological_19_72 {R : Type*} (θ₀ : ℝ)
    (X T : Finset Plane) (hTX : T ⊆ X)
    (cls : Plane → Plane → R) (σ : R → ZMod 3)
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1)
    (hcls_symm : ∀ x ∈ X \ T, ∀ y ∈ X \ T, cls y x = cls x y)
    (hzero : ∀ l, IsSimpleUnitCycle (X \ T) l →
      cycleSum (spinCochain (psiEdge θ₀) cls σ) l = 0)
    (hT : 24 * T.card ≤ 5 * X.card) :
    19 * X.card ≤ 72 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  obtain ⟨⟨c, hc⟩, _⟩ := end_to_end_V6b_homological (spinCochain (psiEdge θ₀) cls σ) X T hTX
    (fun x hx y hy hxy => spinCochain_antisymm (hcls_symm x hx y hy) (psiEdge_antisymm θ₀ hxy))
    (fun x _ y _ _ => spinCochain_ne_zero hσ (psiEdge_ne_zero θ₀ x y))
    hzero
  exact nineteen_seventy_seconds_of_vd3_le_5_24 X T hTX hT c hc

/-- **Lemma `C12-2` Algebraic Core (Universal 1-or-2-Flip Zeroing in `ZMod 3`):**
If a face has nonzero charge `q ∈ {1, 2}` and two distinct active spin classes contributing
nonzero terms `c₁, c₂ ∈ {1, 2}` (so flipping class `i` shifts `q ↦ q - 2 c_i = q + c_i`),
then at least ONE of the 1-flips (`q + c₁`, `q + c₂`) or the 2-flip (`q + c₁ + c₂`) equals `0`! -/
theorem spin_two_class_zeroing (q c₁ c₂ : ZMod 3)
    (hq : q ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    q + c₁ = 0 ∨ q + c₂ = 0 ∨ q + c₁ + c₂ = 0 := by
  revert q c₁ c₂ hq hc₁ hc₂
  decide

/-! ## Section 5: Lemma `C12-1` (No Parallel Edges on Chord-Free Strictly Convex Penny 5-Faces) -/

/-- **Lemma `C12-1`, Part 1 (No Antiparallel Non-Adjacent Edges):**
If two non-adjacent directed unit edges `v₁ → v₂` and `v₄ → v₀` of a unit 5-cycle are
antiparallel (`v₂ - v₁ = -(v₀ - v₄)`), then `dist v₂ v₄ = 1` (a unit chord!). -/
theorem penny_five_cycle_antiparallel_forces_chord {v₀ v₁ v₂ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1) (hanti : v₂ - v₁ = -(v₀ - v₄)) :
    dist v₂ v₄ = 1 := by
  have heq : v₂ - v₄ = v₁ - v₀ := by
    ext i
    have hi := congrArg (fun p : Plane => p i) hanti
    simp only [PiLp.sub_apply, PiLp.neg_apply] at hi ⊢
    linarith
  have hsq : dist v₂ v₄ ^ 2 = dist v₀ v₁ ^ 2 := by
    rw [← dist_sq_coords, ← dist_sq_coords]
    have h0 := congrArg (fun p : Plane => p 0) heq
    have h1 := congrArg (fun p : Plane => p 1) heq
    simp only [PiLp.sub_apply] at h0 h1
    have hd0 : v₄ 0 - v₂ 0 = -(v₁ 0 - v₀ 0) := by linarith
    have hd1 : v₄ 1 - v₂ 1 = -(v₁ 1 - v₀ 1) := by linarith
    rw [hd0, hd1, neg_sq, neg_sq]
  rw [h01] at hsq
  have hnn : 0 ≤ dist v₂ v₄ := dist_nonneg
  nlinarith

/-- **Lemma `C12-1`, Part 2 (No Same-Direction Non-Adjacent Edges on Strictly Convex 5-Face):**
If two non-adjacent directed edges `v₁ → v₂` and `v₄ → v₀` have the SAME vector
(`v₂ - v₁ = v₀ - v₄`), then the signed turns at `v₀` and `v₁` have opposite signs:
`cross2 (v₀ - v₄) (v₁ - v₀) = -cross2 (v₁ - v₀) (v₂ - v₁)`, contradicting strict convexity
(where all turns along the cycle have the same strict sign)! -/
theorem penny_five_cycle_same_dir_contradicts_convex {v₀ v₁ v₂ v₄ : Plane}
    (hsame : v₂ - v₁ = v₀ - v₄)
    (hturn0 : 0 < cross2 (v₀ - v₄) (v₁ - v₀))
    (hturn1 : 0 < cross2 (v₁ - v₀) (v₂ - v₁)) : False := by
  rw [hsame, cross2_anticomm] at hturn1
  linarith

/-- CW mirror of `penny_five_cycle_same_dir_contradicts_convex`. -/
theorem penny_five_cycle_same_dir_contradicts_convex_cw {v₀ v₁ v₂ v₄ : Plane}
    (hsame : v₂ - v₁ = v₀ - v₄)
    (hturn0 : cross2 (v₀ - v₄) (v₁ - v₀) < 0)
    (hturn1 : cross2 (v₁ - v₀) (v₂ - v₁) < 0) : False := by
  rw [hsame, cross2_anticomm] at hturn1
  linarith

end Erdos1066.PlanarCohomologyV6
