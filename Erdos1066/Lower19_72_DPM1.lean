module

public import Erdos1066.Lower19_72_DPRun

@[expose] public section

/-!
# `M1` Junction Transfer (`DP14`) & Post-`M1` Soundness (`19 / 72`)

Pure-kernel executable transfer operators and first-principles soundness theorems
(ZERO `sorry`, ZERO `native_decide`, standard kernel axioms only):

1. **`M1State` & `DP14`**: Exact 14-state post-`M1` frontier table preserving `(unpaid_q_am1, xq_am1)`
   in `(cq, cs)` even when `T = ∅` (`M1State.empty true` vs `M1State.empty false`), matching
   `step_across_m1_v7` 1-to-1, together with `DP14.leBool`, `paretoAdd14`, and `paretoMerge14`.
2. **`M1InFrontier`, `M1OutFrontier`, `SoundM1In`, `SoundM1Out`, `SoundPoolM1Out`**:
   Exact geometric frontier invariants for `em = 2` (`m1_sel` selectable apex `q_{a-1}`)
   and post-`M1` (`from_m1 = true`) frontiers with exact `+1` paid-for-`qLeft` accounting.
3. **`SoundM1Out.stepFromFrontier`, `SoundM1Out.stepFromM1In`**:
   Soundness of `stepM1 : DP13 → Bool → Bool → DP14` for both `in_m1_sel = false` and `true`.
4. **`SoundM1Out.closeNonTri_realizes`, `SoundM1Out.closeNonTri_chargeXp`**:
   Soundness of `closeM1NonTri : DP14 → DP13` (pre-paying `w_b` inside `pre'` whenever
   `xq_am1 = true`) and combined `closeM1NonTri + chargeXp 1` putting `w_b` into `charged`.
5. **`closeRightM1Score` & `SoundM1Out.closeRightM1_contradiction`**:
   Exact soundness of closing an `M1OutFrontier` at right anchor `ra = "tri4"` (`p_{b+1}[4, ext=2]`).
6. **`stepA5FromM1` & `SoundDP13.stepA5FromM1`**:
   Exact soundness of entering `A5` (`t0 = true`) directly from an `M1OutFrontier`.
-/

namespace Erdos1066.Lower19_72.DPM1

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun

private lemma mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

private lemma exists_of_foldl_cond_max {α : Type*} (l : List α) (p : α → Bool) (f : α → Int) (acc : Int)
    (hlt : acc < l.foldl (fun a x => if p x then max a (f x) else a) acc) :
    ∃ x ∈ l, p x = true ∧ f x = l.foldl (fun a x => if p x then max a (f x) else a) acc := by
  have hge : ∀ (xs : List α) (a : Int), a ≤ xs.foldl (fun b y => if p y then max b (f y) else b) a := by
    intro xs; induction xs with
    | nil => intro a; exact le_refl _
    | cons hd tl ih =>
      intro a; simp only [List.foldl_cons]
      cases p hd
      · exact ih a
      · exact le_trans (le_max_left a (f hd)) (ih (max a (f hd)))
  induction l generalizing acc with
  | nil => exact absurd hlt (lt_irrefl _)
  | cons hd tl ih =>
    simp only [List.foldl_cons] at hlt ⊢
    cases hph : p hd with
    | false =>
      simp only [hph, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      obtain ⟨x, hx, hpx, hfx⟩ := ih acc hlt
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx, hfx⟩
    | true =>
      simp only [hph, ↓reduceIte] at hlt ⊢
      set M := tl.foldl (fun b y => if p y then max b (f y) else b) (max acc (f hd))
      have hle_M : max acc (f hd) ≤ M := hge tl (max acc (f hd))
      rcases lt_or_eq_of_le hle_M with hlt' | heq'
      · obtain ⟨x, hx, hpx, hfx⟩ := ih (max acc (f hd)) hlt'
        exact ⟨x, List.mem_cons_of_mem _ hx, hpx, hfx⟩
      · refine ⟨hd, List.mem_cons_self .., hph, ?_⟩
        rw [← heq'] at hlt ⊢
        rcases le_total acc (f hd) with h1 | h1
        · exact (max_eq_right h1).symm
        · rw [max_eq_left h1] at hlt; exact absurd hlt (lt_irrefl _)

/-! ## Section 1: Exact 14-State Post-`M1` Table (`M1State`, `DP14`) & Pareto Pool -/

/-- Exact 14 reachable keys `(xp_b, cov_pb, unpaid_q_am1, xq_am1, ne)` after `M1`:
unlike `State13`, preserves `unpaid_q_am1` even when `ne = false` (`T = ∅`). -/
inductive M1State where
  | empty (cq : Bool)
  | on (cq cs : Bool)
  | off (cp cq cs : Bool)
  deriving DecidableEq, Repr

namespace M1State

def ne : M1State → Bool
  | .empty _ => false
  | .on _ _ => true
  | .off _ _ _ => true

def xp : M1State → Bool
  | .on _ _ => true
  | _ => false

def cp : M1State → Bool
  | .off cp _ _ => cp
  | _ => false

def cq : M1State → Bool
  | .empty cq => cq
  | .on cq _ => cq
  | .off _ cq _ => cq

def cs : M1State → Bool
  | .on _ cs => cs
  | .off _ _ cs => cs
  | .empty _ => false

def all : List M1State :=
  [.empty false, .empty true,
   .on false false, .on false true, .on true false, .on true true,
   .off false false false, .off false false true, .off false true false, .off false true true,
   .off true false false, .off true false true, .off true true false, .off true true true]

end M1State

/-- Pure-kernel 14-entry DP table for `M1OutFrontier`. -/
structure DP14 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int
  a8 : Int
  a9 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a13 : Int
  deriving DecidableEq, Repr

namespace DP14

def get (d : DP14) : M1State → Int
  | .empty false => d.a0
  | .empty true => d.a1
  | .on false false => d.a2
  | .on false true => d.a3
  | .on true false => d.a4
  | .on true true => d.a5
  | .off false false false => d.a6
  | .off false false true => d.a7
  | .off false true false => d.a8
  | .off false true true => d.a9
  | .off true false false => d.a10
  | .off true false true => d.a11
  | .off true true false => d.a12
  | .off true true true => d.a13

def ofFn (f : M1State → Int) : DP14 where
  a0 := f (.empty false)
  a1 := f (.empty true)
  a2 := f (.on false false)
  a3 := f (.on false true)
  a4 := f (.on true false)
  a5 := f (.on true true)
  a6 := f (.off false false false)
  a7 := f (.off false false true)
  a8 := f (.off false true false)
  a9 := f (.off false true true)
  a10 := f (.off true false false)
  a11 := f (.off true false true)
  a12 := f (.off true true false)
  a13 := f (.off true true true)

@[simp] theorem get_ofFn (f : M1State → Int) (s : M1State) :
    (ofFn f).get s = f s := by
  cases s with
  | empty cq => cases cq <;> rfl
  | on cq cs => cases cq <;> cases cs <;> rfl
  | off cp cq cs => cases cp <;> cases cq <;> cases cs <;> rfl

def le (d₁ d₂ : DP14) : Prop := ∀ s : M1State, d₁.get s ≤ d₂.get s

def leBool (d₁ d₂ : DP14) : Bool :=
  decide (d₁.a0 ≤ d₂.a0) && decide (d₁.a1 ≤ d₂.a1) &&
  decide (d₁.a2 ≤ d₂.a2) && decide (d₁.a3 ≤ d₂.a3) &&
  decide (d₁.a4 ≤ d₂.a4) && decide (d₁.a5 ≤ d₂.a5) &&
  decide (d₁.a6 ≤ d₂.a6) && decide (d₁.a7 ≤ d₂.a7) &&
  decide (d₁.a8 ≤ d₂.a8) && decide (d₁.a9 ≤ d₂.a9) &&
  decide (d₁.a10 ≤ d₂.a10) && decide (d₁.a11 ≤ d₂.a11) &&
  decide (d₁.a12 ≤ d₂.a12) && decide (d₁.a13 ≤ d₂.a13)

theorem le_of_leBool {d₁ d₂ : DP14} (h : leBool d₁ d₂ = true) : le d₁ d₂ := by
  unfold leBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  intro s
  cases s with
  | empty cq => cases cq <;> assumption
  | on cq cs => cases cq <;> cases cs <;> assumption
  | off cp cq cs => cases cp <;> cases cq <;> cases cs <;> assumption

def stateBoolPairs : List (M1State × Bool) :=
  M1State.all.flatMap (fun s => [(s, false), (s, true)])

end DP14

def paretoAdd14 (P : List DP14) (d : DP14) : List DP14 :=
  if P.any (fun d0 => DP14.leBool d0 d) then P
  else d :: P.filter (fun d0 => !DP14.leBool d d0)

def paretoMerge14 (pools : List (List DP14)) : List DP14 :=
  pools.foldl (fun acc pl => pl.foldl paretoAdd14 acc) []

/-! ## Section 2: `M1InFrontier`, `M1OutFrontier`, and Exact Transfer Operators -/

/-- Frontier immediately before `M1 = (p_a[3], p_b[3])` in `m1_sel` mode (`em_in = 2`),
where `qSel = q_{a-1}` was selectable (`s.cs ↔ qSel ∈ T`) and `s.cq` tracks coverage/selection. -/
structure M1InFrontier (M : MinimalCounterexample19_72) where
  proc : Finset Plane
  hproc_sub : proc ⊆ M.X
  charged : Finset Plane
  hcharged_sub : charged ⊆ M.X
  pCur : Plane
  qSel : Plane
  hp_mem : pCur ∈ proc
  hq_mem : qSel ∈ proc
  hp_not_ch : pCur ∉ charged
  hq_not_ch : qSel ∉ charged
  hqp_ne : qSel ≠ pCur

def M1InFrontier.Realizes {M : MinimalCounterexample19_72} (F : M1InFrontier M)
    (s : State13) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (s.ne = true → T.Nonempty) ∧
    (F.pCur ∈ T ↔ s.xp = true) ∧
    (F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre) ∧
    (F.qSel ∈ T ↔ s.cs = true) ∧
    (F.qSel ∈ openNbPlane M.X T → s.cq = true ∨ F.qSel ∈ pre) ∧
    val ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int)

def SoundM1In {M : MinimalCounterexample19_72} (F : M1InFrontier M) (dp : DP13) : Prop :=
  ∀ s : State13, NEG < dp.get s → F.Realizes s (dp.get s)

/-- Frontier immediately after `M1 = (p_a[3], p_b[3])` (`from_m1 = true`) at `pCur = p_b`,
with optional left apex `qLeft = q_{a-1}`. Bit `s.cs` records `qLeft ∈ T`; bit `s.cq` records
whether `qLeft` is unpaid (`qLeft ∉ T ∧ (qLeft ∉ openNb(T) ∨ qLeft ∈ pre)`). When
`!s.cq && !s.cs && F.qLeft.isSome`, `W_N` has already been paid for `qLeft` in `val`. -/
structure M1OutFrontier (M : MinimalCounterexample19_72) where
  proc : Finset Plane
  hproc_sub : proc ⊆ M.X
  charged : Finset Plane
  hcharged_sub : charged ⊆ M.X
  pCur : Plane
  hp_mem : pCur ∈ proc
  hp_not_ch : pCur ∉ charged
  qLeft : Option Plane
  hq_sub : ∀ q, qLeft = some q → q ∈ M.X ∧ q ∉ charged ∧ q ≠ pCur
  preSet : Finset Plane := ∅

def M1OutFrontier.Realizes {M : MinimalCounterexample19_72} (F : M1OutFrontier M)
    (s : M1State) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (s.ne = true → T.Nonempty) ∧
    (F.pCur ∈ T ↔ s.xp = true) ∧
    (F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre) ∧
    (∀ q, F.qLeft = some q → (q ∈ T ↔ s.cs = true)) ∧
    (∀ q, F.qLeft = some q → s.cq = true → q ∉ T ∧ (q ∉ openNbPlane M.X T ∨ q ∈ pre)) ∧
    (∀ w ∈ F.preSet, w ∈ openNbPlane M.X (T.erase F.pCur) → w ∈ pre) ∧
    val ≤ W_S * (T.card : Int) +
      W_N * (((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
        (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0))

lemma M1OutFrontier.card_insOpt_le {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {T pre : Finset Plane} {s : M1State}
    (hqT : ∀ q, F.qLeft = some q → (q ∈ T ↔ s.cs = true))
    (hunp : ∀ q, F.qLeft = some q → s.cq = true → q ∉ T ∧ (q ∉ openNbPlane M.X T ∨ q ∈ pre)) :
    ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) := by
  classical
  let Qadd : Finset Plane := if !s.cq && !s.cs then F.qLeft.elim ∅ (fun q => {q}) else ∅
  have hsub : openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre) ⊆
      (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ Qadd := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre⟩ := hv
    · rcases mem_insOpt.mp hvCh with hqv | hvOld
      · cases hcs : s.cs with
        | true =>
          have hvT : v ∈ T := (hqT v hqv).mpr hcs
          exact absurd hvT (Finset.mem_filter.mp hvNb).2.1
        | false =>
          cases hcq : s.cq with
          | true =>
            have hvP : v ∈ pre := (hunp v hqv hcq).2.resolve_left (not_not.mpr hvNb)
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvP⟩)
          | false =>
            exact Finset.mem_union_right _ (by simp [Qadd, hcq, hcs, hqv])
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvOld⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre⟩)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) Qadd
  have hQc : (Qadd.card : Int) ≤ if !s.cq && !s.cs && F.qLeft.isSome then 1 else 0 := by
    cases hq : F.qLeft <;> cases hcq : s.cq <;> cases hcs : s.cs <;> simp [Qadd, hq, hcq, hcs]
  have hci : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (Qadd.card : Int) := by
    exact_mod_cast le_trans hc1 hc2
  linarith

def SoundM1Out {M : MinimalCounterexample19_72} (F : M1OutFrontier M) (dp : DP14) : Prop :=
  ∀ s : M1State, NEG < dp.get s → F.Realizes s (dp.get s)

theorem SoundM1Out.mono {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d₁ d₂ : DP14}
    (hle : DP14.le d₁ d₂) (h2 : SoundM1Out F d₂) : SoundM1Out F d₁ := by
  intro s hgt
  have hle_s := hle s
  obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, hsc⟩ := h2 s (lt_of_lt_of_le hgt hle_s)
  exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, le_trans hle_s hsc⟩

def SoundPoolM1Out {M : MinimalCounterexample19_72} (F : M1OutFrontier M) (P : List DP14) : Prop :=
  ∃ d ∈ P, SoundM1Out F d

theorem SoundPoolM1Out.paretoAdd {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {P : List DP14} {d : DP14}
    (h : SoundPoolM1Out F P ∨ SoundM1Out F d) :
    SoundPoolM1Out F (paretoAdd14 P d) := by
  unfold paretoAdd14
  by_cases hany : P.any (fun d0 => DP14.leBool d0 d) = true
  · simp only [hany, ↓reduceIte]
    rcases h with hP | hd
    · exact hP
    · obtain ⟨d0, hd0P, hle⟩ := List.any_eq_true.mp hany
      exact ⟨d0, hd0P, SoundM1Out.mono (DP14.le_of_leBool hle) hd⟩
  · have hanyf : P.any (fun d0 => DP14.leBool d0 d) = false := Bool.eq_false_iff.mpr hany
    simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
    rcases h with ⟨d', hd'P, hd'⟩ | hd
    · by_cases hdom : DP14.leBool d d' = true
      · exact ⟨d, List.mem_cons_self .., SoundM1Out.mono (DP14.le_of_leBool hdom) hd'⟩
      · have hdomf : DP14.leBool d d' = false := Bool.eq_false_iff.mpr hdom
        exact ⟨d', List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd'P, by simp [hdomf]⟩), hd'⟩
    · exact ⟨d, List.mem_cons_self .., hd⟩

theorem SoundPoolM1Out.paretoMerge {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {pools : List (List DP14)} {P : List DP14} (hP : P ∈ pools) (hs : SoundPoolM1Out F P) :
    SoundPoolM1Out F (paretoMerge14 pools) := by
  have hfold_pl : ∀ (pl acc : List DP14),
      (SoundPoolM1Out F acc ∨ SoundPoolM1Out F pl) →
      SoundPoolM1Out F (pl.foldl paretoAdd14 acc) := by
    intro pl
    induction pl with
    | nil =>
      intro acc h; rcases h with ha | ⟨d, hd, _⟩
      · exact ha
      · cases hd
    | cons d tl ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rcases h with ha | ⟨d', hd', hs'⟩
      · exact Or.inl (SoundPoolM1Out.paretoAdd (Or.inl ha))
      · rcases List.mem_cons.mp hd' with rfl | htl
        · exact Or.inl (SoundPoolM1Out.paretoAdd (Or.inr hs'))
        · exact Or.inr ⟨d', htl, hs'⟩
  have hfold_all : ∀ (ps : List (List DP14)) (acc : List DP14),
      (SoundPoolM1Out F acc ∨ ∃ pl ∈ ps, SoundPoolM1Out F pl) →
      SoundPoolM1Out F (ps.foldl (fun a pl => pl.foldl paretoAdd14 a) acc) := by
    intro ps
    induction ps with
    | nil =>
      intro acc h; rcases h with ha | ⟨_, hmem, _⟩
      · exact ha
      · cases hmem
    | cons hd tl ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rcases h with ha | ⟨pl, hpl, hspl⟩
      · exact Or.inl (hfold_pl hd acc (Or.inl ha))
      · rcases List.mem_cons.mp hpl with rfl | htl
        · exact Or.inl (hfold_pl pl acc (Or.inr hspl))
        · exact Or.inr ⟨pl, htl, hspl⟩
  exact hfold_all pools [] (Or.inr ⟨P, hP, hs⟩)

/-- Single-source transition across `M1 = (p_a[3], p_b[3])` preserving `(unpaid_q_am1, xq_am1)` in
`(cq, cs)` (exact 1-to-1 mirror of `step_across_m1_v7`). -/
def stepM1Edge (s : State13) (v : Int) (prev_q_alive in_m1_sel xp_b : Bool) : M1State × Int :=
  if v ≤ NEG || (s.xp && xp_b) then (.empty false, NEG)
  else
    let xq_am1 : Bool := in_m1_sel && s.cs
    let base : Int := v + (if !xq_am1 && prev_q_alive && (s.cq || s.xp) then W_N else 0)
    let unpaid : Bool := !xq_am1 && prev_q_alive && !(s.cq || s.xp)
    let sc : Int := base + (if xp_b then W_S else 0) + (if !s.xp && (s.cp || xp_b) then W_N else 0)
    let new_ne : Bool := s.ne || xp_b
    let s' : M1State :=
      if !new_ne then .empty unpaid
      else if xp_b then .on unpaid xq_am1
      else .off s.xp unpaid xq_am1
    (s', sc)

/-- Step `DP13` across `M1 = (p_a[3], p_b[3])` (`em_in = 2` iff `in_m1_sel = true`). -/
def stepM1 (d : DP13) (prev_q_alive in_m1_sel : Bool) : DP14 :=
  let d0 := if in_m1_sel then d else d.closeS
  DP14.ofFn fun s' =>
    DP13.stateBoolPairs.foldl (fun acc sb =>
      let (t, sc) := stepM1Edge sb.1 (d0.get sb.1) prev_q_alive in_m1_sel sb.2
      max acc (if t == s' then sc else NEG)) NEG

/-- Close `M1` output (`DP14`) into standard `DP13` when leaving into a non-`tri4` interval:
charges `W_N` for `p_b`'s 3rd neighbor `w_b` whenever `xq_am1 = cs = true`, zeroing `(cq, cs)`. -/
def closeM1NonTri (d : DP14) : DP13 :=
  DP13.ofFn fun s' =>
    M1State.all.foldl (fun acc s =>
      let v := d.get s
      if v ≤ NEG then acc
      else
        let sc := v + (if s.cs then W_N else 0)
        let t : State13 :=
          if !s.ne then .empty
          else if s.xp then .on false false
          else .off s.cp false false
        if t == s' then max acc sc else acc) NEG

/-! ## Section 3: Soundness of `stepM1` (Both `in_m1_sel = false` and `in_m1_sel = true`) -/

private lemma openNb_inter_preSwap_m1 {X : Finset Plane} {T ch pre S : Finset Plane} :
    openNbPlane X T ∩ ((ch \ S) ∪ (pre ∪ (openNbPlane X T ∩ (ch ∩ S)))) =
      openNbPlane X T ∩ (ch ∪ pre) := by
  classical
  ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto

private lemma stepM1_core {M : MinimalCounterexample19_72}
    (proc charged : Finset Plane) (hproc_sub : proc ⊆ M.X) (hch_sub : charged ⊆ M.X)
    (pA pB : Plane) (hpA_mem : pA ∈ proc) (_hpA_not_ch : pA ∉ charged)
    (hpB_X : pB ∈ M.X) (hpB_not_proc : pB ∉ proc) (hpB_not_ch : pB ∉ charged)
    (hpB_only_pA : ∀ x ∈ proc, dist x pB = 1 → x = pA)
    (Sw : Finset Plane) (hSw_ch : ∀ w ∈ Sw, w ∉ insert pB proc ∧ w ∈ charged)
    (hpB_ext : unitNbs M.X pB ∩ (charged \ Sw) = ∅)
    (qLeft : Option Plane) (prev_q_alive in_m1_sel : Bool)
    (hq_isSome : qLeft.isSome = prev_q_alive)
    (hq_info : ∀ q, qLeft = some q → q ∈ M.X ∧ q ∉ charged ∧ q ≠ pA ∧ q ≠ pB ∧ dist pB q ≠ 1)
    (d0 : DP13)
    (hd0 : ∀ s, NEG < d0.get s →
      ∃ T pre : Finset Plane,
        T ⊆ proc ∧ pre ⊆ openNbPlane M.X T ∧ IsIndepPlane T ∧
        (s.ne = true → T.Nonempty) ∧
        (pA ∈ T ↔ s.xp = true) ∧
        (pA ∈ openNbPlane M.X T → s.cp = true ∨ pA ∈ pre) ∧
        (∀ q, qLeft = some q → (q ∈ T ↔ (in_m1_sel && s.cs) = true)) ∧
        (∀ q, qLeft = some q → q ∈ openNbPlane M.X T → s.cq = true ∨ q ∈ pre) ∧
        d0.get s ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (charged ∪ pre)).card : Int)) :
    let F' : M1OutFrontier M :=
      { proc := insert pB proc
        hproc_sub := Finset.insert_subset hpB_X hproc_sub
        charged := insert pA (charged \ Sw)
        hcharged_sub := Finset.insert_subset (hproc_sub hpA_mem) (Finset.sdiff_subset.trans hch_sub)
        pCur := pB
        hp_mem := Finset.mem_insert_self pB proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpB_not_proc (h ▸ hpA_mem), fun h => hpB_not_ch (Finset.mem_sdiff.mp h).1⟩
        qLeft := qLeft
        hq_sub := fun q hq => by
          have hi := hq_info q hq
          refine ⟨hi.1, ?_, hi.2.2.2.1⟩
          rw [Finset.mem_insert]; push Not; exact ⟨hi.2.2.1, fun h => hi.2.1 (Finset.mem_sdiff.mp h).1⟩
        preSet := Sw }
    SoundM1Out F'
      (DP14.ofFn fun s' =>
        DP13.stateBoolPairs.foldl (fun acc sb =>
          let (t, sc) := stepM1Edge sb.1 (d0.get sb.1) prev_q_alive in_m1_sel sb.2
          max acc (if t == s' then sc else NEG)) NEG) := by
  classical
  intro F' s' hgt
  rw [DP14.get_ofFn] at hgt ⊢
  set evalSB : State13 × Bool → Int := fun sb =>
    let (t, sc) := stepM1Edge sb.1 (d0.get sb.1) prev_q_alive in_m1_sel sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp_b⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt ⊢
  dsimp only [evalSB] at hgt ⊢
  set res := stepM1Edge s (d0.get s) prev_q_alive in_m1_sel xp_b with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne
    have hf : (res.1 == s') = false := Bool.eq_false_iff.mpr hne
    simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : (d0.get s ≤ NEG || (s.xp && xp_b)) = false := by
    by_contra hg
    have ht : (d0.get s ≤ NEG || (s.xp && xp_b)) = true := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, stepM1Edge, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  have hguard_parts : ¬(d0.get s ≤ NEG) ∧ (s.xp && xp_b) = false := by
    rw [Bool.or_eq_false_iff] at hguard
    exact ⟨of_decide_eq_false hguard.1, hguard.2⟩
  have hv_gt : NEG < d0.get s := lt_of_not_ge hguard_parts.1
  have hno_adj : (s.xp && xp_b) = false := hguard_parts.2
  obtain ⟨T, pre, hsub, hpre, hind, hneT, hxp, hcp, hqT_iff, hcq, hsc⟩ := hd0 s hv_gt
  have hpB_not_T : pB ∉ T := fun h => hpB_not_proc (hsub h)
  set xq_am1 : Bool := in_m1_sel && s.cs
  set unpaid : Bool := !xq_am1 && prev_q_alive && !(s.cq || s.xp)
  have hres_eq :
      res =
        (let base : Int := d0.get s + (if !xq_am1 && prev_q_alive && (s.cq || s.xp) then W_N else 0)
         let sc : Int := base + (if xp_b then W_S else 0) + (if !s.xp && (s.cp || xp_b) then W_N else 0)
         let new_ne : Bool := s.ne || xp_b
         let t' : M1State :=
           if !new_ne then .empty unpaid
           else if xp_b then .on unpaid xq_am1
           else .off s.xp unpaid xq_am1
         (t', sc)) := by
    simp only [hres_def, stepM1Edge, hguard, Bool.false_eq_true, ↓reduceIte, xq_am1, unpaid]
  let T' : Finset Plane := if xp_b then insert pB T else T
  let ch_sw : Finset Plane := charged \ Sw
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (charged ∩ Sw))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hT_sub_T' : T ⊆ T' := by cases hb : xp_b <;> simp [T', hb, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hT'_sub : T' ⊆ insert pB proc := by
    cases xp_b with
    | false => exact hsub.trans (Finset.subset_insert pB proc)
    | true => exact Finset.insert_subset_insert pB hsub
  have hT'_ind : IsIndepPlane T' := by
    cases hb : xp_b with
    | false => simpa [T', hb] using hind
    | true =>
      have hsxp_f : s.xp = false := by rw [hb, Bool.and_true] at hno_adj; exact hno_adj
      have hpA_not_T : pA ∉ T := fun h => by have := hxp.mp h; simp [hsxp_f] at this
      intro x hx y hy hxy hd
      simp only [T', hb, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact hxy rfl
      · exact hpA_not_T ((hpB_only_pA y (hsub hyT) (by rw [dist_comm]; exact hd)) ▸ hyT)
      · exact hpA_not_T ((hpB_only_pA x (hsub hxT) hd) ▸ hxT)
      · exact hind hxT hyT hxy hd
  have hs'_fields :
      (s'.ne = (s.ne || xp_b)) ∧
      (s'.xp = xp_b) ∧
      (s'.cp = if xp_b then false else if s.ne then s.xp else false) ∧
      (s'.cq = unpaid) ∧
      (s'.cs = xq_am1) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases s with
    | empty =>
      cases xp_b <;> simp [State13.ne, State13.cs, xq_am1, M1State.ne, M1State.xp, M1State.cp, M1State.cq, M1State.cs]
    | on _ _ =>
      cases xp_b <;> simp [State13.ne, State13.xp, M1State.ne, M1State.xp, M1State.cp, M1State.cq, M1State.cs]
    | off _ _ _ =>
      cases xp_b <;> simp [State13.ne, State13.xp, M1State.ne, M1State.xp, M1State.cp, M1State.cq, M1State.cs]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro hne'; rw [hs'_fields.1] at hne'
    cases hb : xp_b with
    | true => simp [T', hb]
    | false => rw [hb, Bool.or_false] at hne'; simpa [T', hb] using hneT hne'
  have hT'_xp : pB ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]; cases hb : xp_b <;> simp [T', hb, hpB_not_T]
  have hT'_cp : pB ∈ openNbPlane M.X T' → s'.cp = true ∨ pB ∈ pre' := by
    intro hmem; left
    obtain ⟨_, hpB_not_T', x, hxT', hd⟩ := Finset.mem_filter.mp hmem
    have hbf : xp_b = false := by
      cases hb : xp_b with | false => rfl | true => exact absurd (by simp [T', hb]) hpB_not_T'
    have hxT : x ∈ T := by simpa [T', hbf] using hxT'
    have hxeq := hpB_only_pA x (hsub hxT) hd
    have hsxp_t : s.xp = true := hxp.mp (hxeq ▸ hxT)
    have hsne_t : s.ne = true := by cases s <;> simp_all [State13.xp, State13.ne]
    rw [hs'_fields.2.2.1, hbf, hsne_t, hsxp_t]; rfl
  have hT'_qT : ∀ q, qLeft = some q → (q ∈ T' ↔ s'.cs = true) := by
    intro q hq
    rw [hs'_fields.2.2.2.2]
    have hq_iff_T : q ∈ T' ↔ q ∈ T := by
      cases hb : xp_b with
      | false => simp [T', hb]
      | true =>
        simp only [T', hb, ↓reduceIte, Finset.mem_insert]
        exact ⟨fun h => h.resolve_left (hq_info q hq).2.2.2.1, Or.inr⟩
    exact hq_iff_T.trans (hqT_iff q hq)
  have hq_nb_T : ∀ q, qLeft = some q → q ∈ openNbPlane M.X T' → q ∈ openNbPlane M.X T := by
    intro q hq hnb
    obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb
    have hxT : x ∈ T := by
      cases hb : xp_b with
      | false => simpa [T', hb] using hxT'
      | true =>
        simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
        rcases hxT' with rfl | hxT
        · exact absurd hdxq (hq_info q hq).2.2.2.2
        · exact hxT
    exact Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
  have hT'_unp : ∀ q, qLeft = some q → s'.cq = true → q ∉ T' ∧ (q ∉ openNbPlane M.X T' ∨ q ∈ pre') := by
    intro q hq hscq
    rw [hs'_fields.2.2.2.1] at hscq
    have hunp_parts : xq_am1 = false ∧ s.cq = false ∧ s.xp = false := by
      cases hx : xq_am1 <;> cases hpa : prev_q_alive <;> cases hc : s.cq <;> cases hp : s.xp <;>
        simp [unpaid, hx, hpa, hc, hp] at hscq; exact ⟨rfl, rfl, rfl⟩
    have hq_not_T' : q ∉ T' := by
      intro hmem
      have hxqt := (hT'_qT q hq).mp hmem
      rw [hs'_fields.2.2.2.2] at hxqt
      simp [hunp_parts.1] at hxqt
    refine ⟨hq_not_T', ?_⟩
    by_cases hnb : q ∈ openNbPlane M.X T'
    · right
      have hqpre : q ∈ pre := (hcq q hq (hq_nb_T q hq hnb)).resolve_left (by simp [hunp_parts.2.1])
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hqpre, hq_not_T'⟩
    · exact Or.inl hnb
  have hT'_wB : ∀ w ∈ F'.preSet, w ∈ openNbPlane M.X (T'.erase F'.pCur) → w ∈ pre' := by
    intro w hw hnb
    have hTeq : T'.erase F'.pCur = T := by
      change T'.erase pB = T
      cases hb : xp_b with
      | false => simp [T', hb, Finset.erase_eq_of_notMem hpB_not_T]
      | true => simp [T', hb, Finset.erase_insert hpB_not_T]
    rw [hTeq] at hnb
    have hwc := hSw_ch w hw
    have hw_not_T' : w ∉ T' := fun h => hwc.1 (hT'_sub h)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnb, Finset.mem_inter.mpr ⟨hwc.2, hw⟩⟩), hw_not_T'⟩
  have hnb_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (charged ∪ pre)).card : Int) := by
    have hsub_ch : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ openNbPlane M.X T ∩ (ch_sw ∪ pre_sw) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      rcases hv.2 with hvCh | hvPre'
      · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hv.1
        have hxT : x ∈ T := by
          cases hb : xp_b with
          | false => simpa [T', hb] using hxT'
          | true =>
            simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
            rcases hxT' with hxe | hxT
            · rw [hxe] at hdxv
              have hmem : v ∈ unitNbs M.X pB ∩ ch_sw :=
                Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩
              rw [hpB_ext] at hmem; cases hmem
            · exact hxT
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩,
           Finset.mem_union_left _ hvCh⟩
      · have hvPre : v ∈ pre_sw := (Finset.mem_sdiff.mp hvPre').1
        exact Finset.mem_inter.mpr ⟨hpre_sw_sub hvPre, Finset.mem_union_right _ hvPre⟩
    rw [openNb_inter_preSwap_m1] at hsub_ch
    exact_mod_cast Finset.card_le_card hsub_ch
  let Pset : Finset Plane := if pA ∈ openNbPlane M.X T' ∧ pA ∉ pre' then {pA} else ∅
  have hP_le : (Pset.card : Int) ≤ if !s.xp && (s.cp || xp_b) then 1 else 0 := by
    by_cases hpnb : pA ∈ openNbPlane M.X T' ∧ pA ∉ pre'
    · have hPe : Pset = {pA} := by simp [Pset, hpnb]
      rw [hPe, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hpnb.1
      have hp_not_pre : pA ∉ pre := fun h => hpnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hp_not_T : pA ∉ T := fun h => hp_not_T' (hT_sub_T' h)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with | false => rfl | true => exact absurd (hxp.mpr h) hp_not_T
      cases hb : xp_b with
      | true => simp [hsxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hb] using hxT'
        have hpnbT : pA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, hp_not_T, x, hxT, hdxp⟩
        have hscpt := (hcp hpnbT).resolve_right hp_not_pre
        simp [hsxp_f, hscpt]
    · simp only [Pset, hpnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
      cases (!s.xp && (s.cp || xp_b)) <;> decide
  have hsub_all : openNbPlane M.X T' ∩ (F'.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ Pset := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
      · rcases Finset.mem_insert.mp hvCh with rfl | hvOld
        · exact Finset.mem_union_right _ (by simp [Pset, hvNb, hvp])
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvOld⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
  have hcard_tot : ((openNbPlane M.X T' ∩ (F'.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) + (Pset.card : Int) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub_all) (Finset.card_union_le _ _)
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp_b then 1 else 0) := by
    cases hb : xp_b with
    | false => simp [T', hb]
    | true => simp [T', hb, Finset.card_insert_of_notMem hpB_not_T]
  have hpaid_eq : (!s'.cq && !s'.cs && qLeft.isSome) = (!xq_am1 && prev_q_alive && (s.cq || s.xp)) := by
    rw [hs'_fields.2.2.2.1, hs'_fields.2.2.2.2, hq_isSome]
    cases hx : xq_am1 <;> cases hpa : prev_q_alive <;> cases hc : s.cq <;> cases hp : s.xp <;>
      simp [unpaid, hx, hpa, hc, hp]
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_qT, hT'_unp, hT'_wB, ?_⟩
  have hres2 : res.2 =
      d0.get s + (if !xq_am1 && prev_q_alive && (s.cq || s.xp) then W_N else 0) +
      (if xp_b then W_S else 0) + (if !s.xp && (s.cp || xp_b) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  change _ ≤ W_S * (T'.card : Int) + W_N * (((openNbPlane M.X T' ∩ (F'.charged ∪ pre')).card : Int) +
    (if !s'.cq && !s'.cs && qLeft.isSome then (1 : Int) else 0))
  rw [hpaid_eq]
  have hWN : W_N ≤ 0 := by decide
  have hnb_all : ((openNbPlane M.X T' ∩ (F'.charged ∪ pre')).card : Int) +
      (if !xq_am1 && prev_q_alive && (s.cq || s.xp) then (1 : Int) else 0) ≤
      ((openNbPlane M.X T ∩ (charged ∪ pre)).card : Int) +
      (if !s.xp && (s.cp || xp_b) then (1 : Int) else 0) +
      (if !xq_am1 && prev_q_alive && (s.cq || s.xp) then (1 : Int) else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_all hWN
  rw [bool_if_mul (!xq_am1 && prev_q_alive && (s.cq || s.xp)) W_N,
      bool_if_mul xp_b W_S,
      bool_if_mul (!s.xp && (s.cp || xp_b)) W_N]
  linarith

/-- Soundness of `stepM1` from a standard `Frontier` (`in_m1_sel = false`). -/
theorem SoundM1Out.stepFromFrontier {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (pB : Plane) (hpB_X : pB ∈ M.X) (hpB_not_proc : pB ∉ F.proc) (hpB_not_ch : pB ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pCur)
    (hpB_ext : unitNbs M.X pB ∩ F.charged = ∅)
    (hs_not_pB : ∀ u, F.sCur = some u → u ≠ pB ∧ dist pB u ≠ 1)
    (hq_not_pB : ∀ q, F.qCur = some q → q ≠ pB ∧ dist pB q ≠ 1)
    (prev_q_alive : Bool) (hprevq : F.qCur.isSome = prev_q_alive)
    (hd : SoundDP13 F d) :
    let ch0 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
    let F' : M1OutFrontier M :=
      { proc := insert pB F.proc
        hproc_sub := Finset.insert_subset hpB_X F.hproc_sub
        charged := insert F.pCur ch0
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (by
          dsimp only [ch0]
          cases hs : F.sCur with
          | none => exact F.hcharged_sub
          | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub)
        pCur := pB
        hp_mem := Finset.mem_insert_self pB F.proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          refine ⟨fun h => hpB_not_proc (h ▸ F.hp_mem), ?_⟩
          dsimp only [ch0]
          cases hs : F.sCur with
          | none => exact hpB_not_ch
          | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hs_not_pB u hs).1.symm, hpB_not_ch⟩
        qLeft := F.qCur
        hq_sub := fun q hq => by
          refine ⟨(F.hq_sub q hq).1, ?_, (hq_not_pB q hq).1⟩
          rw [Finset.mem_insert]; push Not
          refine ⟨fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), ?_⟩
          dsimp only [ch0]
          cases hs : F.sCur with
          | none => exact (F.hq_sub q hq).2.2
          | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩ }
    SoundM1Out F' (stepM1 d prev_q_alive false) := by
  classical
  have hcs := hd.closeS
  have hpB_ext0 : unitNbs M.X pB ∩ (match F.sCur with | some u => insert u F.charged | none => F.charged) = ∅ := by
    cases hs : F.sCur with
    | none => exact hpB_ext
    | some u =>
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_inter, Finset.mem_insert] at hv
      rcases hv.2 with rfl | hvCh
      · exact (hs_not_pB v hs).2 (Finset.mem_filter.mp hv.1).2
      · have : v ∈ unitNbs M.X pB ∩ F.charged := Finset.mem_inter.mpr ⟨hv.1, hvCh⟩
        rw [hpB_ext] at this; cases this
  have hcore := stepM1_core F.proc (match F.sCur with | some u => insert u F.charged | none => F.charged)
    F.hproc_sub
    (by cases hs : F.sCur with | none => exact F.hcharged_sub | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub)
    F.pCur pB F.hp_mem
    (by cases hs : F.sCur with | none => exact F.hp_not_ch | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩)
    hpB_X hpB_not_proc
    (by cases hs : F.sCur with | none => exact hpB_not_ch | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hs_not_pB u hs).1.symm, hpB_not_ch⟩)
    hpB_only_pA ∅ (fun _ h => by cases h) (by simpa using hpB_ext0) F.qCur prev_q_alive false hprevq
    (fun q hq => ⟨(F.hq_sub q hq).1,
      (by cases hs : F.sCur with | none => exact (F.hq_sub q hq).2.2 | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩),
      fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem),
      (hq_not_pB q hq).1, (hq_not_pB q hq).2⟩)
    d.closeS
    (fun s hgt => by
      obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, _, _, hsc⟩ := hcs s hgt
      refine ⟨T, pre, h1, h2, h3, h4, h5, h6, fun q hq => ?_, h7, hsc⟩
      constructor
      · intro hqT; exact absurd (h1 hqT) (F.hq_sub q hq).2.1
      · intro hf; simp at hf)
  simpa [stepM1] using hcore

/-- 2-hop-free `preSwap` variant of `stepFromFrontier` carrying `preSet : Finset Plane`. -/
theorem SoundM1Out.stepFromFrontier_wB {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (pB : Plane) (hpB_X : pB ∈ M.X) (hpB_not_proc : pB ∉ F.proc) (hpB_not_ch : pB ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pCur)
    (Sw : Finset Plane)
    (hSw_ch : ∀ w ∈ Sw, w ∉ insert pB F.proc ∧ w ∈ (match F.sCur with | some u => insert u F.charged | none => F.charged))
    (hpB_ext : unitNbs M.X pB ∩ ((match F.sCur with | some u => insert u F.charged | none => F.charged) \ Sw) = ∅)
    (hs_not_pB : ∀ u, F.sCur = some u → u ≠ pB)
    (hq_not_pB : ∀ q, F.qCur = some q → q ≠ pB ∧ dist pB q ≠ 1)
    (prev_q_alive : Bool) (hprevq : F.qCur.isSome = prev_q_alive)
    (hd : SoundDP13 F d) :
    let ch0 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
    let F' : M1OutFrontier M :=
      { proc := insert pB F.proc
        hproc_sub := Finset.insert_subset hpB_X F.hproc_sub
        charged := insert F.pCur (ch0 \ Sw)
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.sdiff_subset.trans (by
          dsimp only [ch0]
          cases hs : F.sCur with
          | none => exact F.hcharged_sub
          | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub))
        pCur := pB
        hp_mem := Finset.mem_insert_self pB F.proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          refine ⟨fun h => hpB_not_proc (h ▸ F.hp_mem), fun h => ?_⟩
          have h1 := (Finset.mem_sdiff.mp h).1
          dsimp only [ch0] at h1
          cases hs : F.sCur with
          | none => rw [hs] at h1; exact hpB_not_ch h1
          | some u => rw [hs, Finset.mem_insert] at h1; rcases h1 with heq | h1; exact hs_not_pB u hs heq.symm; exact hpB_not_ch h1
        qLeft := F.qCur
        hq_sub := fun q hq => by
          refine ⟨(F.hq_sub q hq).1, ?_, (hq_not_pB q hq).1⟩
          rw [Finset.mem_insert]; push Not
          refine ⟨fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), fun h => ?_⟩
          have h1 := (Finset.mem_sdiff.mp h).1
          dsimp only [ch0] at h1
          cases hs : F.sCur with
          | none => rw [hs] at h1; exact (F.hq_sub q hq).2.2 h1
          | some u => rw [hs, Finset.mem_insert] at h1; rcases h1 with heq | h1; exact F.hqs_ne q u hq hs heq; exact (F.hq_sub q hq).2.2 h1
        preSet := Sw }
    SoundM1Out F' (stepM1 d prev_q_alive false) := by
  classical
  have hcs := hd.closeS
  have hcore := stepM1_core F.proc (match F.sCur with | some u => insert u F.charged | none => F.charged)
    F.hproc_sub
    (by cases hs : F.sCur with | none => exact F.hcharged_sub | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub)
    F.pCur pB F.hp_mem
    (by cases hs : F.sCur with | none => exact F.hp_not_ch | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩)
    hpB_X hpB_not_proc
    (by cases hs : F.sCur with | none => exact hpB_not_ch | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hs_not_pB u hs).symm, hpB_not_ch⟩)
    hpB_only_pA Sw hSw_ch hpB_ext F.qCur prev_q_alive false hprevq
    (fun q hq => ⟨(F.hq_sub q hq).1,
      (by cases hs : F.sCur with | none => exact (F.hq_sub q hq).2.2 | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩),
      fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem),
      (hq_not_pB q hq).1, (hq_not_pB q hq).2⟩)
    d.closeS
    (fun s hgt => by
      obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, _, _, hsc⟩ := hcs s hgt
      refine ⟨T, pre, h1, h2, h3, h4, h5, h6, fun q hq => ?_, h7, hsc⟩
      constructor
      · intro hqT; exact absurd (h1 hqT) (F.hq_sub q hq).2.1
      · intro hf; simp at hf)
  simpa [stepM1] using hcore

/-- Soundness of `stepM1` from an `M1InFrontier` (`in_m1_sel = true`, `prev_q_alive = true`). -/
theorem SoundM1Out.stepFromM1In {M : MinimalCounterexample19_72} {F : M1InFrontier M} {d : DP13}
    (pB : Plane) (hpB_X : pB ∈ M.X) (hpB_not_proc : pB ∉ F.proc) (hpB_not_ch : pB ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pCur)
    (hpB_ext : unitNbs M.X pB ∩ F.charged = ∅)
    (hq_dist_pB : dist pB F.qSel ≠ 1)
    (hd : SoundM1In F d) :
    let F' : M1OutFrontier M :=
      { proc := insert pB F.proc
        hproc_sub := Finset.insert_subset hpB_X F.hproc_sub
        charged := insert F.pCur F.charged
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) F.hcharged_sub
        pCur := pB
        hp_mem := Finset.mem_insert_self pB F.proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpB_not_proc (h ▸ F.hp_mem), hpB_not_ch⟩
        qLeft := some F.qSel
        hq_sub := fun q hq => by
          cases hq
          refine ⟨F.hproc_sub F.hq_mem, ?_, fun h => hpB_not_proc (h ▸ F.hq_mem)⟩
          rw [Finset.mem_insert]; push Not; exact ⟨F.hqp_ne, F.hq_not_ch⟩ }
    SoundM1Out F' (stepM1 d true true) := by
  have hcore := stepM1_core F.proc F.charged F.hproc_sub F.hcharged_sub F.pCur pB F.hp_mem F.hp_not_ch
    hpB_X hpB_not_proc hpB_not_ch hpB_only_pA ∅ (fun _ h => by cases h) (by simpa using hpB_ext) (some F.qSel) true true rfl
    (fun q hq => by cases hq; exact ⟨F.hproc_sub F.hq_mem, F.hq_not_ch, F.hqp_ne, fun h => hpB_not_proc (h ▸ F.hq_mem), hq_dist_pB⟩)
    d
    (fun s hgt => by
      obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, hsc⟩ := hd s hgt
      exact ⟨T, pre, h1, h2, h3, h4, h5, h6, fun q hq => by cases hq; simpa using h7, fun q hq => by cases hq; exact h8, hsc⟩)
  simpa [stepM1] using hcore

/-- 2-hop-free `preSwap` variant of `stepFromM1In` carrying `preSet : Finset Plane`. -/
theorem SoundM1Out.stepFromM1In_wB {M : MinimalCounterexample19_72} {F : M1InFrontier M} {d : DP13}
    (pB : Plane) (hpB_X : pB ∈ M.X) (hpB_not_proc : pB ∉ F.proc) (hpB_not_ch : pB ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pCur)
    (Sw : Finset Plane) (hSw_ch : ∀ w ∈ Sw, w ∉ insert pB F.proc ∧ w ∈ F.charged)
    (hpB_ext : unitNbs M.X pB ∩ (F.charged \ Sw) = ∅)
    (hq_dist_pB : dist pB F.qSel ≠ 1)
    (hd : SoundM1In F d) :
    let F' : M1OutFrontier M :=
      { proc := insert pB F.proc
        hproc_sub := Finset.insert_subset hpB_X F.hproc_sub
        charged := insert F.pCur (F.charged \ Sw)
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.sdiff_subset.trans F.hcharged_sub)
        pCur := pB
        hp_mem := Finset.mem_insert_self pB F.proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpB_not_proc (h ▸ F.hp_mem), fun h => hpB_not_ch (Finset.mem_sdiff.mp h).1⟩
        qLeft := some F.qSel
        hq_sub := fun q hq => by
          cases hq
          refine ⟨F.hproc_sub F.hq_mem, ?_, fun h => hpB_not_proc (h ▸ F.hq_mem)⟩
          rw [Finset.mem_insert]; push Not; exact ⟨F.hqp_ne, fun h => F.hq_not_ch (Finset.mem_sdiff.mp h).1⟩
        preSet := Sw }
    SoundM1Out F' (stepM1 d true true) := by
  have hcore := stepM1_core F.proc F.charged F.hproc_sub F.hcharged_sub F.pCur pB F.hp_mem F.hp_not_ch
    hpB_X hpB_not_proc hpB_not_ch hpB_only_pA Sw hSw_ch hpB_ext (some F.qSel) true true rfl
    (fun q hq => by cases hq; exact ⟨F.hproc_sub F.hq_mem, F.hq_not_ch, F.hqp_ne, fun h => hpB_not_proc (h ▸ F.hq_mem), hq_dist_pB⟩)
    d
    (fun s hgt => by
      obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, hsc⟩ := hd s hgt
      exact ⟨T, pre, h1, h2, h3, h4, h5, h6, fun q hq => by cases hq; simpa using h7, fun q hq => by cases hq; exact h8, hsc⟩)
  simpa [stepM1] using hcore

/-! ## Section 4: Soundness of `closeM1NonTri` & Combined `closeM1NonTri + chargeXp 1` -/

/-- Exact realization lemma for `closeM1NonTri`: any `(s', v)` with `NEG < v` is witnessed by
`(T, pre')` where `wB` is pre-paid inside `pre'` whenever `qLeft ∈ T`. -/
theorem SoundM1Out.closeNonTri_realizes {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (wB : Option Plane)
    (hd : SoundM1Out F d) (s' : State13) (hgt : NEG < (closeM1NonTri d).get s') :
    ∃ T pre' : Finset Plane,
      T ⊆ F.proc ∧
      pre' ⊆ openNbPlane M.X T ∧
      IsIndepPlane T ∧
      (s'.ne = true → T.Nonempty) ∧
      (F.pCur ∈ T ↔ s'.xp = true) ∧
      (F.pCur ∈ openNbPlane M.X T → s'.cp = true ∨ F.pCur ∈ pre') ∧
      (∀ w, wB = some w → ∀ q, F.qLeft = some q → q ∈ T → w ∈ openNbPlane M.X T → w ∈ pre') ∧
      (∀ w ∈ F.preSet, w ∈ openNbPlane M.X (T.erase F.pCur) → w ∈ pre') ∧
      (closeM1NonTri d).get s' ≤
        W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) := by
  classical
  rw [closeM1NonTri, DP13.get_ofFn] at hgt ⊢
  let pCond : M1State → Bool := fun s =>
    let t : State13 := if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false
    !decide (d.get s ≤ NEG) && (t == s')
  let fVal : M1State → Int := fun s => d.get s + (if s.cs then W_N else 0)
  have hfold_eq :
      M1State.all.foldl (fun acc s =>
        let v := d.get s
        if v ≤ NEG then acc
        else
          let sc := v + (if s.cs then W_N else 0)
          let t : State13 := if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false
          if t == s' then max acc sc else acc) NEG =
      M1State.all.foldl (fun acc s => if pCond s then max acc (fVal s) else acc) NEG := by
    congr 1; funext acc s
    by_cases hle : d.get s ≤ NEG
    · simp [pCond, hle]
    · simp only [pCond, fVal, hle, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
  rw [hfold_eq] at hgt ⊢
  obtain ⟨s, _, hp_t, hs_eq⟩ := exists_of_foldl_cond_max M1State.all pCond fVal NEG hgt
  rw [← hs_eq] at hgt ⊢
  dsimp only [pCond] at hp_t
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_t
  have hv_gt : NEG < d.get s := lt_of_not_ge hp_t.1
  have hs'_eq : (if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false) = s' :=
    eq_of_beq hp_t.2
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hunp, hwBPre, hsc⟩ := hd s hv_gt
  let pre' : Finset Plane :=
    if s.cs then match wB with | some w => if w ∈ openNbPlane M.X T then insert w pre else pre | none => pre
    else pre
  have hpre'_sub : pre' ⊆ openNbPlane M.X T := by
    cases hcs : s.cs with
    | false => simpa [pre', hcs] using hpre
    | true =>
      simp only [pre', hcs, ↓reduceIte]
      cases hw : wB with
      | none => exact hpre
      | some w =>
        by_cases hwnb : w ∈ openNbPlane M.X T
        · simp only [hwnb, ↓reduceIte]; exact Finset.insert_subset hwnb hpre
        · simp only [hwnb, ↓reduceIte]; exact hpre
  have hpre_sub_pre' : pre ⊆ pre' := by
    cases hcs : s.cs with
    | false => simp [pre', hcs]
    | true =>
      simp only [pre', hcs, ↓reduceIte]
      cases hw : wB with
      | none => exact subset_rfl
      | some w => by_cases hwnb : w ∈ openNbPlane M.X T <;> simp [hwnb, Finset.subset_insert]
  have hs'_bits : s'.ne = s.ne ∧ s'.xp = s.xp ∧ s'.cp = s.cp := by
    rw [← hs'_eq]; cases s <;> simp [State13.ne, State13.xp, State13.cp, M1State.ne, M1State.xp, M1State.cp]
  have hw_pre : ∀ w, wB = some w → ∀ q, F.qLeft = some q → q ∈ T → w ∈ openNbPlane M.X T → w ∈ pre' := by
    intro w hw q hq hqmem hwnb
    have hcs_t : s.cs = true := (hqT q hq).mp hqmem
    simp [pre', hcs_t, hw, hwnb]
  have hnb_w : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)).card : Int) + (if s.cs then 1 else 0) := by
    let optW : Finset Plane := wB.elim ∅ (fun w => {w})
    let Wset : Finset Plane := if s.cs then optW else ∅
    have hsub_w : openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre') ⊆
        (openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)) ∪ Wset := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh⟩)
      · cases hcs : s.cs with
        | false =>
          simp only [pre', hcs, Bool.false_eq_true, ↓reduceIte] at hvPre'
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
        | true =>
          simp only [pre', hcs, ↓reduceIte] at hvPre'
          cases hw : wB with
          | none =>
            rw [hw] at hvPre'
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
          | some w =>
            rw [hw] at hvPre'
            by_cases hwnb : w ∈ openNbPlane M.X T
            · simp only [hwnb, ↓reduceIte, Finset.mem_insert] at hvPre'
              rcases hvPre' with hve | hvPre
              · exact Finset.mem_union_right _ (by simp [Wset, optW, hcs, hw, hve])
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre⟩)
            · simp only [hwnb, ↓reduceIte] at hvPre'
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
    have hc1 := Finset.card_le_card hsub_w
    have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)) Wset
    have hWc : (Wset.card : Int) ≤ if s.cs then 1 else 0 := by
      cases hcs : s.cs with
      | false => simp [Wset, hcs]
      | true => cases hw : wB <;> simp [Wset, optW, hcs, hw]
    have hci : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)).card : Int) + (Wset.card : Int) := by
      exact_mod_cast le_trans hc1 hc2
    linarith
  have hnb_q := F.card_insOpt_le hqT hunp
  refine ⟨T, pre', hsub, hpre'_sub, hind, fun h => hne (hs'_bits.1 ▸ h),
    by rw [hs'_bits.2.1]; exact hxp,
    fun h => (hcp h).imp (by rw [hs'_bits.2.2]; exact id) (fun hp => hpre_sub_pre' hp),
    hw_pre, fun w hw hnb => hpre_sub_pre' (hwBPre w hw hnb), ?_⟩
  dsimp only [fVal]
  have hWN : W_N ≤ 0 := by decide
  have hnb_le : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) + (if s.cs then 1 else 0) := by
    linarith
  rw [bool_if_mul s.cs W_N]
  linarith [mul_le_mul_of_nonpos_left hnb_le hWN]

/-- Exact realization lemma for `(closeM1NonTri d).chargeXp 1`, preserving `F.preSet`. -/
theorem SoundM1Out.closeNonTri_chargeXp_realizes {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (wB : Plane) (hwB_only : ∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet)
    (hd : SoundM1Out F d) (s : State13) (hgt : NEG < ((closeM1NonTri d).chargeXp 1).get s) :
    ∃ T pre' : Finset Plane,
      T ⊆ F.proc ∧
      pre' ⊆ openNbPlane M.X T ∧
      IsIndepPlane T ∧
      (s.ne = true → T.Nonempty) ∧
      (F.pCur ∈ T ↔ s.xp = true) ∧
      (F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre') ∧
      (∀ w ∈ F.preSet, w ∈ openNbPlane M.X (T.erase F.pCur) → w ∈ pre') ∧
      ((closeM1NonTri d).chargeXp 1).get s ≤
        W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre')).card : Int) := by
  classical
  have hcx : ((closeM1NonTri d).chargeXp 1).get s =
      (let v := (closeM1NonTri d).get s; if v ≤ NEG then NEG else if s.xp then v + W_N else v) := by
    simp [DP13.chargeXp, DP13.get_ofFn]
  rw [hcx] at hgt ⊢
  have hv_gt : NEG < (closeM1NonTri d).get s := by
    by_contra hle; push Not at hle; simp [hle] at hgt
  simp only [not_le.mpr hv_gt, ↓reduceIte] at hgt ⊢
  obtain ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp, hw_pre, hwBPre, hsc⟩ :=
    SoundM1Out.closeNonTri_realizes (some wB) hd s hv_gt
  refine ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp, hwBPre, ?_⟩
  have hnb_le : ((openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) + (if s.xp then 1 else 0) := by
    cases hxp_b : s.xp with
    | true =>
      have hsub_i : openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre') ⊆
          insert wB (openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
        rcases hv.2 with (rfl | h1) | h2
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h2⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub_i) (Finset.card_insert_le _ _)
    | false =>
      have hp_not_T : F.pCur ∉ T := fun h => by have := hxp.mp h; simp [hxp_b] at this
      have hsub_i : openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre') ⊆
          openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre') := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
        rcases hv.2 with (rfl | h1) | h2
        · obtain ⟨_, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hv.1
          rcases hwB_only x (hsub hxT) hdxv with rfl | hqx | hwpre
          · exact absurd hxT hp_not_T
          · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ (hw_pre v rfl x hqx hxT hv.1)⟩
          · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ (hwBPre v hwpre (by rw [Finset.erase_eq_of_notMem hp_not_T]; exact hv.1))⟩
        · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩
        · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h2⟩
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact_mod_cast Finset.card_le_card hsub_i
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hnb_le hWN
  cases hxp_b : s.xp <;> simp [hxp_b] at hsc hm ⊢ <;> linarith

/-- Combined `closeM1NonTri` + `chargeXp 1` soundness: directly adds `w_b` into `F'.charged`! -/
theorem SoundM1Out.closeNonTri_chargeXp {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (wB : Plane) (hwB_X : wB ∈ M.X) (hwB_not_proc : wB ∉ F.proc)
    (hwB_only : ∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet)
    (hd : SoundM1Out F d) :
    SoundDP13
      { proc := F.proc
        hproc_sub := F.hproc_sub
        charged := insert wB (insOpt F.qLeft F.charged)
        hcharged_sub := Finset.insert_subset hwB_X (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
        pCur := F.pCur
        hp_mem := F.hp_mem
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hwB_not_proc (h ▸ F.hp_mem),
            notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)⟩
        qCur := none
        sCur := none
        hq_sub := fun _ h => by cases h
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      ((closeM1NonTri d).chargeXp 1) := by
  intro s hgt
  obtain ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp, _, hsc⟩ :=
    SoundM1Out.closeNonTri_chargeXp_realizes wB hwB_only hd s hgt
  exact ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), hsc⟩

/-! ## Section 5: `closeRightM1Score` (`ra = "tri4"`) & Contradiction -/

/-- Exact mirror of `close_right_pool_v7` for `from_m1 = true, ra = "tri4"` (`p_{b+1}[4, ext=2]`,
with triangle vertex `q_b` covered by `xp_b || xq_am1 || x_ext`). -/
def closeRightM1Score (d : DP14) : Int :=
  DP14.stateBoolPairs.foldl (fun acc sb =>
    let s := sb.1; let x_ext := sb.2
    let v := d.get s
    let val : Int :=
      if v ≤ NEG || (s.xp && x_ext) || !(s.ne || x_ext) then NEG
      else
        v + (if x_ext then W_S + 2 * W_N else 0) +
        (if !s.xp && (s.cp || x_ext) then W_N else 0) +
        (if !x_ext && s.xp then W_N else 0) +
        (if s.xp || s.cs || x_ext then W_N else 0)
    max acc val) NEG

/-- **Post-`M1` Right-Closure Contradiction (`ra = "tri4"`):**
If `d` is `SoundM1Out` on `F`, `pNext = p_{b+1}` has `≤ 2` external neighbors `E_ext`,
`qB` is the triangle apex of `(p_b, p_{b+1})` (whose neighbors in `F.proc` are `⊆ {p_b} ∪ qLeft`),
and `0 ≤ closeRightM1Score d`, then **`False`**! -/
theorem SoundM1Out.closeRightM1_contradiction {M : MinimalCounterexample19_72}
    {F : M1OutFrontier M} {d : DP14}
    (pNext qB : Plane) (E_ext : Finset Plane)
    (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (hqB_not_proc : qB ∉ F.proc) (hqB_ne_pN : qB ≠ pNext)
    (hqB_only : ∀ x ∈ F.proc, dist x qB = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hE_card : E_ext.card ≤ 2)
    (hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur (insert qB E_ext))
    (hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert pNext (insert qB (insOpt F.qLeft F.charged))))
    (hd : SoundM1Out F d)
    (hge : 0 ≤ closeRightM1Score d) : False := by
  classical
  unfold closeRightM1Score at hge
  set evalSB : M1State × Bool → Int := fun sb =>
    let s := sb.1; let x_ext := sb.2
    let v := d.get s
    if v ≤ NEG || (s.xp && x_ext) || !(s.ne || x_ext) then NEG
    else
      v + (if x_ext then W_S + 2 * W_N else 0) +
      (if !s.xp && (s.cp || x_ext) then W_N else 0) +
      (if !x_ext && s.xp then W_N else 0) +
      (if s.xp || s.cs || x_ext then W_N else 0)
  have hlt : NEG < DP14.stateBoolPairs.foldl (fun a sb => max a (evalSB sb)) NEG :=
    lt_of_lt_of_le (by decide : NEG < 0) hge
  obtain ⟨⟨s, x_ext⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP14.stateBoolPairs evalSB NEG hlt
  have hs_ge : 0 ≤ evalSB (s, x_ext) := hsb_eq ▸ hge
  dsimp only [evalSB] at hs_ge
  have hguard : ((d.get s ≤ NEG || (s.xp && x_ext)) || !(s.ne || x_ext)) = false := by
    by_contra hg
    have ht : ((d.get s ≤ NEG || (s.xp && x_ext)) || !(s.ne || x_ext)) = true :=
      Bool.eq_true_of_not_eq_false hg
    simp only [ht, ↓reduceIte] at hs_ge
    simp [NEG] at hs_ge
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hs_ge
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hguard
  obtain ⟨⟨hv_not_le, hno_adj⟩, hne_or⟩ := hguard
  have hv_gt : NEG < d.get s := lt_of_not_ge hv_not_le
  obtain ⟨T, pre, hsub, hpre, hind, hneT, hxp, hcp, hqT, hunp, hFpreSet, hsc⟩ := hd s hv_gt
  have hpN_not_T : pNext ∉ T := fun h => hpN_not_proc (hsub h)
  let T' : Finset Plane := if x_ext then insert pNext T else T
  have hT_sub_T' : T ⊆ T' := by cases hx : x_ext <;> simp [T', hx, Finset.subset_insert]
  have hT'_sub : T' ⊆ M.X := by
    cases hx : x_ext with
    | false => simpa [T', hx] using hsub.trans F.hproc_sub
    | true => simpa [T', hx] using Finset.insert_subset hpN_X (hsub.trans F.hproc_sub)
  have hT'_ne : T'.Nonempty := by
    cases hx : x_ext with
    | true => simp [T', hx]
    | false => rw [hx, Bool.or_false] at hne_or; simpa [T', hx] using hneT hne_or
  have hT'_ind : IsIndepPlane T' := by
    cases hx : x_ext with
    | false => simpa [T', hx] using hind
    | true =>
      have hsxp_f : s.xp = false := by rw [hx, Bool.and_true] at hno_adj; exact hno_adj
      have hp_not_T : F.pCur ∉ T := fun h => by have := hxp.mp h; simp [hsxp_f] at this
      intro x hx1 y hy1 hxy hd1
      simp only [T', hx, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx1 hy1
      rcases hx1 with rfl | hxT <;> rcases hy1 with rfl | hyT
      · exact hxy rfl
      · exact hp_not_T ((hpN_only_p y (hsub hyT) (by rw [dist_comm]; exact hd1)) ▸ hyT)
      · exact hp_not_T ((hpN_only_p x (hsub hxT) hd1) ▸ hxT)
      · exact hind hxT hyT hxy hd1
  have hmin := M.hmin_openNb T' hT'_sub hT'_ne hT'_ind
  let C0 : Finset Plane := openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)
  let Sext : Finset Plane := if x_ext then E_ext else ∅
  let Sp : Finset Plane := if !s.xp && (s.cp || x_ext) then {F.pCur} else ∅
  let SpN : Finset Plane := if !x_ext && s.xp then {pNext} else ∅
  let SqB : Finset Plane := if s.xp || s.cs || x_ext then {qB} else ∅
  have hcov_all : openNbPlane M.X T' ⊆ C0 ∪ (Sext ∪ (Sp ∪ (SpN ∪ SqB))) := by
    intro v hv
    obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hv
    have hv_not_T : v ∉ T := fun h => hv_not_T' (hT_sub_T' h)
    have hcases : (x_ext = true ∧ x = pNext) ∨ x ∈ T := by
      cases hx : x_ext with
      | false => right; simpa [T', hx] using hxT'
      | true =>
        simp only [T', hx, ↓reduceIte, Finset.mem_insert] at hxT'
        rcases hxT' with rfl | hxT
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr hxT
    rcases hcases with ⟨hx_t, hx_eq⟩ | hxT
    · rw [hx_eq] at hdxv
      have hv_in := hcov_pN (Finset.mem_filter.mpr ⟨hvX, hdxv⟩)
      simp only [Finset.mem_insert] at hv_in
      rcases hv_in with rfl | rfl | hvE
      · have hsxp_f : s.xp = false := by rw [hx_t, Bool.and_true] at hno_adj; exact hno_adj
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sp, hsxp_f, hx_t])))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (by simp [SqB, hx_t]))))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sext, hx_t, hvE]))
    · have hvnbT : v ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hvX, hv_not_T, x, hxT, hdxv⟩
      have hv_in := hcov_proc x (hsub hxT) (Finset.mem_filter.mpr ⟨hvX, hdxv⟩)
      simp only [Finset.mem_insert] at hv_in
      rcases hv_in with rfl | rfl | rfl | hvCh
      · have hsxp_f : s.xp = false := by
          cases h : s.xp with | false => rfl | true => exact absurd (hxp.mpr h) hv_not_T
        rcases hcp hvnbT with hscpt | hvpre
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sp, hsxp_f, hscpt])))
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvnbT, Finset.mem_union_right _ hvpre⟩)
      · have hx_f : x_ext = false := by
          cases hx : x_ext with | false => rfl | true => exact absurd (by simp [T', hx]) hv_not_T'
        have hxeq := hpN_only_p x (hsub hxT) hdxv
        have hsxp_t : s.xp = true := hxp.mp (hxeq ▸ hxT)
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (by simp [SpN, hx_f, hsxp_t]))))
      · rcases hqB_only x (hsub hxT) hdxv with rfl | hqx
        · have hsxp_t : s.xp = true := hxp.mp hxT
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (by simp [SqB, hsxp_t]))))
        · have hcs_t : s.cs = true := (hqT x hqx).mp hxT
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (by simp [SqB, hcs_t]))))
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvnbT, Finset.mem_union_left _ hvCh⟩)
  have hC0_le := F.card_insOpt_le hqT hunp
  have hc_nb : ((openNbPlane M.X T').card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) +
      (if x_ext then (2 : Int) else 0) +
      (if !s.xp && (s.cp || x_ext) then 1 else 0) +
      (if !x_ext && s.xp then 1 else 0) +
      (if s.xp || s.cs || x_ext then 1 else 0) := by
    have c0 := Finset.card_le_card hcov_all
    have c1 := Finset.card_union_le C0 (Sext ∪ (Sp ∪ (SpN ∪ SqB)))
    have c2 := Finset.card_union_le Sext (Sp ∪ (SpN ∪ SqB))
    have c3 := Finset.card_union_le Sp (SpN ∪ SqB)
    have c4 := Finset.card_union_le SpN SqB
    have hSe : (Sext.card : Int) ≤ if x_ext then 2 else 0 := by
      cases hx : x_ext <;> simp [Sext, hx]; exact_mod_cast hE_card
    have hSp : (Sp.card : Int) = if !s.xp && (s.cp || x_ext) then 1 else 0 := by
      cases hb : (!s.xp && (s.cp || x_ext)) <;> simp [Sp, hb]
    have hSpN : (SpN.card : Int) = if !x_ext && s.xp then 1 else 0 := by
      cases hb : (!x_ext && s.xp) <;> simp [SpN, hb]
    have hSqB : (SqB.card : Int) = if s.xp || s.cs || x_ext then 1 else 0 := by
      cases hb : (s.xp || s.cs || x_ext) <;> simp [SqB, hb]
    have hci : ((openNbPlane M.X T').card : Int) ≤
        (C0.card : Int) + (Sext.card : Int) + (Sp.card : Int) + (SpN.card : Int) + (SqB.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T').card ≤ C0.card + Sext.card + Sp.card + SpN.card + SqB.card)
    linarith
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if x_ext then 1 else 0) := by
    cases hx : x_ext with
    | false => simp [T', hx]
    | true => simp [T', hx, Finset.card_insert_of_notMem hpN_not_T]
  have hminZ : W_S * (T'.card : Int) + W_N * ((openNbPlane M.X T').card : Int) < 0 := by
    dsimp only [W_S, W_N]
    have : (53 : Int) * (T'.card : Int) < 19 * ((openNbPlane M.X T').card : Int) := by exact_mod_cast hmin
    linarith
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hc_nb hWN
  have h1 : (if x_ext then W_S + 2 * W_N else 0) =
      W_S * (if x_ext then (1 : Int) else 0) + W_N * (if x_ext then (2 : Int) else 0) := by
    cases x_ext <;> simp [mul_comm]
  rw [h1,
      bool_if_mul (!s.xp && (s.cp || x_ext)) W_N,
      bool_if_mul (!x_ext && s.xp) W_N,
      bool_if_mul (s.xp || s.cs || x_ext) W_N] at hs_ge
  linarith

/-! ## Section 6: Entering `A5` (`t0 = true`) Directly from `M1OutFrontier` -/

/-- Single transition of `from_m1 && et0` entering `A5` (`p_b → p_1[5, ext=1]` with apex `q_b`
covered by `xp_b || xq_am1 || xp_1`). -/
def stepA5FromM1Edge (s : M1State) (v : Int) (xp1 : Bool) : State13 × Int :=
  if v ≤ NEG || (s.xp && xp1) then (.empty, NEG)
  else
    let sc : Int := v + (if xp1 then W_S + W_N else 0) + (if !s.xp && (s.cp || xp1) then W_N else 0)
    let new_cq : Bool := s.xp || s.cs || xp1
    let new_ne : Bool := s.ne || xp1
    let s' : State13 :=
      if !new_ne then .empty
      else if xp1 then .on new_cq false
      else .off s.xp new_cq false
    (s', sc)

def stepA5FromM1 (d : DP14) : DP13 :=
  DP13.ofFn fun s' =>
    DP14.stateBoolPairs.foldl (fun acc sb =>
      let (t, sc) := stepA5FromM1Edge sb.1 (d.get sb.1) sb.2
      max acc (if t == s' then sc else NEG)) NEG

/-- Soundness of `stepA5FromM1` advancing from `M1OutFrontier` into standard `Frontier` at `(p_1, some q_b)`. -/
theorem SoundDP13.stepA5FromM1 {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (p1 qB : Plane)
    (hp1_X : p1 ∈ M.X) (hp1_not_proc : p1 ∉ F.proc) (hp1_not_ch : p1 ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ p1)
    (hp1_only_pB : ∀ x ∈ F.proc, dist x p1 = 1 → x = F.pCur)
    (hp1_ext : (unitNbs M.X p1 ∩ insOpt F.qLeft F.charged).card ≤ 1)
    (hqB_X : qB ∈ M.X) (hqB_not_proc : qB ∉ F.proc) (hqB_ne_p1 : qB ≠ p1)
    (hqB_not_ch : qB ∉ F.charged) (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qB)
    (hqB_only : ∀ x ∈ F.proc, dist x qB = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hd : SoundM1Out F d)
    (preOut : Finset Plane)
    (hpreOut : ∀ w ∈ preOut, w ∈ F.preSet ∧ w ∉ insert p1 F.proc ∧ dist F.pCur w ≠ 1) :
    SoundDP13
      { proc := insert p1 F.proc
        hproc_sub := Finset.insert_subset hp1_X F.hproc_sub
        charged := insert F.pCur (insOpt F.qLeft F.charged)
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem)
          (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
        pCur := p1
        hp_mem := Finset.mem_insert_self p1 F.proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hp1_not_proc (h ▸ F.hp_mem), notMem_insOpt hp1_not_ch hp1_ne_qL⟩
        qCur := some qB
        sCur := none
        hq_sub := fun q hq => by
          cases hq
          refine ⟨hqB_X, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hqB_ne_p1, hqB_not_proc⟩
          · rw [Finset.mem_insert]; push Not
            exact ⟨fun h => hqB_not_proc (h ▸ F.hp_mem), notMem_insOpt hqB_not_ch hqB_ne_qL⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h
        preSet := preOut }
      (DPM1.stepA5FromM1 d) := by
  classical
  intro s' hgt
  rw [DPM1.stepA5FromM1, DP13.get_ofFn] at hgt ⊢
  set evalSB : M1State × Bool → Int := fun sb =>
    let (t, sc) := stepA5FromM1Edge sb.1 (d.get sb.1) sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp1⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP14.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt ⊢
  dsimp only [evalSB] at hgt ⊢
  set res := stepA5FromM1Edge s (d.get s) xp1 with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf : (res.1 == s') = false := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : (d.get s ≤ NEG || (s.xp && xp1)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, stepA5FromM1Edge, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
  have hv_gt : NEG < d.get s := lt_of_not_ge hguard.1
  have hno_adj : (s.xp && xp1) = false := hguard.2
  obtain ⟨T, pre, hsub, hpre, hind, hneT, hxp, hcp, hqT, hunp, hFpreSet, hsc⟩ := hd s hv_gt
  have hp1_not_T : p1 ∉ T := fun h => hp1_not_proc (hsub h)
  have hres_eq :
      res =
        (let sc : Int := d.get s + (if xp1 then W_S + W_N else 0) + (if !s.xp && (s.cp || xp1) then W_N else 0)
         let new_cq : Bool := s.xp || s.cs || xp1
         let new_ne : Bool := s.ne || xp1
         let t' : State13 := if !new_ne then .empty else if xp1 then .on new_cq false else .off s.xp new_cq false
         (t', sc)) := by
    have hgf : (decide (d.get s ≤ NEG) || (s.xp && xp1)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact hguard
    simp only [hres_def, stepA5FromM1Edge, hgf, Bool.false_eq_true, ↓reduceIte]
  let T' : Finset Plane := if xp1 then insert p1 T else T
  let pre' : Finset Plane := pre \ T'
  have hT_sub_T' : T ⊆ T' := by cases hx : xp1 <;> simp [T', hx, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hT'_sub : T' ⊆ insert p1 F.proc := by
    cases xp1 with
    | false => exact hsub.trans (Finset.subset_insert p1 F.proc)
    | true => exact Finset.insert_subset_insert p1 hsub
  have hT'_ind : IsIndepPlane T' := by
    cases hx : xp1 with
    | false => simpa [T', hx] using hind
    | true =>
      have hsxp_f : s.xp = false := by rw [hx, Bool.and_true] at hno_adj; exact hno_adj
      have hp_not_T : F.pCur ∉ T := fun h => by have := hxp.mp h; simp [hsxp_f] at this
      intro x hx1 y hy1 hxy hd1
      simp only [T', hx, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx1 hy1
      rcases hx1 with rfl | hxT <;> rcases hy1 with rfl | hyT
      · exact hxy rfl
      · exact hp_not_T ((hp1_only_pB y (hsub hyT) (by rw [dist_comm]; exact hd1)) ▸ hyT)
      · exact hp_not_T ((hp1_only_pB x (hsub hxT) hd1) ▸ hxT)
      · exact hind hxT hyT hxy hd1
  have hs'_fields :
      (s'.ne = (s.ne || xp1)) ∧
      (s'.xp = xp1) ∧
      (s'.cp = if xp1 then false else if s.ne then s.xp else false) ∧
      (s'.cq = if !(s.ne || xp1) then false else (s.xp || s.cs || xp1)) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases hne_b : s.ne <;> cases hx : xp1 <;> simp [State13.ne, State13.xp, State13.cp, State13.cq]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro hne'; rw [hs'_fields.1] at hne'
    cases hx : xp1 with
    | true => simp [T', hx]
    | false => rw [hx, Bool.or_false] at hne'; simpa [T', hx] using hneT hne'
  have hT'_xp : p1 ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]; cases hx : xp1 <;> simp [T', hx, hp1_not_T]
  have hT'_cp : p1 ∈ openNbPlane M.X T' → s'.cp = true ∨ p1 ∈ pre' := by
    intro hmem; left
    obtain ⟨_, hp1_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hmem
    have hxf : xp1 = false := by
      cases hx : xp1 with | false => rfl | true => exact absurd (by simp [T', hx]) hp1_not_T'
    have hxT : x ∈ T := by simpa [T', hxf] using hxT'
    have hsxp_t : s.xp = true := hxp.mp ((hp1_only_pB x (hsub hxT) hd1) ▸ hxT)
    have hsne_t : s.ne = true := by cases s <;> simp_all [M1State.xp, M1State.ne]
    rw [hs'_fields.2.2.1, hxf, hsne_t, hsxp_t]; rfl
  have hT'_cq : ∀ q, some qB = some q → q ∈ openNbPlane M.X T' → s'.cq = true ∨ q ∈ pre' := by
    intro q hq hmem; cases hq; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hmem
    cases hx : xp1 with
    | true => rw [hs'_fields.2.2.2, hx]; simp
    | false =>
      have hxT : x ∈ T := by simpa [T', hx] using hxT'
      rcases hqB_only x (hsub hxT) hd1 with rfl | hqx
      · have hsxp_t : s.xp = true := hxp.mp hxT
        have hsne_t : s.ne = true := by cases s <;> simp_all [M1State.xp, M1State.ne]
        rw [hs'_fields.2.2.2, hsne_t, hsxp_t]; simp
      · have hcs_t : s.cs = true := (hqT x hqx).mp hxT
        have hsne_t : s.ne = true := by cases s <;> simp_all [M1State.cs, M1State.ne]
        rw [hs'_fields.2.2.2, hsne_t, hcs_t]; simp
  let C0 : Finset Plane := openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)
  let Ep1 : Finset Plane := if xp1 then unitNbs M.X p1 ∩ insOpt F.qLeft F.charged else ∅
  let Sp : Finset Plane := if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then {F.pCur} else ∅
  have hsub_ch : openNbPlane M.X T' ∩ (insert F.pCur (insOpt F.qLeft F.charged) ∪ pre') ⊆
      C0 ∪ (Ep1 ∪ Sp) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvp).1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
      · rcases Finset.mem_insert.mp hvCh with rfl | hvIns
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Sp, hvNb, hvp]))
        · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
          have hcases : (xp1 = true ∧ x = p1) ∨ x ∈ T := by
            cases hx : xp1 with
            | false => right; simpa [T', hx] using hxT'
            | true =>
              simp only [T', hx, ↓reduceIte, Finset.mem_insert] at hxT'
              rcases hxT' with rfl | hxT
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr hxT
          rcases hcases with ⟨hx_t, hx_eq⟩ | hxT
          · subst hx_eq
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
              simp only [Ep1, hx_t, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
              exact ⟨⟨hvX, hdxv⟩, hvIns⟩))
          · have hvnbT : v ∈ openNbPlane M.X T :=
              Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvnbT, Finset.mem_union_left _ hvIns⟩)
    · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvPre').1
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
  have hSp_le : (Sp.card : Int) ≤ if !s.xp && (s.cp || xp1) then 1 else 0 := by
    by_cases hpnb : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre'
    · have hSp_eq : Sp = {F.pCur} := by simp [Sp, hpnb]
      rw [hSp_eq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hpnb.1
      have hp_not_pre : F.pCur ∉ pre := fun h => hpnb.2 (Finset.mem_sdiff.mpr ⟨h, hp_not_T'⟩)
      have hp_not_T : F.pCur ∉ T := fun h => hp_not_T' (hT_sub_T' h)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with | false => rfl | true => exact absurd (hxp.mpr h) hp_not_T
      cases hx : xp1 with
      | true => simp [hsxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hx] using hxT'
        have hpnbT : F.pCur ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, hp_not_T, x, hxT, hdxp⟩
        have hscpt := (hcp hpnbT).resolve_right hp_not_pre
        simp [hsxp_f, hscpt]
    · simp only [Sp, hpnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
      cases (!s.xp && (s.cp || xp1)) <;> decide
  have hEp1_le : (Ep1.card : Int) ≤ if xp1 then 1 else 0 := by
    cases hx : xp1 with
    | false => simp [Ep1, hx]
    | true => simp only [Ep1, hx, ↓reduceIte]; exact_mod_cast hp1_ext
  have hC0_le := F.card_insOpt_le hqT hunp
  have hcard_tot : ((openNbPlane M.X T' ∩ (insert F.pCur (insOpt F.qLeft F.charged) ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) +
      (if xp1 then 1 else 0) + (if !s.xp && (s.cp || xp1) then 1 else 0) := by
    have c1 := Finset.card_le_card hsub_ch
    have c2 := Finset.card_union_le C0 (Ep1 ∪ Sp)
    have c3 := Finset.card_union_le Ep1 Sp
    have hci : ((openNbPlane M.X T' ∩ (insert F.pCur (insOpt F.qLeft F.charged) ∪ pre')).card : Int) ≤
        (C0.card : Int) + (Ep1.card : Int) + (Sp.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (insert F.pCur (insOpt F.qLeft F.charged) ∪ pre')).card ≤
        C0.card + Ep1.card + Sp.card)
    linarith
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp1 then 1 else 0) := by
    cases hx : xp1 with
    | false => simp [T', hx]
    | true => simp [T', hx, Finset.card_insert_of_notMem hp1_not_T]
  have hT'_erase : T'.erase p1 = T := by
    cases hx : xp1 <;> simp [T', hx, hp1_not_T]
  have hpreOut_ok : ∀ w ∈ preOut, w ∈ openNbPlane M.X (T'.erase p1) → w ∈ pre' := by
    intro w hw hnb
    rw [hT'_erase] at hnb
    have hnb_er : w ∈ openNbPlane M.X (T.erase F.pCur) := by
      obtain ⟨hwX, hwT, x, hxT, hdxw⟩ := Finset.mem_filter.mp hnb
      have hx_ne : x ≠ F.pCur := fun h => (hpreOut w hw).2.2 (h ▸ hdxw)
      exact Finset.mem_filter.mpr ⟨hwX, fun h => hwT (Finset.erase_subset _ _ h), x,
        Finset.mem_erase.mpr ⟨hx_ne, hxT⟩, hdxw⟩
    exact Finset.mem_sdiff.mpr ⟨hFpreSet w (hpreOut w hw).1 hnb_er, fun hT' => (hpreOut w hw).2.1 (hT'_sub hT')⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, fun _ h => (by cases h), hpreOut_ok, ?_⟩
  have hres2 : res.2 = d.get s + (if xp1 then W_S + W_N else 0) + (if !s.xp && (s.cp || xp1) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [Frontier.penScorePre]
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hcard_tot hWN
  have h1 : (if xp1 then W_S + W_N else 0) =
      W_S * (if xp1 then (1 : Int) else 0) + W_N * (if xp1 then (1 : Int) else 0) := by
    cases xp1 <;> simp
  rw [h1, bool_if_mul (!s.xp && (s.cp || xp1)) W_N]
  linarith

end Erdos1066.Lower19_72.DPM1
