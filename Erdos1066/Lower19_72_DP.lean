module

public import Erdos1066.Lower19_72_OuterModel

@[expose] public section

/-!
# 5-Bit Frontier (`13`-State) Pareto DP Engine & Soundness Theorem for `19 / 72`

Pure-kernel executable 5-bit frontier DP (`W_S = 53`, `W_N = -19`) and exact soundness theorems
against `MinimalCounterexample19_72.hmin_openNb` (ZERO `sorry`, ZERO `native_decide`, standard
kernel axioms only).

## Frontier State Encoding (`13` Normalized States)

A normalized 5-bit frontier state `(xp, cp, cq, cs, ne)` satisfies:
- `ne = false ⇒ xp = false ∧ cp = false ∧ cq = false ∧ cs = false` (`T = ∅`),
- `xp = true ⇒ cp = false ∧ ne = true` (`p_cur ∈ T` cannot be in `openNb(T)` and forces `T ≠ ∅`).

Hence there are **exactly 13 reachable states**:
- `sEmpty` (`0`): `(0, 0, 0, 0, 0)` — empty independent set `T = ∅`
- `s0 cp cq cs` (`1..8`): `(0, cp, cq, cs, 1)` — `p_cur ∉ T`, `T ≠ ∅`, coverage `(cp, cq, cs)`
- `s1 cq cs` (`9..12`): `(1, 0, cq, cs, 1)` — `p_cur ∈ T`, `T ≠ ∅`, coverage `(cq, cs)`

## Key Theorems
1. `SoundDP13`: Every finite-valued coordinate `s` of `dp : DP13` is witnessed by an independent set
   `T ⊆ Processed ⊆ M.X` realizing the frontier bits `(xp, cp, cq, cs, ne)` whose penalized open
   neighborhood obeys `dp.get s ≤ 53 * |T| - 19 * |(openNbPlane M.X T) \ OpenFront|`.
2. `SoundDP13.mono` (Pareto dominance): if `dp₁ ≤ dp₂` pointwise and `SoundDP13 ... dp₂`, then
   `SoundDP13 ... dp₁` (2-line soundness of arbitrary Pareto lower-envelope pruning!).
3. `SoundDP13.closeS`, `SoundDP13.chargeXp`, `SoundDP13.stepPlain`, `SoundDP13.stepCol`,
   `SoundDP13.closeRight_contradiction`: exact single-step transition soundness and final
   `0 ≤ closeRightScore ⇒ False` contradiction against `M.hmin_openNb`!
-/

namespace Erdos1066.Lower19_72.DP

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel

/-- Exact `19/72` deletion weights: `W_S = 72 - 19 = 53`, `W_N = -19`. -/
abbrev W_S : Int := 53
abbrev W_N : Int := -19
/-- Sentinel `-∞` value for unreachable frontier states. -/
abbrev NEG : Int := -1000000

/-- Exact 13 normalized frontier states of the 5-bit DP `(xp, cp, cq, cs, ne)`. -/
inductive State13 : Type
  | empty                                 -- (0, 0, 0, 0, 0)
  | off (cp cq cs : Bool)                 -- (0, cp, cq, cs, 1)
  | on  (cq cs : Bool)                    -- (1, 0, cq, cs, 1)
  deriving DecidableEq, Repr

namespace State13

def xp : State13 → Bool
  | .on _ _ => true
  | _       => false

def cp : State13 → Bool
  | .off c _ _ => c
  | _          => false

def cq : State13 → Bool
  | .off _ c _ => c
  | .on c _    => c
  | .empty     => false

def cs : State13 → Bool
  | .off _ _ c => c
  | .on _ c    => c
  | .empty     => false

def ne : State13 → Bool
  | .empty => false
  | _      => true

/-- Normalize a raw 5-bit tuple `(xp, cp, cq, cs, ne)` (respecting `tL_out`). -/
def norm (xp cp cq cs ne tL_out : Bool) : State13 :=
  let cq' := cq && tL_out
  let cs' := cs && tL_out
  if xp then .on cq' cs'
  else if ne then .off cp cq' cs'
  else .empty

/-- Flat list of all 13 states. -/
def all : List State13 :=
  [ .empty,
    .off false false false, .off false false true, .off false true false, .off false true true,
    .off true  false false, .off true  false true, .off true  true false, .off true  true true,
    .on  false false,       .on  false true,       .on  true  false,      .on  true  true ]

lemma mem_all (s : State13) : s ∈ all := by
  cases s with
  | empty => decide
  | off cp cq cs => cases cp <;> cases cq <;> cases cs <;> decide
  | on cq cs => cases cq <;> cases cs <;> decide

end State13

/-- Flat 13-coordinate `Int` vector for O(1) pure-kernel `rfl` DP evaluation. -/
structure DP13 where
  vEmpty : Int
  v000   : Int  -- off false false false
  v001   : Int  -- off false false true
  v010   : Int  -- off false true  false
  v011   : Int  -- off false true  true
  v100   : Int  -- off true  false false
  v101   : Int  -- off true  false true
  v110   : Int  -- off true  true  false
  v111   : Int  -- off true  true  true
  vOn00  : Int  -- on  false false
  vOn01  : Int  -- on  false true
  vOn10  : Int  -- on  true  false
  vOn11  : Int  -- on  true  true
  deriving DecidableEq, Repr

namespace DP13

def bot : DP13 :=
  ⟨NEG, NEG, NEG, NEG, NEG, NEG, NEG, NEG, NEG, NEG, NEG, NEG, NEG⟩

def get (d : DP13) : State13 → Int
  | .empty               => d.vEmpty
  | .off false false false => d.v000
  | .off false false true  => d.v001
  | .off false true  false => d.v010
  | .off false true  true  => d.v011
  | .off true  false false => d.v100
  | .off true  false true  => d.v101
  | .off true  true  false => d.v110
  | .off true  true  true  => d.v111
  | .on  false false       => d.vOn00
  | .on  false true        => d.vOn01
  | .on  true  false       => d.vOn10
  | .on  true  true        => d.vOn11

def ofFn (f : State13 → Int) : DP13 :=
  ⟨f .empty,
   f (.off false false false), f (.off false false true), f (.off false true false), f (.off false true true),
   f (.off true  false false), f (.off true  false true), f (.off true  true false), f (.off true  true true),
   f (.on  false false),       f (.on  false true),       f (.on  true  false),      f (.on  true  true)⟩

@[simp] lemma get_ofFn (f : State13 → Int) (s : State13) : (ofFn f).get s = f s := by
  cases s with
  | empty => rfl
  | off a b c => cases a <;> cases b <;> cases c <;> rfl
  | on a b => cases a <;> cases b <;> rfl

/-- Update a single coordinate by taking `max`. -/
def updMax (d : DP13) (s : State13) (v : Int) : DP13 :=
  ofFn (fun s' => if s' = s then max (d.get s') v else d.get s')

lemma get_updMax_self (d : DP13) (s : State13) (v : Int) :
    (d.updMax s v).get s = max (d.get s) v := by
  simp [updMax]

lemma get_updMax_of_ne (d : DP13) {s s' : State13} (h : s' ≠ s) (v : Int) :
    (d.updMax s v).get s' = d.get s' := by
  simp [updMax, h]

/-- Pointwise dominance `d₁ ≤ d₂` (used for Pareto lower-envelope pruning). -/
def le (d₁ d₂ : DP13) : Prop :=
  ∀ s : State13, d₁.get s ≤ d₂.get s

/-- Executable boolean check for `d₁ ≤ d₂`. -/
def leB (d₁ d₂ : DP13) : Bool :=
  State13.all.all (fun s => decide (d₁.get s ≤ d₂.get s))

lemma le_of_leB {d₁ d₂ : DP13} (h : leB d₁ d₂ = true) : le d₁ d₂ := by
  intro s
  unfold leB at h
  rw [List.all_eq_true] at h
  have hs := h s (State13.mem_all s)
  exact of_decide_eq_true hs

/-- Pointwise maximum of two `DP13` vectors (union of independent-set choices on the SAME graph). -/
def sup (d₁ d₂ : DP13) : DP13 :=
  ofFn (fun s => max (d₁.get s) (d₂.get s))

/-- Normalize `d` when `tL_out = false` (projecting `cq, cs` to `false`). -/
def maskTL (d : DP13) (tL_out : Bool) : DP13 :=
  if tL_out then d
  else ofFn fun s =>
    match s with
    | .empty => d.vEmpty
    | .off false false false => max (max d.v000 d.v001) (max d.v010 d.v011)
    | .off true  false false => max (max d.v100 d.v101) (max d.v110 d.v111)
    | .on  false false       => max (max d.vOn00 d.vOn01) (max d.vOn10 d.vOn11)
    | _                      => NEG

/-- Close an open `s_cur` vertex (charging `W_N = -19` whenever `cs = true`, setting `cs' = false`). -/
def closeS (d : DP13) : DP13 :=
  ofFn fun s =>
    match s with
    | .empty => d.vEmpty
    | .off cp cq false =>
        max (d.get (.off cp cq false))
            (if d.get (.off cp cq true) > NEG then d.get (.off cp cq true) + W_N else NEG)
    | .on cq false =>
        max (d.get (.on cq false))
            (if d.get (.on cq true) > NEG then d.get (.on cq true) + W_N else NEG)
    | _ => NEG

/-- Charge `ext_j` external neighbors to `p_cur` whenever `xp = true`. -/
def chargeXp (d : DP13) (ext_j : Nat) : DP13 :=
  if ext_j == 0 then d
  else
    let pen : Int := (ext_j : Int) * W_N
    ofFn fun s =>
      let v := d.get s
      if v ≤ NEG then NEG
      else if s.xp then v + pen else v

/-- Initialize frontier at the first boundary vertex `p_0` (`ext_p0` external neighbors outside window). -/
def initP0 (ext_p0 : Nat) : DP13 :=
  ofFn fun s =>
    match s with
    | .empty => 0
    | .on false false => W_S + (ext_p0 : Int) * W_N
    | _ => NEG

/-- Single source-state transition for advancing across a plain boundary edge `p_j → p_{j+1}`. -/
def stepPlainEdge (s : State13) (v : Int) (ext_next : Nat)
    (edge_is_tri prev_q_alive merge_q xp_n : Bool) : State13 × Int :=
  if v ≤ NEG || (s.xp && xp_n) then (.empty, NEG)
  else
    let sc1 : Int := v + (if xp_n then W_S + (ext_next : Int) * W_N else 0)
    let sc2 : Int := sc1 + (if !s.xp && (s.cp || xp_n) then W_N else 0)
    let sc3 : Int := sc2 + (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0)
    let new_cp : Bool := s.xp
    let new_cq : Bool :=
      if merge_q then (s.cq || s.xp || xp_n)
      else if edge_is_tri then (s.xp || xp_n)
      else false
    let new_ne : Bool := s.ne || xp_n
    let s' : State13 :=
      if !new_ne then .empty
      else if xp_n then .on new_cq false
      else .off new_cp new_cq false
    (s', sc3)

/-- All `26` `(State13 × Bool)` transition source pairs. -/
def stateBoolPairs : List (State13 × Bool) :=
  State13.all.flatMap (fun s => [(s, false), (s, true)])

/-- Advance `DP13` across a non-run boundary edge `p_j → p_{j+1}` (closing `sCur` first). -/
def stepPlain (d : DP13) (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool) : DP13 :=
  let d0 := d.closeS
  ofFn fun s' =>
    stateBoolPairs.foldl (fun acc sb =>
      let (t, sc) := stepPlainEdge sb.1 (d0.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2
      max acc (if t == s' then sc else NEG)) NEG

/-- Left-anchor initialization at a degree-3 boundary corner (`la`: `0 = none`, `1 = tri4`, `2 = m1`).
Returns `(dp, q_alive)`. -/
def makeStart (la : Nat) (t0 : Bool) : DP13 × Bool :=
  match la with
  | 1 => (stepPlain (initP0 2) 0 true false false, true)
  | 2 => (stepPlain (initP0 2) (if t0 then 0 else 1) false false false, false)
  | _ => (initP0 (if t0 then 1 else 2), false)

/-- Close the right boundary of a window (`closeS`, then charge `p_cur` if `cp = true`,
`q_cur` if `tL_prev ∧ cq = true`, and external neighbors of `p_cur` at right anchor `ra`). -/
def closeRightScore (d : DP13) (tL_prev : Bool) (extRightP : Nat) : Int :=
  let d1 := d.closeS
  let penP : Int := (extRightP : Int) * W_N
  let evalState (s : State13) : Int :=
    if !s.ne then NEG
    else
      let v := d1.get s
      if v ≤ NEG then NEG
      else
        let cP : Int := if s.xp then penP else if s.cp then W_N else 0
        let cQ : Int := if tL_prev && s.cq then W_N else 0
        v + cP + cQ
  State13.all.foldl (fun acc s => max acc (evalState s)) NEG

end DP13

/-! ## Section 2: Semantic Frontier Invariant (`Frontier`, `SoundDP13`) & Core Soundness Proofs -/

lemma le_foldl_max {α : Type*} (l : List α) (f : α → Int) (acc : Int) :
    acc ≤ l.foldl (fun a x => max a (f x)) acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left acc (f a)) (ih (max acc (f a)))

lemma exists_eq_foldl_max_of_gt {α : Type*} (l : List α) (f : α → Int) (acc : Int)
    (hlt : acc < l.foldl (fun a x => max a (f x)) acc) :
    ∃ x ∈ l, f x = l.foldl (fun a x => max a (f x)) acc := by
  induction l generalizing acc with
  | nil => exact absurd hlt (lt_irrefl _)
  | cons a tl ih =>
    simp only [List.foldl_cons] at hlt ⊢
    set M := tl.foldl (fun b x => max b (f x)) (max acc (f a))
    have hle_M : max acc (f a) ≤ M := le_foldl_max tl f (max acc (f a))
    rcases lt_or_eq_of_le hle_M with hlt' | heq'
    · obtain ⟨x, hx, hfx⟩ := ih (max acc (f a)) hlt'
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    · refine ⟨a, List.mem_cons_self .., ?_⟩
      rw [← heq'] at hlt ⊢
      rcases le_total acc (f a) with h1 | h1
      · exact (max_eq_right h1).symm
      · rw [max_eq_left h1] at hlt; exact absurd hlt (lt_irrefl _)

/-- A geometric frontier inside `M.X`:
- `proc ⊆ M.X`: vertices already finalized (choices in `T ⊆ proc` are fixed),
- `charged ⊆ M.X`: vertices whose membership in `openNbPlane M.X T` is already charged in `penScore`
  (disjoint from `{pCur} ∪ qCur ∪ sCur` and from all unprocessed future vertices of the window!),
- `pCur ∈ proc`, `qCur : Option Plane`, `sCur : Option Plane`: deferred frontier vertices whose
  coverage is tracked by `(cp, cq, cs)` rather than charged yet. -/
structure Frontier (M : MinimalCounterexample19_72) where
  proc : Finset Plane
  hproc_sub : proc ⊆ M.X
  charged : Finset Plane
  hcharged_sub : charged ⊆ M.X
  pCur : Plane
  hp_mem : pCur ∈ proc
  hp_not_ch : pCur ∉ charged
  qCur : Option Plane
  sCur : Option Plane
  hq_sub : ∀ q, qCur = some q → q ∈ M.X ∧ q ∉ proc ∧ q ∉ charged
  hs_sub : ∀ s, sCur = some s → s ∈ M.X ∧ s ∉ proc ∧ s ∉ charged
  hqs_ne : ∀ q s, qCur = some q → sCur = some s → q ≠ s
  preSet : Finset Plane := ∅

/-- The deferred (not-yet-charged) vertex set of a frontier `F`: `{pCur} ∪ qCur ∪ sCur`. -/
noncomputable def Frontier.deferred {M : MinimalCounterexample19_72} (F : Frontier M) : Finset Plane :=
  let s0 : Finset Plane := {F.pCur}
  let s1 := match F.qCur with | some q => insert q s0 | none => s0
  match F.sCur with | some s => insert s s1 | none => s1

/-- The exact penalized score of an independent set `T ⊆ F.proc` on frontier `F` with optional
already-paid open-neighborhood vertices `prepaid ⊆ openNbPlane M.X T`:
`53 * |T| - 19 * |(openNbPlane M.X T) ∩ (F.charged ∪ prepaid)|`. -/
noncomputable def Frontier.penScorePre {M : MinimalCounterexample19_72} (F : Frontier M)
    (T prepaid : Finset Plane) : Int :=
  by classical exact W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F.charged ∪ prepaid)).card : Int)

/-- `T` realizes frontier state `s : State13` on `F` with penalized score at least `val`
(allowing optional pre-paid open-neighborhood vertices `prepaid ⊆ openNbPlane M.X T`,
needed when `closeM1NonTri` pre-pays `+W_N` for `q_b` on `xq_am1 = true`). -/
def Frontier.Realizes {M : MinimalCounterexample19_72} (F : Frontier M) (s : State13) (val : Int) : Prop :=
  ∃ T prepaid : Finset Plane,
    T ⊆ F.proc ∧
    prepaid ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (s.ne = true → T.Nonempty) ∧
    (F.pCur ∈ T ↔ s.xp = true) ∧
    (F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ prepaid) ∧
    (∀ q, F.qCur = some q → q ∈ openNbPlane M.X T → s.cq = true ∨ q ∈ prepaid) ∧
    (∀ u, F.sCur = some u → u ∈ openNbPlane M.X T → s.cs = true ∨ u ∈ prepaid) ∧
    (∀ w ∈ F.preSet, w ∈ openNbPlane M.X (T.erase F.pCur) → w ∈ prepaid) ∧
    val ≤ F.penScorePre T prepaid

/-- **Master DP Soundness Invariant (`SoundDP13`):**
Every reachable coordinate (`NEG < dp.get s`) of `dp : DP13` is realized on frontier `F`. -/
def SoundDP13 {M : MinimalCounterexample19_72} (F : Frontier M) (dp : DP13) : Prop :=
  ∀ s : State13, NEG < dp.get s → F.Realizes s (dp.get s)

/-- **Pareto-Dominance Soundness (2 lines):**
Replacing `dp₂` by any coordinatewise-smaller lower envelope `dp₁ ≤ dp₂` preserves `SoundDP13`! -/
theorem SoundDP13.mono {M : MinimalCounterexample19_72} {F : Frontier M} {dp₁ dp₂ : DP13}
    (hle : DP13.le dp₁ dp₂) (h2 : SoundDP13 F dp₂) : SoundDP13 F dp₁ := by
  intro s hgt
  have hle_s := hle s
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := h2 s (lt_of_lt_of_le hgt hle_s)
  exact ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, le_trans hle_s hsc⟩

/-- **Pointwise-Max (`sup`) Soundness:** Taking the maximum of two sound DP vectors on the SAME
frontier `F` preserves `SoundDP13`. -/
theorem SoundDP13.sup {M : MinimalCounterexample19_72} {F : Frontier M} {dp₁ dp₂ : DP13}
    (h1 : SoundDP13 F dp₁) (h2 : SoundDP13 F dp₂) : SoundDP13 F (DP13.sup dp₁ dp₂) := by
  intro s hgt
  rw [DP13.sup, DP13.get_ofFn] at hgt ⊢
  rcases le_total (dp₁.get s) (dp₂.get s) with hle | hle
  · rw [max_eq_right hle] at hgt ⊢; exact h2 s hgt
  · rw [max_eq_left hle] at hgt ⊢; exact h1 s hgt

/-- Helper: if `openNbPlane M.X T ⊆ charged ∪ deferred ∪ extra`, then
`|openNb| ≤ |openNb ∩ charged| + |openNb ∩ deferred| + |openNb ∩ extra|`. -/
private lemma card_openNb_le_three (M : MinimalCounterexample19_72)
    (T C D E : Finset Plane)
    (hcov : openNbPlane M.X T ⊆ C ∪ D ∪ E) :
    (openNbPlane M.X T).card ≤
      (openNbPlane M.X T ∩ C).card + (openNbPlane M.X T ∩ D).card + (openNbPlane M.X T ∩ E).card := by
  classical
  have hsub : openNbPlane M.X T ⊆ (openNbPlane M.X T ∩ C) ∪ ((openNbPlane M.X T ∩ D) ∪ (openNbPlane M.X T ∩ E)) := by
    intro v hv
    have hv' := hcov hv
    simp only [Finset.mem_union] at hv' ⊢
    rcases hv' with (h1 | h2) | h3
    · exact Or.inl (Finset.mem_inter.mpr ⟨hv, h1⟩)
    · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hv, h2⟩))
    · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hv, h3⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (openNbPlane M.X T ∩ C) ((openNbPlane M.X T ∩ D) ∪ (openNbPlane M.X T ∩ E))
  have h3 := Finset.card_union_le (openNbPlane M.X T ∩ D) (openNbPlane M.X T ∩ E)
  omega

/-- Helper: upper bound on `|(openNbPlane M.X T) ∩ F.deferred|` from the frontier coverage bits
`(cp, cq, cs)` when `pCur ∉ T` (and from `0` for `pCur` when `pCur ∈ T` since `T` is independent!). -/
private lemma card_inter_deferred_le {M : MinimalCounterexample19_72} {F : Frontier M}
    {T pre : Finset Plane} {s : State13}
    (_hsub : T ⊆ F.proc) (_hind : IsIndepPlane T)
    (_hxp : F.pCur ∈ T ↔ s.xp = true)
    (hcp : F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre)
    (hcq : ∀ q, F.qCur = some q → q ∈ openNbPlane M.X T → s.cq = true ∨ q ∈ pre)
    (hcs : ∀ u, F.sCur = some u → u ∈ openNbPlane M.X T → s.cs = true ∨ u ∈ pre) :
    ((openNbPlane M.X T ∩ (F.deferred \ pre)).card : Int) ≤
      (if s.cp then 1 else 0) +
      (if F.qCur.isSome && s.cq then 1 else 0) +
      (if F.sCur.isSome && s.cs then 1 else 0) := by
  classical
  let A : Finset Plane := if F.pCur ∈ openNbPlane M.X T ∧ F.pCur ∉ pre then {F.pCur} else ∅
  let B : Finset Plane := match F.qCur with
    | some q => if q ∈ openNbPlane M.X T ∧ q ∉ pre then {q} else ∅
    | none => ∅
  let C : Finset Plane := match F.sCur with
    | some u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅
    | none => ∅
  have hsub_abc : openNbPlane M.X T ∩ (F.deferred \ pre) ⊆ A ∪ (B ∪ C) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    obtain ⟨hv_nb, hv_def, hv_npre⟩ := hv
    unfold Frontier.deferred at hv_def
    cases hs_eq : F.sCur with
    | none =>
      rw [hs_eq] at hv_def
      cases hq_eq : F.qCur with
      | none =>
        rw [hq_eq, Finset.mem_singleton] at hv_def
        subst hv_def
        exact Finset.mem_union_left _ (by simp [A, hv_nb, hv_npre])
      | some q =>
        rw [hq_eq, Finset.mem_insert, Finset.mem_singleton] at hv_def
        rcases hv_def with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [B, hq_eq, hv_nb, hv_npre]))
        · exact Finset.mem_union_left _ (by simp [A, hv_nb, hv_npre])
    | some u =>
      rw [hs_eq, Finset.mem_insert] at hv_def
      rcases hv_def with rfl | hv_def
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [C, hs_eq, hv_nb, hv_npre]))
      · cases hq_eq : F.qCur with
        | none =>
          rw [hq_eq, Finset.mem_singleton] at hv_def
          subst hv_def
          exact Finset.mem_union_left _ (by simp [A, hv_nb, hv_npre])
        | some q =>
          rw [hq_eq, Finset.mem_insert, Finset.mem_singleton] at hv_def
          rcases hv_def with rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [B, hq_eq, hv_nb, hv_npre]))
          · exact Finset.mem_union_left _ (by simp [A, hv_nb, hv_npre])
  have hcard_le : (openNbPlane M.X T ∩ (F.deferred \ pre)).card ≤ A.card + B.card + C.card := by
    have h1 := Finset.card_le_card hsub_abc
    have h2 := Finset.card_union_le A (B ∪ C)
    have h3 := Finset.card_union_le B C
    omega
  have hA : (A.card : Int) ≤ if s.cp then 1 else 0 := by
    by_cases h : F.pCur ∈ openNbPlane M.X T ∧ F.pCur ∉ pre
    · have hcp_t : s.cp = true := (hcp h.1).resolve_right h.2
      simp [A, h, hcp_t]
    · simp only [A, h, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
      cases s.cp <;> decide
  have hB : (B.card : Int) ≤ if F.qCur.isSome && s.cq then 1 else 0 := by
    cases hq_eq : F.qCur with
    | none => simp [B, hq_eq]
    | some q =>
      by_cases h : q ∈ openNbPlane M.X T ∧ q ∉ pre
      · have hcq_t : s.cq = true := (hcq q hq_eq h.1).resolve_right h.2
        simp [B, hq_eq, h, hcq_t]
      · simp only [B, hq_eq, h, ↓reduceIte, Finset.card_empty, Nat.cast_zero, Option.isSome_some,
          Bool.true_and]
        cases s.cq <;> decide
  have hC : (C.card : Int) ≤ if F.sCur.isSome && s.cs then 1 else 0 := by
    cases hs_eq : F.sCur with
    | none => simp [C, hs_eq]
    | some u =>
      by_cases h : u ∈ openNbPlane M.X T ∧ u ∉ pre
      · have hcs_t : s.cs = true := (hcs u hs_eq h.1).resolve_right h.2
        simp [C, hs_eq, h, hcs_t]
      · simp only [C, hs_eq, h, ↓reduceIte, Finset.card_empty, Nat.cast_zero, Option.isSome_some,
          Bool.true_and]
        cases s.cs <;> decide
  have hcard_int : ((openNbPlane M.X T ∩ (F.deferred \ pre)).card : Int) ≤ (A.card : Int) + (B.card : Int) + (C.card : Int) := by
    exact_mod_cast hcard_le
  linarith

/-- **Initial Boundary Vertex Soundness (`SoundDP13.initP0`):**
At the first boundary vertex `p₀ ∈ M.X` with `charged₀ ⊆ M.X` (`p₀ ∉ charged₀`) such that
`p₀` has at most `ext_p0` unit neighbors inside `charged₀`, `DP13.initP0 ext_p0` is sound! -/
theorem SoundDP13.initP0 {M : MinimalCounterexample19_72}
    (p₀ : Plane) (hp₀ : p₀ ∈ M.X) (charged₀ : Finset Plane) (hch_sub : charged₀ ⊆ M.X)
    (hp₀_not_ch : p₀ ∉ charged₀) (ext_p0 : Nat)
    (hext : (unitNbs M.X p₀ ∩ charged₀).card ≤ ext_p0) :
    SoundDP13
      { proc := {p₀}
        hproc_sub := Finset.singleton_subset_iff.mpr hp₀
        charged := charged₀
        hcharged_sub := hch_sub
        pCur := p₀
        hp_mem := Finset.mem_singleton_self p₀
        hp_not_ch := hp₀_not_ch
        qCur := none
        sCur := none
        hq_sub := fun _ h => by cases h
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ h => by cases h }
      (DP13.initP0 ext_p0) := by
  classical
  intro s hgt
  rw [DP13.initP0, DP13.get_ofFn] at hgt ⊢
  cases s with
  | empty =>
    refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, ?_, fun h => (by cases h), ?_, ?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
    · intro x hx; cases hx
    · simp [State13.xp]
    · intro hmem; simp [openNbPlane] at hmem
    · simp [Frontier.penScorePre, openNbPlane]
  | off cp cq cs =>
    dsimp only at hgt; exact absurd hgt (lt_irrefl _)
  | on cq cs =>
    cases cq with
    | true => dsimp only at hgt; exact absurd hgt (lt_irrefl _)
    | false =>
      cases cs with
      | true => dsimp only at hgt; exact absurd hgt (lt_irrefl _)
      | false =>
        dsimp only at hgt ⊢
        refine ⟨{p₀}, ∅, subset_rfl, Finset.empty_subset _, ?_, fun _ => Finset.singleton_nonempty p₀, ?_, ?_,
          fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
        · intro x hx y hy hne
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact absurd (hx.trans hy.symm) hne
        · simp [State13.xp]
        · intro hmem
          simp only [openNbPlane, Finset.mem_filter, Finset.mem_singleton, not_true_eq_false, false_and] at hmem
          exact hmem.2.elim
        · simp only [Frontier.penScorePre, Finset.union_empty, Finset.card_singleton, Nat.cast_one, mul_one]
          have hsub : openNbPlane M.X {p₀} ∩ charged₀ ⊆ unitNbs M.X p₀ ∩ charged₀ := by
            intro v hv
            rw [Finset.mem_inter] at hv ⊢
            refine ⟨?_, hv.2⟩
            simp only [openNbPlane, Finset.mem_filter, Finset.mem_singleton] at hv
            obtain ⟨hvX, _, x, rfl, hdx⟩ := hv.1
            simp only [unitNbs, Finset.mem_filter]
            exact ⟨hvX, hdx⟩
          have hc : ((openNbPlane M.X {p₀} ∩ charged₀).card : Int) ≤ (ext_p0 : Int) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub) hext
          have hWN : W_N ≤ 0 := by decide
          linarith [mul_le_mul_of_nonpos_left hc hWN]

/-- **Charging External Neighbors of `pCur` with `preSet` Absorption (`SoundDP13.chargeXp_preSet`):**
Adding `E ⊆ M.X` (`E.card ≤ ext_j`, where every neighbor of `v ∈ E` in `F.proc \ {F.pCur}` has
`v ∈ F.preSet`) into `F.charged` absorbs `E ∩ F.preSet` cleanly and sets `F'.preSet := F.preSet \ E`. -/
theorem SoundDP13.chargeXp_preSet {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    (E : Finset Plane) (hE_sub : E ⊆ M.X) (hE_not_p : F.pCur ∉ E)
    (hE_not_q : ∀ q, F.qCur = some q → q ∉ E)
    (hE_not_s : ∀ u, F.sCur = some u → u ∉ E)
    (hE_only_p : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur ∨ v ∈ F.preSet)
    (ext_j : Nat) (hE_card : E.card ≤ ext_j)
    (hdp : SoundDP13 F dp) :
    SoundDP13
      { F with
        charged := F.charged ∪ E
        hcharged_sub := Finset.union_subset F.hcharged_sub hE_sub
        hp_not_ch := by simp [F.hp_not_ch, hE_not_p]
        hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, by simp [(F.hq_sub q hq).2.2, hE_not_q q hq]⟩
        hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, by simp [(F.hs_sub u hu).2.2, hE_not_s u hu]⟩
        preSet := F.preSet \ E }
      (dp.chargeXp ext_j) := by
  classical
  let F' : Frontier M :=
    { F with
      charged := F.charged ∪ E
      hcharged_sub := Finset.union_subset F.hcharged_sub hE_sub
      hp_not_ch := by simp [F.hp_not_ch, hE_not_p]
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, by simp [(F.hq_sub q hq).2.2, hE_not_q q hq]⟩
      hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, by simp [(F.hs_sub u hu).2.2, hE_not_s u hu]⟩
      preSet := F.preSet \ E }
  intro s hgt
  by_cases he0 : ext_j = 0
  · subst he0
    have hEe : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE_card)
    have hcx : dp.chargeXp 0 = dp := by simp [DP13.chargeXp]
    rw [hcx] at hgt ⊢
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp s hgt
    refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs,
      fun w hw => hpreSet w (Finset.mem_sdiff.mp hw).1, ?_⟩
    simpa [Frontier.penScorePre, hEe] using hsc
  · have hcx : (dp.chargeXp ext_j).get s =
        (let v := dp.get s; if v ≤ NEG then NEG else if s.xp then v + (ext_j : Int) * W_N else v) := by
      unfold DP13.chargeXp
      have hb : (ext_j == 0) = false := beq_false_of_ne he0
      rw [hb]; simp [DP13.get_ofFn]
    rw [hcx] at hgt ⊢
    have hv_gt : NEG < dp.get s := by
      by_contra hle; push Not at hle; simp [hle] at hgt
    simp only [not_le.mpr hv_gt, ↓reduceIte] at hgt ⊢
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp s hv_gt
    refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs,
      fun w hw => hpreSet w (Finset.mem_sdiff.mp hw).1, ?_⟩
    have hsub_u : openNbPlane M.X T ∩ (F.charged ∪ E ∪ pre) ⊆
        (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ (openNbPlane M.X T ∩ (E \ pre)) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union, Finset.mem_union] at hv
      rcases hv.2 with (h1 | h2) | h3
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩)
      · by_cases hvp : v ∈ pre
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hvp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_sdiff.mpr ⟨h2, hvp⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h3⟩)
    have hc_u : (openNbPlane M.X T ∩ (F.charged ∪ E ∪ pre)).card ≤
        (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + (openNbPlane M.X T ∩ (E \ pre)).card :=
      le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
    have hWN : W_N ≤ 0 := by decide
    cases hxp_b : s.xp with
    | true =>
      have hcE : (openNbPlane M.X T ∩ (E \ pre)).card ≤ ext_j :=
        le_trans (Finset.card_le_card (Finset.inter_subset_right.trans Finset.sdiff_subset)) hE_card
      have hc_int : ((openNbPlane M.X T ∩ (F'.charged ∪ pre)).card : Int) ≤
          ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (ext_j : Int) := by
        exact_mod_cast le_trans hc_u (Nat.add_le_add_left hcE _)
      simp only [Frontier.penScorePre, ↓reduceIte] at hsc ⊢
      linarith [mul_le_mul_of_nonpos_left hc_int hWN]
    | false =>
      have hp_not_T : F.pCur ∉ T := by
        intro hpT; have := hxp.mp hpT; simp [hxp_b] at this
      have hTeq : T.erase F.pCur = T := Finset.erase_eq_of_notMem hp_not_T
      have hE_emp : openNbPlane M.X T ∩ (E \ pre) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_inter, Finset.mem_sdiff] at hv
        obtain ⟨hvNb, hvE, hvNpre⟩ := hv
        obtain ⟨_, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hvNb
        rcases hE_only_p v hvE x (hsub hxT) hdxv with rfl | hvPreSet
        · exact hp_not_T hxT
        · exact hvNpre (hpreSet v hvPreSet (hTeq.symm ▸ hvNb))
      have hc_int : ((openNbPlane M.X T ∩ (F'.charged ∪ pre)).card : Int) ≤
          ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) := by
        have : (openNbPlane M.X T ∩ (E \ pre)).card = 0 := by rw [hE_emp, Finset.card_empty]
        exact_mod_cast (by omega : (openNbPlane M.X T ∩ (F.charged ∪ E ∪ pre)).card ≤ (openNbPlane M.X T ∩ (F.charged ∪ pre)).card)
      simp only [Frontier.penScorePre, Bool.false_eq_true, ↓reduceIte] at hsc ⊢
      linarith [mul_le_mul_of_nonpos_left hc_int hWN]

/-- **Charging External Neighbors of `pCur` (`SoundDP13.chargeXp`):**
Adding a set `E ⊆ M.X` of at most `ext_j` new charged vertices (disjoint from `qCur, sCur` and
having no neighbors in `F.proc \ {F.pCur}`!) into `F.charged` is soundly tracked by `DP13.chargeXp ext_j`! -/
theorem SoundDP13.chargeXp {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    (E : Finset Plane) (hE_sub : E ⊆ M.X) (hE_not_p : F.pCur ∉ E)
    (hE_not_q : ∀ q, F.qCur = some q → q ∉ E)
    (hE_not_s : ∀ u, F.sCur = some u → u ∉ E)
    (hE_only_p : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (ext_j : Nat) (hE_card : E.card ≤ ext_j)
    (hdp : SoundDP13 F dp) :
    SoundDP13
      { F with
        charged := F.charged ∪ E
        hcharged_sub := Finset.union_subset F.hcharged_sub hE_sub
        hp_not_ch := by simp [F.hp_not_ch, hE_not_p]
        hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, by simp [(F.hq_sub q hq).2.2, hE_not_q q hq]⟩
        hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, by simp [(F.hs_sub u hu).2.2, hE_not_s u hu]⟩ }
      (dp.chargeXp ext_j) := by
  classical
  have h1 := SoundDP13.chargeXp_preSet E hE_sub hE_not_p hE_not_q hE_not_s
    (fun v hv x hx hdx => Or.inl (hE_only_p v hv x hx hdx)) ext_j hE_card hdp
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := h1 s hgt
  refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, ?_, hsc⟩
  intro w hw hwnb
  by_cases hwE : w ∈ E
  · obtain ⟨_, _, x, hxTe, hdxw⟩ := Finset.mem_filter.mp hwnb
    obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hxTe
    exact absurd (hE_only_p w hwE x (hsub hxT) hdxw) hxne
  · exact hpreSet w (Finset.mem_sdiff.mpr ⟨hw, hwE⟩) hwnb

/-- **Closing `sCur` Soundness (`SoundDP13.closeS`):**
Moving `sCur` (if `some u`) into `F.charged` and setting `sCur' = none` is soundly tracked by `DP13.closeS`. -/
theorem SoundDP13.closeS {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    (hdp : SoundDP13 F dp) :
    SoundDP13
      { F with
        charged := match F.sCur with | some u => insert u F.charged | none => F.charged
        hcharged_sub := by
          cases hs_eq : F.sCur with
          | none => exact F.hcharged_sub
          | some u => exact Finset.insert_subset (F.hs_sub u hs_eq).1 F.hcharged_sub
        hp_not_ch := by
          cases hs_eq : F.sCur with
          | none => exact F.hp_not_ch
          | some u =>
            rw [Finset.mem_insert]; push Not
            exact ⟨fun hpu => (F.hs_sub u hs_eq).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
        hq_sub := fun q hq => by
          refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
          cases hs_eq : F.sCur with
          | none => exact (F.hq_sub q hq).2.2
          | some u =>
            rw [Finset.mem_insert]; push Not
            exact ⟨F.hqs_ne q u hq hs_eq, (F.hq_sub q hq).2.2⟩
        sCur := none
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      dp.closeS := by
  classical
  let ch' : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  have hdiff_le : ∀ (T pre : Finset Plane) (cs_b : Bool),
      (∀ u, F.sCur = some u → u ∈ openNbPlane M.X T → cs_b = true ∨ u ∈ pre) →
      ((openNbPlane M.X T ∩ (ch' ∪ pre)).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (if cs_b then 1 else 0) := by
    intro T pre cs_b hcs_b
    cases hs_eq : F.sCur with
    | none =>
      have hce : ch' = F.charged := by simp [ch', hs_eq]
      rw [hce]; cases cs_b <;> simp
    | some u =>
      have hce : ch' = insert u F.charged := by simp [ch', hs_eq]
      rw [hce]
      by_cases hu : u ∈ openNbPlane M.X T ∧ u ∉ pre
      · have hct : cs_b = true := (hcs_b u hs_eq hu.1).resolve_right hu.2
        rw [hct]; simp only [↓reduceIte]
        have hsub : openNbPlane M.X T ∩ (insert u F.charged ∪ pre) ⊆ insert u (openNbPlane M.X T ∩ (F.charged ∪ pre)) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
          rcases hv.2 with (rfl | hv2) | hv3
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ hv2⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hv3⟩)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      · have hsub : openNbPlane M.X T ∩ (insert u F.charged ∪ pre) ⊆ openNbPlane M.X T ∩ (F.charged ∪ pre) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
          rcases hv.2 with (rfl | hv2) | hv3
          · have hvpre : v ∈ pre := by
              by_contra hn; exact hu ⟨hv.1, hn⟩
            exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hvpre⟩
          · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ hv2⟩
          · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hv3⟩
        have hc : ((openNbPlane M.X T ∩ (insert u F.charged ∪ pre)).card : Int) ≤
            ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) := by
          exact_mod_cast Finset.card_le_card hsub
        cases cs_b with
        | false => simpa using hc
        | true => simp only [↓reduceIte]; linarith
  intro s hgt
  cases s with
  | empty =>
    rw [DP13.closeS, DP13.get_ofFn] at hgt ⊢
    dsimp only at hgt ⊢
    change NEG < dp.get .empty at hgt
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp .empty hgt
    have hdl := hdiff_le T pre false hcs
    refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, fun _ h => (by cases h), hpreSet, ?_⟩
    change dp.get .empty ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (ch' ∪ pre)).card : Int)
    simp only [Frontier.penScorePre, W_N] at hsc ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdl
    linarith
  | off cp cq cs =>
    cases cs with
    | true =>
      rw [DP13.closeS, DP13.get_ofFn] at hgt; dsimp only at hgt; exact absurd hgt (lt_irrefl _)
    | false =>
      rw [DP13.closeS, DP13.get_ofFn] at hgt ⊢; dsimp only at hgt ⊢
      rcases le_total (dp.get (.off cp cq false))
          (if dp.get (.off cp cq true) > NEG then dp.get (.off cp cq true) + W_N else NEG) with hle | hle
      · rw [max_eq_right hle] at hgt ⊢
        have htr : dp.get (.off cp cq true) > NEG := by by_contra hng; simp [hng] at hgt
        simp only [htr, ↓reduceIte] at hgt ⊢
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp (.off cp cq true) htr
        have hdl := hdiff_le T pre true hcs
        refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, fun _ h => (by cases h), hpreSet, ?_⟩
        simp only [Frontier.penScorePre, W_N, ↓reduceIte] at hsc hdl ⊢; linarith
      · rw [max_eq_left hle] at hgt ⊢
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp (.off cp cq false) hgt
        have hdl := hdiff_le T pre false hcs
        refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, fun _ h => (by cases h), hpreSet, ?_⟩
        simp only [Frontier.penScorePre, W_N, Bool.false_eq_true, ↓reduceIte, add_zero] at hsc hdl ⊢; linarith
  | on cq cs =>
    cases cs with
    | true =>
      rw [DP13.closeS, DP13.get_ofFn] at hgt; dsimp only at hgt; exact absurd hgt (lt_irrefl _)
    | false =>
      rw [DP13.closeS, DP13.get_ofFn] at hgt ⊢; dsimp only at hgt ⊢
      rcases le_total (dp.get (.on cq false))
          (if dp.get (.on cq true) > NEG then dp.get (.on cq true) + W_N else NEG) with hle | hle
      · rw [max_eq_right hle] at hgt ⊢
        have htr : dp.get (.on cq true) > NEG := by by_contra hng; simp [hng] at hgt
        simp only [htr, ↓reduceIte] at hgt ⊢
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp (.on cq true) htr
        have hdl := hdiff_le T pre true hcs
        refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, fun _ h => (by cases h), hpreSet, ?_⟩
        simp only [Frontier.penScorePre, W_N, ↓reduceIte] at hsc hdl ⊢; linarith
      · rw [max_eq_left hle] at hgt ⊢
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp (.on cq false) hgt
        have hdl := hdiff_le T pre false hcs
        refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, fun _ h => (by cases h), hpreSet, ?_⟩
        simp only [Frontier.penScorePre, W_N, Bool.false_eq_true, ↓reduceIte, add_zero] at hsc hdl ⊢; linarith

/-- **Master Window-Closure Contradiction with `preSet` (`SoundDP13.closeRight_contradiction_preSet`):**
Allows `E_right` neighbors in `F.proc \ {F.pCur}` whenever `v ∈ F.preSet`, and allows
`unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right`. -/
theorem SoundDP13.closeRight_contradiction_preSet {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    {tL_prev : Bool} {extRightP : Nat}
    (E_right : Finset Plane)
    (hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur ∨ v ∈ F.preSet)
    (hE_card : E_right.card ≤ extRightP)
    (hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right)
    (htL : F.qCur.isSome = tL_prev)
    (hdp : SoundDP13 F dp)
    (hge : 0 ≤ dp.closeRightScore tL_prev extRightP) : False := by
  classical
  have hdp1 := hdp.closeS
  let F1 : Frontier M :=
    { F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs_eq : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs_eq).1 F.hcharged_sub
      hp_not_ch := by
        cases hs_eq : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs_eq).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        cases hs_eq : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs_eq, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => (by cases h)
      hqs_ne := fun _ _ _ h => (by cases h) }
  unfold DP13.closeRightScore at hge
  set d1 := dp.closeS
  set penP : Int := (extRightP : Int) * W_N
  set evalState : State13 → Int := fun s =>
    if !s.ne then NEG
    else
      let v := d1.get s
      if v ≤ NEG then NEG
      else
        let cP : Int := if s.xp then penP else if s.cp then W_N else 0
        let cQ : Int := if tL_prev && s.cq then W_N else 0
        v + cP + cQ
  have hlt_fold : NEG < State13.all.foldl (fun a s => max a (evalState s)) NEG := by
    have hneg : NEG < 0 := by decide
    exact lt_of_lt_of_le hneg hge
  obtain ⟨s, _, hs_eq⟩ := exists_eq_foldl_max_of_gt State13.all evalState NEG hlt_fold
  have hs_ge : 0 ≤ evalState s := hs_eq ▸ hge
  have hne_s : s.ne = true := by
    by_contra hne0
    have hf : s.ne = false := Bool.eq_false_iff.mpr hne0
    dsimp only [evalState] at hs_ge; simp [hf, NEG] at hs_ge
  have hv_gt : NEG < d1.get s := by
    by_contra hle; push Not at hle
    dsimp only [evalState] at hs_ge; simp [hne_s, hle, NEG] at hs_ge
  dsimp only [evalState] at hs_ge
  simp only [hne_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_le.mpr hv_gt] at hs_ge
  obtain ⟨T, pre, hsub, hpre, hind, hneT, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hdp1 s hv_gt
  have hTne : T.Nonempty := hneT hne_s
  have hTsub : T ⊆ M.X := hsub.trans F1.hproc_sub
  have hmin := M.hmin_openNb T hTsub hTne hind
  have hcovT : openNbPlane M.X T ⊆ (F1.charged ∪ pre) ∪ (F1.deferred \ pre) ∪ (E_right \ pre) := by
    intro v hv
    simp only [openNbPlane, Finset.mem_filter] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := hv
    have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hvX, hdxv⟩
    have hv_orig := hcov_end x (hsub hxT) hv_nb
    by_cases hvpre : v ∈ pre
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvpre))
    · simp only [Finset.mem_union, Finset.mem_sdiff] at hv_orig ⊢
      rcases hv_orig with (h1 | h2) | h3
      · refine Or.inl (Or.inl (Or.inl ?_))
        cases hs_e : F.sCur with
        | none => simpa [F1, hs_e] using h1
        | some u =>
          show v ∈ match F.sCur with | some u => insert u F.charged | none => F.charged
          rw [hs_e]; exact Finset.mem_insert_of_mem h1
      · cases hs_e : F.sCur with
        | none =>
          have hdeq : F1.deferred = F.deferred := by simp [F1, Frontier.deferred, hs_e]
          exact Or.inl (Or.inr ⟨hdeq ▸ h2, hvpre⟩)
        | some u =>
          have hdeq : F.deferred = insert u F1.deferred := by simp [F1, Frontier.deferred, hs_e]
          rw [hdeq, Finset.mem_insert] at h2
          rcases h2 with rfl | h2'
          · exact Or.inl (Or.inl (Or.inl (by simp [F1, hs_e])))
          · exact Or.inl (Or.inr ⟨h2', hvpre⟩)
      · exact Or.inr ⟨h3, hvpre⟩
  have hsplit := card_openNb_le_three M T (F1.charged ∪ pre) (F1.deferred \ pre) (E_right \ pre) hcovT
  have hinter := card_inter_deferred_le (F := F1) hsub hind hxp hcp hcq hcs
  have hq_eq : F1.qCur.isSome = tL_prev := htL
  have hs_eq' : F1.sCur.isSome = false := rfl
  rw [hq_eq, hs_eq', Bool.false_and] at hinter
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hinter
  have hE_bound : ((openNbPlane M.X T ∩ (E_right \ pre)).card : Int) ≤ if s.xp then (extRightP : Int) else 0 := by
    cases hxp_b : s.xp with
    | true =>
      simp only [↓reduceIte]
      exact_mod_cast le_trans (Finset.card_le_card (Finset.inter_subset_right.trans Finset.sdiff_subset)) hE_card
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp_not_T : F.pCur ∉ T := fun hpT => by have := hxp.mp hpT; simp [hxp_b] at this
      have hTeq : T.erase F.pCur = T := Finset.erase_eq_of_notMem hp_not_T
      have hemp : openNbPlane M.X T ∩ (E_right \ pre) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_inter, Finset.mem_sdiff] at hv
        obtain ⟨hvNb, hvE, hvNpre⟩ := hv
        obtain ⟨_, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hvNb
        rcases hE_only_p v hvE x (hsub hxT) hdxv with rfl | hvPreSet
        · exact hp_not_T hxT
        · exact hvNpre (hpreSet v hvPreSet (hTeq.symm ▸ hvNb))
      rw [hemp, Finset.card_empty]; rfl
  have hcP_le : (if s.xp then penP else if s.cp then W_N else 0) =
      W_N * ((if s.xp then (extRightP : Int) else 0) + (if s.cp then 1 else 0)) := by
    cases hxp_b : s.xp with
    | false => cases s.cp <;> simp [W_N]
    | true =>
      have hcp_f : s.cp = false := by cases s <;> simp_all [State13.xp, State13.cp]
      rw [hcp_f]; simp [penP, mul_comm]
  have hcq_mul : (if tL_prev && s.cq then W_N else 0) = W_N * (if tL_prev && s.cq then (1 : Int) else 0) := by
    cases (tL_prev && s.cq) <;> simp
  have hsplitZ : ((openNbPlane M.X T).card : Int) ≤
      ((openNbPlane M.X T ∩ (F1.charged ∪ pre)).card : Int) +
      ((openNbPlane M.X T ∩ (F1.deferred \ pre)).card : Int) +
      ((openNbPlane M.X T ∩ (E_right \ pre)).card : Int) := by
    exact_mod_cast hsplit
  have hminZ : W_S * (T.card : Int) + W_N * ((openNbPlane M.X T).card : Int) < 0 := by
    dsimp only [W_S, W_N]
    have : (53 : Int) * (T.card : Int) < 19 * ((openNbPlane M.X T).card : Int) := by exact_mod_cast hmin
    linarith
  have hpen_eq : F1.penScorePre T pre = W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F1.charged ∪ pre)).card : Int) := rfl
  have hWN_neg : W_N ≤ 0 := by decide
  have htot_nb : ((openNbPlane M.X T).card : Int) ≤
      ((openNbPlane M.X T ∩ (F1.charged ∪ pre)).card : Int) +
      ((if s.xp then (extRightP : Int) else 0) + (if s.cp then 1 else 0) +
       (if tL_prev && s.cq then 1 else 0)) := by
    linarith
  linarith [mul_le_mul_of_nonpos_left htot_nb hWN_neg]

/-- **Master Window-Closure Contradiction (`SoundDP13.closeRight_contradiction`):**
If `dp : DP13` is sound on a closed-window frontier `F` where every unit neighbor of `F.proc`
in `M.X` lies in `F.charged ∪ F.deferred ∪ E_right` (with `E_right` containing at most `extRightP`
unaccounted external neighbors of `F.pCur`, having no neighbors in `F.proc \ {F.pCur}`!),
`F.qCur.isSome = tL_prev`, and `0 ≤ dp.closeRightScore tL_prev extRightP`, then **`False`**! -/
theorem SoundDP13.closeRight_contradiction {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    {tL_prev : Bool} {extRightP : Nat}
    (E_right : Finset Plane)
    (hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (hE_card : E_right.card ≤ extRightP)
    (hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right)
    (htL : F.qCur.isSome = tL_prev)
    (hdp : SoundDP13 F dp)
    (hge : 0 ≤ dp.closeRightScore tL_prev extRightP) : False :=
  SoundDP13.closeRight_contradiction_preSet E_right
    (fun v hv x hx hdx => Or.inl (hE_only_p v hv x hx hdx)) hE_card hcov_end htL hdp hge

/-- **Plain Boundary-Edge Step Soundness (`SoundDP13.stepPlain`):**
Advancing from `F` (assuming `F.sCur = none`, obtained by calling `SoundDP13.closeS` first)
across a plain outer-boundary edge `F.pCur → pNext` (with optional new apex `qNext`,
`merge_q` indicating `qNext = F.qCur`, chord-freeness of `pNext` & `qNext` against `F.proc`,
and `≤ ext_next` unit neighbors of `pNext` in `F.charged`) is soundly tracked by `DP13.stepPlain`! -/
theorem SoundDP13.stepPlain_preSet {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    (hsNone : F.sCur = none)
    (pNext : Plane) (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc) (hpN_not_ch : pNext ∉ F.charged)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ F.charged)
    (ext_next : Nat) (hpN_ext : (unitNbs M.X pNext ∩ (F.charged \ Sw)).card ≤ ext_next)
    (qNext : Option Plane)
    (edge_is_tri prev_q_alive merge_q : Bool)
    (htri : qNext.isSome = edge_is_tri)
    (hprevq : F.qCur.isSome = prev_q_alive)
    (hmerge_eq : merge_q = true → F.qCur = qNext)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext)
    (hqOld_dist_pN : merge_q = false → ∀ q, F.qCur = some q → dist pNext q ≠ 1)
    (hqN_sub : ∀ q', qNext = some q' →
      q' ∈ M.X ∧ q' ∉ insert pNext F.proc ∧ q' ≠ F.pCur ∧
      (merge_q = false → q' ∉ F.charged ∧ (∀ q, F.qCur = some q → q' ≠ q) ∧
        (∀ x ∈ F.proc, dist x q' = 1 → x = F.pCur)))
    (hdp : SoundDP13 F dp) :
    let ch0 : Finset Plane := F.charged \ Sw
    let chNext : Finset Plane :=
      insert F.pCur (if merge_q then ch0 else match F.qCur with | some q => insert q ch0 | none => ch0)
    SoundDP13
      { proc := insert pNext F.proc
        hproc_sub := Finset.insert_subset hpN_X F.hproc_sub
        charged := chNext
        hcharged_sub := by
          have hch0 : ch0 ⊆ M.X := Finset.sdiff_subset.trans F.hcharged_sub
          refine Finset.insert_subset (F.hproc_sub F.hp_mem) ?_
          cases merge_q with
          | true => exact hch0
          | false =>
            cases hq : F.qCur with
            | none => exact hch0
            | some q => exact Finset.insert_subset (F.hq_sub q hq).1 hch0
        pCur := pNext
        hp_mem := Finset.mem_insert_self pNext F.proc
        hp_not_ch := by
          have hpN_not_ch0 : pNext ∉ ch0 := fun h => hpN_not_ch (Finset.mem_sdiff.mp h).1
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨fun h => hpN_not_proc (h ▸ F.hp_mem), ?_⟩
          cases merge_q with
          | true => exact hpN_not_ch0
          | false =>
            cases hq : F.qCur with
            | none => exact hpN_not_ch0
            | some q =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨(hqOld_not_pN q hq).symm, hpN_not_ch0⟩
        qCur := qNext
        sCur := none
        hq_sub := fun q' hq' => by
          have hinfo := hqN_sub q' hq'
          refine ⟨hinfo.1, hinfo.2.1, ?_⟩
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨hinfo.2.2.1, ?_⟩
          cases hm : merge_q with
          | true =>
            have heq := (hmerge_eq hm).trans hq'
            exact fun h => (F.hq_sub q' heq).2.2 (Finset.mem_sdiff.mp h).1
          | false =>
            have hnf := hinfo.2.2.2 hm
            have hnf0 : q' ∉ ch0 := fun h => hnf.1 (Finset.mem_sdiff.mp h).1
            cases hq : F.qCur with
            | none => exact hnf0
            | some q =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨hnf.2.1 q hq, hnf0⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h
        preSet := Sw }
      (dp.stepPlain ext_next edge_is_tri prev_q_alive merge_q) := by
  classical
  have hdp0 : SoundDP13 F dp.closeS := by
    have hcs := hdp.closeS
    have hFeq : ({ F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by cases hs_eq : F.sCur with | none => exact F.hcharged_sub | some u => exact Finset.insert_subset (F.hs_sub u hs_eq).1 F.hcharged_sub
      hp_not_ch := by cases hs_eq : F.sCur with | none => exact F.hp_not_ch | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun hpu => (F.hs_sub u hs_eq).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩; cases hs_eq : F.sCur with | none => exact (F.hq_sub q hq).2.2 | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs_eq, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => (by cases h)
      hqs_ne := fun _ _ _ h => (by cases h) } : Frontier M) = F := by
      cases F; simp_all
    rwa [hFeq] at hcs
  intro ch0 chNext s' hgt
  rw [DP13.stepPlain, DP13.get_ofFn] at hgt ⊢
  set d0 := dp.closeS
  set evalSB : State13 × Bool → Int := fun sb =>
    let (t, sc) := DP13.stepPlainEdge sb.1 (d0.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp_n⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt ⊢
  dsimp only [evalSB] at hgt ⊢
  set res := DP13.stepPlainEdge s (d0.get s) ext_next edge_is_tri prev_q_alive merge_q xp_n with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne
    have hf : (res.1 == s') = false := Bool.eq_false_iff.mpr hne
    simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  -- Unpack `stepPlainEdge`: since `NEG < res.2`, the guard `v ≤ NEG || (s.xp && xp_n)` must be false!
  have hguard : (d0.get s ≤ NEG || (s.xp && xp_n)) = false := by
    by_contra hg
    have ht : (d0.get s ≤ NEG || (s.xp && xp_n)) = true := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, DP13.stepPlainEdge, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  have hguard_parts : ¬(d0.get s ≤ NEG) ∧ (s.xp && xp_n) = false := by
    rw [Bool.or_eq_false_iff] at hguard
    exact ⟨of_decide_eq_false hguard.1, hguard.2⟩
  have hv_gt : NEG < d0.get s := lt_of_not_ge hguard_parts.1
  have hno_adj : (s.xp && xp_n) = false := hguard_parts.2
  -- Extract concrete `T ⊆ F.proc` and `pre ⊆ openNbPlane M.X T` realizing `s` on `F`:
  obtain ⟨T, preRaw, hsub, hpreRaw, hind, hneT, hxp, hcpRaw, hcqRaw, _, _, hscRaw⟩ := hdp0 s hv_gt
  let pre : Finset Plane := preRaw ∪ (openNbPlane M.X T ∩ Sw)
  have hpre : pre ⊆ openNbPlane M.X T := Finset.union_subset hpreRaw Finset.inter_subset_left
  have hcp : F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre :=
    fun h => (hcpRaw h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hcq : ∀ q, F.qCur = some q → q ∈ openNbPlane M.X T → s.cq = true ∨ q ∈ pre :=
    fun q hq h => (hcqRaw q hq h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hsc_eq_nb : openNbPlane M.X T ∩ (ch0 ∪ pre) = openNbPlane M.X T ∩ (F.charged ∪ preRaw) := by
    ext v; simp only [ch0, pre, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, (⟨hc, _⟩ | hp | ⟨_, hw⟩)⟩
      · exact ⟨hv, Or.inl hc⟩
      · exact ⟨hv, Or.inr hp⟩
      · exact ⟨hv, Or.inl (hSw_sub hw)⟩
    · rintro ⟨hv, hc | hp⟩
      · by_cases hw : v ∈ Sw
        · exact ⟨hv, Or.inr (Or.inr ⟨hv, hw⟩)⟩
        · exact ⟨hv, Or.inl ⟨hc, hw⟩⟩
      · exact ⟨hv, Or.inr (Or.inl hp)⟩
  have hsc : d0.get s ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) := by
    rw [hsc_eq_nb]; exact hscRaw
  have hpN_not_T : pNext ∉ T := fun h => hpN_not_proc (hsub h)
  -- Express `res` explicitly without the `if` guard:
  have hres_eq :
      res =
        let sc1 : Int := d0.get s + (if xp_n then W_S + (ext_next : Int) * W_N else 0)
        let sc2 : Int := sc1 + (if !s.xp && (s.cp || xp_n) then W_N else 0)
        let sc3 : Int := sc2 + (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0)
        let new_cp : Bool := s.xp
        let new_cq : Bool :=
          if merge_q then (s.cq || s.xp || xp_n)
          else if edge_is_tri then (s.xp || xp_n)
          else false
        let new_ne : Bool := s.ne || xp_n
        let t' : State13 :=
          if !new_ne then .empty
          else if xp_n then .on new_cq false
          else .off new_cp new_cq false
        (t', sc3) := by
    simp only [hres_def, DP13.stepPlainEdge, hguard, Bool.false_eq_true, ↓reduceIte]
  -- Define `T' := if xp_n then insert pNext T else T` and `pre' := pre \ T'`!
  let T' : Finset Plane := if xp_n then insert pNext T else T
  let pre' : Finset Plane := pre \ T'
  have hT_sub_T' : T ⊆ T' := by
    cases hxn : xp_n <;> simp [T', hxn, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hvnb := hpre hv.1
    simp only [openNbPlane, Finset.mem_filter] at hvnb ⊢
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := hvnb
    exact ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hT'_sub : T' ⊆ insert pNext F.proc := by
    cases xp_n with
    | false => exact hsub.trans (Finset.subset_insert pNext F.proc)
    | true => exact Finset.insert_subset_insert pNext hsub
  have hT'_ind : IsIndepPlane T' := by
    cases hxn : xp_n with
    | false => simpa [T', hxn] using hind
    | true =>
      have hsxp_f : s.xp = false := by rw [hxn, Bool.and_true] at hno_adj; exact hno_adj
      have hp_not_T : F.pCur ∉ T := fun hpT => by have := hxp.mp hpT; simp [hsxp_f] at this
      intro x hx y hy hxy hdist1
      simp only [T', hxn, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact hxy rfl
      · have hyeq := hpN_only_p y (hsub hyT) (by rw [dist_comm]; exact hdist1)
        exact hp_not_T (hyeq ▸ hyT)
      · have hxeq := hpN_only_p x (hsub hxT) hdist1
        exact hp_not_T (hxeq ▸ hxT)
      · exact hind hxT hyT hxy hdist1
  -- Extract field properties of `s' = res.1`!
  have hs'_fields :
      (s'.ne = (s.ne || xp_n)) ∧
      (s'.xp = xp_n) ∧
      (s'.cp = if xp_n then false else if s.ne then s.xp else false) ∧
      (s'.cq = if !(s.ne || xp_n) then false else
        if merge_q then (s.cq || s.xp || xp_n) else if edge_is_tri then (s.xp || xp_n) else false) := by
    rw [← hs'_eq, hres_eq]
    dsimp only
    cases hne_b : s.ne <;> cases hxn : xp_n <;>
      simp [State13.ne, State13.xp, State13.cp, State13.cq]
  have hs_empty_xp : s.ne = false → s.xp = false ∧ s.cp = false ∧ s.cq = false := by
    intro hf; cases s <;> simp_all [State13.ne, State13.xp, State13.cp, State13.cq]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro hne'
    rw [hs'_fields.1] at hne'
    cases hxn : xp_n with
    | true => simp [T', hxn]
    | false =>
      rw [hxn, Bool.or_false] at hne'
      simpa [T', hxn] using hneT hne'
  have hT'_xp : pNext ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]
    cases hxn : xp_n <;> simp [T', hxn, hpN_not_T]
  have hT'_cp : pNext ∈ openNbPlane M.X T' → s'.cp = true ∨ pNext ∈ pre' := by
    intro hmem
    left
    simp only [openNbPlane, Finset.mem_filter] at hmem
    obtain ⟨_, hpN_not_T', x, hxT', hdxpN⟩ := hmem
    have hxn_f : xp_n = false := by
      cases hxn : xp_n with
      | false => rfl
      | true => exact absurd (by simp [T', hxn]) hpN_not_T'
    have hxT : x ∈ T := by simpa [T', hxn_f] using hxT'
    have hxeq := hpN_only_p x (hsub hxT) hdxpN
    have hp_in_T : F.pCur ∈ T := hxeq ▸ hxT
    have hsxp_t : s.xp = true := hxp.mp hp_in_T
    have hsne_t : s.ne = true := by cases s <;> simp_all [State13.xp, State13.ne]
    rw [hs'_fields.2.2.1, hxn_f, hsne_t, hsxp_t]; rfl
  have hT'_cq : ∀ q', qNext = some q' → q' ∈ openNbPlane M.X T' → s'.cq = true ∨ q' ∈ pre' := by
    intro q' hq' hmem
    simp only [openNbPlane, Finset.mem_filter] at hmem
    obtain ⟨hq'X, hq'_not_T', x, hxT', hdxq'⟩ := hmem
    by_cases hqpre : q' ∈ pre
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hqpre, hq'_not_T'⟩)
    left
    have hne_or : (s.ne || xp_n) = true := by
      cases hxn : xp_n with
      | true => simp
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        cases hsne : s.ne with
        | true => simp
        | false =>
          have hsf := hs_empty_xp hsne
          cases hm : merge_q with
          | true =>
            have hqOld : F.qCur = some q' := (hmerge_eq hm).trans hq'
            have hq_nb : q' ∈ openNbPlane M.X T := by
              simp only [openNbPlane, Finset.mem_filter]
              exact ⟨hq'X, fun h => (F.hq_sub q' hqOld).2.1 (hsub h), x, hxT, hdxq'⟩
            have hcqt := (hcq q' hqOld hq_nb).resolve_right hqpre
            simp [hsf.2.2] at hcqt
          | false =>
            have hxeq := (hqN_sub q' hq').2.2.2 hm |>.2.2 x (hsub hxT) hdxq'
            have hsxpt := hxp.mp (hxeq ▸ hxT)
            simp [hsf.1] at hsxpt
    rw [hs'_fields.2.2.2]
    simp only [hne_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hm : merge_q with
    | true =>
      simp only [↓reduceIte]
      cases hxn : xp_n with
      | true => simp
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        have hqOld : F.qCur = some q' := (hmerge_eq hm).trans hq'
        have hq_nb : q' ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hq'X, fun h => (F.hq_sub q' hqOld).2.1 (hsub h), x, hxT, hdxq'⟩
        have hcqt := (hcq q' hqOld hq_nb).resolve_right hqpre
        simp [hcqt]
    | false =>
      have hedg : edge_is_tri = true := by rw [← htri, hq']; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hedg]
      cases hxn : xp_n with
      | true => simp
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        have hxeq := (hqN_sub q' hq').2.2.2 hm |>.2.2 x (hsub hxT) hdxq'
        have hsxpt := hxp.mp (hxeq ▸ hxT)
        simp [hsxpt]
  -- Score accounting: bound `|(openNbPlane M.X T' ∩ (chNext ∪ pre'))|`!
  have hnb_ch : ((openNbPlane M.X T' ∩ (ch0 ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) + (if xp_n then (ext_next : Int) else 0) := by
    cases hxn : xp_n with
    | false =>
      have hsub_f : openNbPlane M.X T' ∩ (ch0 ∪ pre') ⊆ openNbPlane M.X T ∩ (ch0 ∪ pre) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union] at hv
        refine Finset.mem_inter.mpr ⟨by simpa [T', hxn] using hv.1, ?_⟩
        rcases hv.2 with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact_mod_cast Finset.card_le_card hsub_f
    | true =>
      simp only [↓reduceIte]
      have hsub_ch : openNbPlane M.X T' ∩ (ch0 ∪ pre') ⊆
          (openNbPlane M.X T ∩ (ch0 ∪ pre)) ∪ (unitNbs M.X pNext ∩ ch0) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union] at hv
        rcases hv.2 with hvCh | hvPre'
        · simp only [openNbPlane, Finset.mem_filter] at hv
          obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := hv.1
          simp only [T', hxn, ↓reduceIte, Finset.mem_insert] at hxT' hv_not_T'
          rcases hxT' with rfl | hxT
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩)
          · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ hvCh⟩)
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨hvX, fun h => hv_not_T' (Or.inr h), x, hxT, hdxv⟩
        · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvPre').1
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
      have hc := le_trans (Finset.card_le_card hsub_ch) (Finset.card_union_le _ _)
      exact_mod_cast le_trans hc (Nat.add_le_add_left hpN_ext _)
  -- Step-2: inserting `F.pCur` and (if `!merge_q` & `F.qCur = some q`) `q` into `F.charged ∪ pre'`:
  have hp_add : (if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then (1 : Int) else 0) ≤
      if !s.xp && (s.cp || xp_n) then 1 else 0 := by
    by_cases hpnb : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre'
    · simp only [hpnb]
      have hpnb1 := hpnb.1
      simp only [openNbPlane, Finset.mem_filter] at hpnb1
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := hpnb1
      have hp_not_pre : F.pCur ∉ pre := fun h => hpnb.2 (Finset.mem_sdiff.mpr ⟨h, hp_not_T'⟩)
      have hp_not_T : F.pCur ∉ T := fun hpT => hp_not_T' (hT_sub_T' hpT)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with
        | false => rfl
        | true => exact absurd (hxp.mpr h) hp_not_T
      cases hxn : xp_n with
      | true => simp [hsxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        have hpnbT : F.pCur ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]; exact ⟨hpX, hp_not_T, x, hxT, hdxp⟩
        have hscpt := (hcp hpnbT).resolve_right hp_not_pre
        simp [hsxp_f, hscpt]
    · simp only [hpnb]
      cases (!s.xp && (s.cp || xp_n)) <;> decide
  have hq_add : (match F.qCur with
      | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then (1 : Int) else 0
      | none => 0) ≤
      if !merge_q && prev_q_alive && (s.cq || s.xp) then 1 else 0 := by
    cases hq : F.qCur with
    | none =>
      dsimp only; cases (!merge_q && prev_q_alive && (s.cq || s.xp)) <;> decide
    | some q =>
      have hpa_t : prev_q_alive = true := by rw [← hprevq, hq]; rfl
      cases hm : merge_q with
      | true => simp
      | false =>
        by_cases hqnb : q ∈ openNbPlane M.X T' ∧ q ∉ pre'
        · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hqnb, hpa_t]
          have hqnb1 := hqnb.1
          simp only [openNbPlane, Finset.mem_filter] at hqnb1
          obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := hqnb1
          have hq_not_pre : q ∉ pre := fun h => hqnb.2 (Finset.mem_sdiff.mpr ⟨h, hq_not_T'⟩)
          have hxT : x ∈ T := by
            cases hxn : xp_n with
            | false => simpa [T', hxn] using hxT'
            | true =>
              simp only [T', hxn, ↓reduceIte, Finset.mem_insert] at hxT'
              rcases hxT' with rfl | hxT
              · exact absurd hdxq (hqOld_dist_pN hm q hq)
              · exact hxT
          have hqnbT : q ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨hqX, fun h => (F.hq_sub q hq).2.1 (hsub h), x, hxT, hdxq⟩
          have hcqt := (hcq q hq hqnbT).resolve_right hq_not_pre
          simp [hcqt]
        · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hqnb, hpa_t]
          cases (s.cq || s.xp) <;> decide
  have hch_tot : ((openNbPlane M.X T' ∩ (chNext ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch0 ∪ pre')).card : Int) +
      (if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then (1 : Int) else 0) +
      (match F.qCur with
        | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then (1 : Int) else 0
        | none => 0) := by
    let Pset : Finset Plane := if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then {F.pCur} else ∅
    let Qset : Finset Plane := match F.qCur with
      | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then {q} else ∅
      | none => ∅
    have hsub_c : openNbPlane M.X T' ∩ (chNext ∪ pre') ⊆
        (openNbPlane M.X T' ∩ (ch0 ∪ pre')) ∪ (Pset ∪ Qset) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · by_cases hvp : v ∈ pre'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
        · simp only [chNext, Finset.mem_insert] at hvCh
          rcases hvCh with rfl | hvCh'
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Pset, hvNb, hvp]))
          · cases hm : merge_q with
            | true =>
              simp only [hm, ↓reduceIte] at hvCh'
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh'⟩)
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at hvCh'
              cases hq : F.qCur with
              | none =>
                rw [hq] at hvCh'
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh'⟩)
              | some q =>
                rw [hq, Finset.mem_insert] at hvCh'
                rcases hvCh' with rfl | hvCh''
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Qset, hq, hm, hvNb, hvp]))
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh''⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
    have hc1 := Finset.card_le_card hsub_c
    have hc2 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch0 ∪ pre')) (Pset ∪ Qset)
    have hc3 := Finset.card_union_le Pset Qset
    have hPc : (Pset.card : Int) = if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then 1 else 0 := by
      by_cases h : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' <;> simp [Pset, h]
    have hQc : (Qset.card : Int) = match F.qCur with
        | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then 1 else 0
        | none => 0 := by
      cases hq : F.qCur with
      | none => simp [Qset, hq]
      | some q =>
        by_cases h : merge_q = false ∧ q ∈ openNbPlane M.X T' ∧ q ∉ pre' <;> simp [Qset, hq, h]
    have hci : ((openNbPlane M.X T' ∩ (chNext ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T' ∩ (ch0 ∪ pre')).card : Int) + (Pset.card : Int) + (Qset.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (chNext ∪ pre')).card ≤
        (openNbPlane M.X T' ∩ (ch0 ∪ pre')).card + Pset.card + Qset.card)
    linarith
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp_n then 1 else 0) := by
    cases hxn : xp_n with
    | false => simp [T', hxn]
    | true =>
      simp only [T', hxn, ↓reduceIte, Finset.card_insert_of_notMem hpN_not_T, Nat.cast_add, Nat.cast_one]
  have hT'_erase : T'.erase pNext = T := by
    cases hxn : xp_n with
    | false => simpa [T', hxn] using Finset.erase_eq_of_notMem hpN_not_T
    | true => simp [T', hxn, Finset.erase_insert hpN_not_T]
  have hpreSet' : ∀ w ∈ Sw, w ∈ openNbPlane M.X (T'.erase pNext) → w ∈ pre' := by
    intro w hw hwnb
    rw [hT'_erase] at hwnb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwnb, hw⟩), ?_⟩
    have hw_not_T : w ∉ T := (Finset.mem_filter.mp hwnb).2.1
    cases hxn : xp_n with
    | false => simpa [T', hxn] using hw_not_T
    | true =>
      simp only [T', hxn, ↓reduceIte, Finset.mem_insert, not_or]
      exact ⟨fun h => hpN_not_ch (h ▸ hSw_sub hw), hw_not_T⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, fun _ h => (by cases h), hpreSet', ?_⟩
  have hres2 : res.2 =
      d0.get s + (if xp_n then W_S + (ext_next : Int) * W_N else 0) +
      (if !s.xp && (s.cp || xp_n) then W_N else 0) +
      (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [Frontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_all : ((openNbPlane M.X T' ∩ (chNext ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) +
      (if xp_n then (ext_next : Int) else 0) +
      (if !s.xp && (s.cp || xp_n) then (1 : Int) else 0) +
      (if !merge_q && prev_q_alive && (s.cq || s.xp) then (1 : Int) else 0) := by
    linarith
  have hm_nb := mul_le_mul_of_nonpos_left hnb_all hWN
  have h1 : (if xp_n then W_S + (ext_next : Int) * W_N else 0) =
      W_S * (if xp_n then (1 : Int) else 0) + W_N * (if xp_n then (ext_next : Int) else 0) := by
    cases xp_n <;> simp [mul_comm]
  have h2 : (if !s.xp && (s.cp || xp_n) then W_N else 0) =
      W_N * (if !s.xp && (s.cp || xp_n) then (1 : Int) else 0) := by
    cases (!s.xp && (s.cp || xp_n)) <;> simp
  have h3 : (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0) =
      W_N * (if !merge_q && prev_q_alive && (s.cq || s.xp) then (1 : Int) else 0) := by
    cases (!merge_q && prev_q_alive && (s.cq || s.xp)) <;> simp
  linarith

/-- **Plain Boundary-Edge Step Soundness (`SoundDP13.stepPlain`):**
Advancing from `F` (assuming `F.sCur = none`) across a plain outer-boundary edge `F.pCur → pNext`
(`Sw = ∅` special case of `stepPlain_preSet`). -/
theorem SoundDP13.stepPlain {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    (hsNone : F.sCur = none)
    (pNext : Plane) (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc) (hpN_not_ch : pNext ∉ F.charged)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (ext_next : Nat) (hpN_ext : (unitNbs M.X pNext ∩ F.charged).card ≤ ext_next)
    (qNext : Option Plane)
    (edge_is_tri prev_q_alive merge_q : Bool)
    (htri : qNext.isSome = edge_is_tri)
    (hprevq : F.qCur.isSome = prev_q_alive)
    (hmerge_eq : merge_q = true → F.qCur = qNext)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext)
    (hqOld_dist_pN : merge_q = false → ∀ q, F.qCur = some q → dist pNext q ≠ 1)
    (hqN_sub : ∀ q', qNext = some q' →
      q' ∈ M.X ∧ q' ∉ insert pNext F.proc ∧ q' ≠ F.pCur ∧
      (merge_q = false → q' ∉ F.charged ∧ (∀ q, F.qCur = some q → q' ≠ q) ∧
        (∀ x ∈ F.proc, dist x q' = 1 → x = F.pCur)))
    (hdp : SoundDP13 F dp) :
    let chNext : Finset Plane :=
      insert F.pCur (if merge_q then F.charged else match F.qCur with | some q => insert q F.charged | none => F.charged)
    SoundDP13
      { proc := insert pNext F.proc
        hproc_sub := Finset.insert_subset hpN_X F.hproc_sub
        charged := chNext
        hcharged_sub := by
          refine Finset.insert_subset (F.hproc_sub F.hp_mem) ?_
          cases merge_q with
          | true => exact F.hcharged_sub
          | false =>
            cases hq : F.qCur with
            | none => exact F.hcharged_sub
            | some q => exact Finset.insert_subset (F.hq_sub q hq).1 F.hcharged_sub
        pCur := pNext
        hp_mem := Finset.mem_insert_self pNext F.proc
        hp_not_ch := by
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨fun h => hpN_not_proc (h ▸ F.hp_mem), ?_⟩
          cases merge_q with
          | true => exact hpN_not_ch
          | false =>
            cases hq : F.qCur with
            | none => exact hpN_not_ch
            | some q =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨(hqOld_not_pN q hq).symm, hpN_not_ch⟩
        qCur := qNext
        sCur := none
        hq_sub := fun q' hq' => by
          have hinfo := hqN_sub q' hq'
          refine ⟨hinfo.1, hinfo.2.1, ?_⟩
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨hinfo.2.2.1, ?_⟩
          cases hm : merge_q with
          | true =>
            have heq := (hmerge_eq hm).trans hq'
            exact (F.hq_sub q' heq).2.2
          | false =>
            have hnf := hinfo.2.2.2 hm
            cases hq : F.qCur with
            | none => exact hnf.1
            | some q =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨hnf.2.1 q hq, hnf.1⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (dp.stepPlain ext_next edge_is_tri prev_q_alive merge_q) := by
  have h := SoundDP13.stepPlain_preSet hsNone pNext hpN_X hpN_not_proc hpN_not_ch hpN_only_p
    ∅ (Finset.empty_subset _) ext_next (by simpa using hpN_ext) qNext edge_is_tri prev_q_alive
    merge_q htri hprevq hmerge_eq hqOld_not_pN hqOld_dist_pN hqN_sub hdp
  simpa only [Finset.sdiff_empty] using h

end Erdos1066.Lower19_72.DP
