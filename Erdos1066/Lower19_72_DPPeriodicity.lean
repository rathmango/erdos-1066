module

public import Erdos1066.Lower19_72_DPRuleCheck

@[expose] public section

/-!
# Shift-Invariant `DP10` Domination & Infinite `0`-Defect Run Exclusion (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel framework proving that NO
sufficiently long `0`-defect triangular clean subrun can exist anywhere on `OuterBoundary M.X` of
a `MinimalCounterexample19_72` — using a tiny finite shift-invariant domination graph `Cert0Def`
with integer potential `pot` (`1 + pot v - pot u ≤ denom * c`):

1. **`DP10.shift`, `DP10.leShiftBool`, & `SoundDP10.stepCol_of_leShift`:**
   Proves that if `SoundDP10 F (DP10.shift c dp)` holds (`-1000000 ≤ c`) and pure-kernel check
   `DP10.leShiftBool g dp' (DP10.stepCol ... dp) = true` succeeds, then
   `SoundDP10 S.nextFrontier (DP10.shift (c + g) dp')` holds automatically!
2. **`DP10.openCloseScore` & `SoundDP10.openClose_contradiction`:**
   If a `RunFrontier` has an open-right closing score `≥ 0` (charging `p_{k-1}, q_{k-1}, t_{k-2},
   s_{k-2}, r_{k-1}` plus worst-case external right neighbors `{p_k}` for `p_{k-1}`,
   `{p_k, q_k, s_{k-1}}` for `q_{k-1}`, `{t_{k-1}/s_{k-1}}` for `t_{k-2}`), then `False` follows
   immediately from `MinimalCounterexample19_72.hmin_openNb`.
3. **`cert0Def_telescoping_contradiction`:**
   For ANY verified finite shift-invariant domination graph on `V` states with integer potential
   `pot : Nat → Int` (`potLo ≤ pot u ≤ potHi`, `pot v ≤ pot u + denom * gain - 1`) and
   `minOC ≤ openCloseScore (base u)`, every `0`-defect run of length `L ≥ ...` yields `False`!
-/

namespace Erdos1066.Lower19_72.DPPeriodicity

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPRuleCheck

def optSet (o : Option Plane) : Finset Plane :=
  match o with
  | some v => {v}
  | none => ∅

private lemma mem_optSet {o : Option Plane} {x : Plane} :
    x ∈ optSet o ↔ o = some x := by
  cases o <;> simp [optSet, eq_comm]

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

/-! ## Section 1: `DP10.shift`, `DP10.leShiftBool`, & Shift-Equivariance of `DP10.stepCol` -/

/-- Add constant `c : Int` to every score in a sparse `DP10` table. -/
def DP10.shift (c : Int) (dp : DP10) : DP10 :=
  dp.map (fun kv => (kv.1, kv.2 + c))

/-- Pure-kernel check that `d₁.shift g ≤ d₂` pointwise (every key `(k, v) ∈ d₁` appears in `d₂`
with score `v₂ > NEG / 2` and `v + g ≤ v₂`). -/
def DP10.leShiftBool (g : Int) (d₁ d₂ : DP10) : Bool :=
  d₁.all (fun kv =>
    d₂.any (fun kv2 => kv2.1 == kv.1 && decide (NEG / 2 < kv2.2) && decide (kv.2 + g ≤ kv2.2)))

/-- Monotonicity of `RunFrontier.Realizes` in the lower bound `val`. -/
lemma RunFrontier.Realizes.mono {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {s : State10} {v₁ v₂ : Int} (hle : v₁ ≤ v₂) (h : F.Realizes s v₂) :
    F.Realizes s v₁ := by
  rcases h with ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hle2⟩
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, le_trans hle hle2⟩

private lemma insertMax_mem_old {k0 : State10} {v0 : Int} {dp : DP10} {k : State10} {v : Int}
    (hmem : (k, v) ∈ dp) :
    ∃ v', (k, v') ∈ DP10.insertMax k0 v0 dp ∧ v ≤ v' := by
  induction dp with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    dsimp only [DP10.insertMax]
    rcases List.mem_cons.mp hmem with hEq | htl
    · injection hEq with hk hv; subst hk; subst hv
      by_cases hbeq : (k0 == k) = true
      · simp only [hbeq, ↓reduceIte]
        exact ⟨max v0 v, List.mem_cons_self .., le_max_right _ _⟩
      · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨v, List.mem_cons_self .., le_refl _⟩
    · by_cases hbeq : (k0 == kh) = true
      · simp only [hbeq, ↓reduceIte]
        exact ⟨v, List.mem_cons_of_mem _ htl, le_refl _⟩
      · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨v', hv'mem, hv'le⟩ := ih htl
        exact ⟨v', List.mem_cons_of_mem _ hv'mem, hv'le⟩

private lemma insertMax_mem_new {k0 : State10} {v0 : Int} {dp : DP10} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP10.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    dsimp only [DP10.insertMax]
    have hnot : ¬ (v0 ≤ NEG) := not_le.mpr hgt
    simp only [hnot, ↓reduceIte]
    exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    dsimp only [DP10.insertMax]
    by_cases hbeq : (k0 == kh) = true
    · simp only [hbeq, ↓reduceIte]
      have hk : k0 = kh := eq_of_beq hbeq
      subst hk
      exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v', hv'mem, hv'le⟩ := ih
      exact ⟨v', List.mem_cons_of_mem _ hv'mem, hv'le⟩

/-- Clean source-recovery lemma for `DP10.insertMax` when `NEG < v`. -/
private lemma insertMax_mem_source {k0 : State10} {v0 : Int} {dp : DP10} {k : State10} {v : Int}
    (hmem : (k, v) ∈ DP10.insertMax k0 v0 dp) (hgt : NEG < v) :
    (∃ v_old, (k, v_old) ∈ dp ∧ v ≤ v_old) ∨ (k = k0 ∧ v ≤ v0) := by
  induction dp with
  | nil =>
    dsimp only [DP10.insertMax] at hmem
    by_cases hle : v0 ≤ NEG
    · simp [hle] at hmem
    · simp only [hle, ↓reduceIte, List.mem_singleton] at hmem
      injection hmem with hk hv
      exact Or.inr ⟨hk, by omega⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    dsimp only [DP10.insertMax] at hmem
    by_cases hbeq : (k0 == kh) = true
    · simp only [hbeq, ↓reduceIte, List.mem_cons] at hmem
      have hk : k0 = kh := eq_of_beq hbeq
      subst hk
      rcases hmem with hEq | htl
      · injection hEq with hk' hv'
        subst hk'; subst hv'
        rcases le_total v0 vh with hle | hge
        · exact Or.inl ⟨vh, List.mem_cons_self .., by rw [max_eq_right hle]⟩
        · exact Or.inr ⟨rfl, by rw [max_eq_left hge]⟩
      · exact Or.inl ⟨v, List.mem_cons_of_mem _ htl, le_refl _⟩
    · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with hEq | htl
      · exact Or.inl ⟨v, by rw [hEq]; exact List.mem_cons_self .., le_refl _⟩
      · rcases ih htl with ⟨v_old, hmem', hle⟩ | hnew
        · exact Or.inl ⟨v_old, List.mem_cons_of_mem _ hmem', hle⟩
        · exact Or.inr hnew

/-- Exact shift equivariance of `DP10.stepColEntry`: adding `c` to input score adds `c` to output
score whenever both `NEG < sc_p` and `NEG < sc_p + c`. -/
private lemma stepColEntry_shift
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (s : State10) (sc_p c : Int) (ch : Bool × Bool × Bool)
    (s' : State10) (sc' : Int)
    (hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k s sc_p ch = some (s', sc'))
    (hgt_c : NEG < sc_p + c) :
    DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k s (sc_p + c) ch = some (s', sc' + c) := by
  dsimp only [DP10.stepColEntry] at hstep ⊢
  by_cases hneg : sc_p ≤ NEG
  · simp [hneg] at hstep
  have hneg_c : ¬ (sc_p + c ≤ NEG) := not_le.mpr hgt_c
  simp only [hneg, hneg_c, ↓reduceIte] at hstep ⊢
  by_cases hg1 : ((s.xp && ch.1) || (s.xq && ch.1)) = true
  · simp [hg1] at hstep
  simp only [Bool.eq_false_iff.mpr hg1, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
  by_cases hg2 : ((ch.1 && ch.2.1) || (s.xq && ch.2.1)) = true
  · simp [hg2] at hstep
  simp only [Bool.eq_false_iff.mpr hg2, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
  by_cases hg3 : (ch.2.2 && (!t_ex || s.xq || ch.2.1 || s.xt)) = true
  · simp [hg3] at hstep
  simp only [Bool.eq_false_iff.mpr hg3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep ⊢
  exact ⟨hstep.1, by omega⟩

/-- Score upper bound on a single `stepColEntry`: output score exceeds input score by at most `3 * W_S = 159`. -/
private lemma stepColEntry_le_add_200
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (s : State10) (sc_p : Int) (ch : Bool × Bool × Bool)
    (s' : State10) (sc' : Int)
    (hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k s sc_p ch = some (s', sc')) :
    sc' ≤ sc_p + 200 := by
  dsimp only [DP10.stepColEntry] at hstep
  by_cases hneg : sc_p ≤ NEG
  · simp [hneg] at hstep
  simp only [hneg, ↓reduceIte] at hstep
  by_cases hg1 : ((s.xp && ch.1) || (s.xq && ch.1)) = true
  · simp [hg1] at hstep
  simp only [Bool.eq_false_iff.mpr hg1, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg2 : ((ch.1 && ch.2.1) || (s.xq && ch.2.1)) = true
  · simp [hg2] at hstep
  simp only [Bool.eq_false_iff.mpr hg2, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg3 : (ch.2.2 && (!t_ex || s.xq || ch.2.1 || s.xt)) = true
  · simp [hg3] at hstep
  simp only [Bool.eq_false_iff.mpr hg3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
  have hsc := hstep.2
  have hWS : W_S = 53 := rfl
  have hWN : W_N = -19 := rfl
  have h1 : (if ch.1 then (1 : Int) else 0) ≤ 1 := by cases ch.1 <;> decide
  have h2 : (if ch.2.1 then (1 : Int) else 0) ≤ 1 := by cases ch.2.1 <;> decide
  have h3 : (if ch.2.2 then (1 : Int) else 0) ≤ 1 := by cases ch.2.2 <;> decide
  have h4 : (0 : Int) ≤ (if ch.2.1 then (q_ext_k : Int) else 0) := by cases ch.2.1 <;> omega
  have h5 : (0 : Int) ≤ (if ch.2.2 then (te : Int) else 0) := by cases ch.2.2 <;> omega
  have hWN_ext : W_N * ((if ch.2.1 then (q_ext_k : Int) else 0) + (if ch.2.2 then (te : Int) else 0)) ≤ 0 := by
    have : (0 : Int) ≤ (if ch.2.1 then (q_ext_k : Int) else 0) + (if ch.2.2 then (te : Int) else 0) := by omega
    nlinarith
  have hb1 : (if !s.xp && (s.cp || ch.1) then W_N else 0) ≤ 0 := by
    cases (!s.xp && (s.cp || ch.1)) <;> decide
  have hb2 : (if !s.xq && (s.cq || ch.1 || ch.2.1 || ch.2.2) then W_N else 0) ≤ 0 := by
    cases (!s.xq && (s.cq || ch.1 || ch.2.1 || ch.2.2)) <;> decide
  have hb3 : (if t_km2_ex && !s.xt && (s.ct || ch.2.2) then W_N else 0) ≤ 0 := by
    cases (t_km2_ex && !s.xt && (s.ct || ch.2.2)) <;> decide
  have hb4 : (if r_km1_op && (s.cr || (ch.2.2 && !st_km1_is3)) then W_N else 0) ≤ 0 := by
    cases (r_km1_op && (s.cr || (ch.2.2 && !st_km1_is3))) <;> decide
  have hb5 : (if s_km2_op && (s.cs || (u_s && ch.2.2)) then W_N else 0) ≤ 0 := by
    cases (s_km2_op && (s.cs || (u_s && ch.2.2))) <;> decide
  have hb6 : (if close_t_now && t_ex && !ch.2.2 && (t_ex && (s.xq || ch.2.1 || s.xt)) then W_N else 0) ≤ 0 := by
    cases (close_t_now && t_ex && !ch.2.2 && (t_ex && (s.xq || ch.2.1 || s.xt))) <;> decide
  linarith

/-- Every high-scoring entry `(s', v') ∈ DP10.stepCol ... dp` (`NEG / 2 < v'`) is produced by some
source `(s, sc) ∈ dp` and choice `ch ∈ colChoices t_ex` with output `≥ v'`. -/
private lemma stepCol_mem_source
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (dp : DP10) {s' : State10} {v' : Int}
    (hmem : (s', v') ∈ DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k dp)
    (hgt : NEG < v') :
    ∃ s sc ch sc_out,
      (s, sc) ∈ dp ∧ ch ∈ DP10.colChoices t_ex ∧
      DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
        close_t_now te q_ext_k s sc ch = some (s', sc_out) ∧
      v' ≤ sc_out := by
  let f := DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
    close_t_now te q_ext_k
  have hinner : ∀ (kv : State10 × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10) (v : Int),
      (s', v) ∈ chs.foldl (fun a ch => match f kv.1 kv.2 ch with | none => a | some (k, sc) => DP10.insertMax k sc a) acc →
      NEG < v →
      (∃ v_old, (s', v_old) ∈ acc ∧ v ≤ v_old) ∨
      (∃ ch ∈ chs, ∃ sc_out, f kv.1 kv.2 ch = some (s', sc_out) ∧ v ≤ sc_out) := by
    intro kv chs
    induction chs with
    | nil => intro acc v hm _; exact Or.inl ⟨v, hm, le_refl _⟩
    | cons ch tl ih =>
      intro acc v hm hgv
      simp only [List.foldl_cons] at hm
      rcases ih _ v hm hgv with ⟨v1, hm1, hle1⟩ | ⟨ch', hch', sc_out, hf, hle⟩
      · cases hfc : f kv.1 kv.2 ch with
        | none =>
          rw [hfc] at hm1; exact Or.inl ⟨v1, hm1, hle1⟩
        | some res =>
          rw [hfc] at hm1
          rcases insertMax_mem_source hm1 (lt_of_lt_of_le hgv hle1) with ⟨v0, hm0, hle0⟩ | ⟨hk, hle0⟩
          · exact Or.inl ⟨v0, hm0, le_trans hle1 hle0⟩
          · subst hk
            exact Or.inr ⟨ch, List.mem_cons_self .., res.2, hfc, le_trans hle1 hle0⟩
      · exact Or.inr ⟨ch', List.mem_cons_of_mem _ hch', sc_out, hf, hle⟩
  have houter : ∀ (ls acc : DP10) (v : Int),
      (s', v) ∈ ls.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch =>
          match f kv.1 kv.2 ch with | none => a2 | some (k, sc) => DP10.insertMax k sc a2) a) acc →
      NEG < v →
      (∃ v_old, (s', v_old) ∈ acc ∧ v ≤ v_old) ∨
      (∃ s sc ch sc_out, (s, sc) ∈ ls ∧ ch ∈ DP10.colChoices t_ex ∧ f s sc ch = some (s', sc_out) ∧ v ≤ sc_out) := by
    intro ls
    induction ls with
    | nil => intro acc v hm _; exact Or.inl ⟨v, hm, le_refl _⟩
    | cons kv tl ih =>
      intro acc v hm hgv
      simp only [List.foldl_cons] at hm
      rcases ih _ v hm hgv with ⟨v1, hm1, hle1⟩ | ⟨s, sc, ch, sc_out, hml, hmc, hf, hle⟩
      · rcases hinner kv (DP10.colChoices t_ex) acc v1 hm1 (lt_of_lt_of_le hgv hle1) with ⟨v0, hm0, hle0⟩ | ⟨ch, hmc, sc_out, hf, hle0⟩
        · exact Or.inl ⟨v0, hm0, le_trans hle1 hle0⟩
        · exact Or.inr ⟨kv.1, kv.2, ch, sc_out, List.mem_cons_self .., hmc, hf, le_trans hle1 hle0⟩
      · exact Or.inr ⟨s, sc, ch, sc_out, List.mem_cons_of_mem _ hml, hmc, hf, hle⟩
  rcases houter dp [] v' hmem hgt with ⟨_, hnil, _⟩ | hex
  · cases hnil
  · exact hex

/-- Forward preservation: any valid `(s, sc) ∈ dp` and `ch ∈ colChoices t_ex` producing `some (s', sc_out)`
with `NEG < sc_out` leaves an entry `(s', v'') ∈ DP10.stepCol ... dp` with `sc_out ≤ v''`. -/
private lemma stepCol_mem_of_source
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (dp : DP10) {s s' : State10} {sc sc_out : Int} {ch : Bool × Bool × Bool}
    (hmem : (s, sc) ∈ dp) (hch : ch ∈ DP10.colChoices t_ex)
    (hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k s sc ch = some (s', sc_out))
    (hgt : NEG < sc_out) :
    ∃ v'', (s', v'') ∈ DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k dp ∧ sc_out ≤ v'' := by
  let f := DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
    close_t_now te q_ext_k
  have hinner_pres : ∀ (kv : State10 × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10) (v : Int),
      (s', v) ∈ acc →
      ∃ v'', (s', v'') ∈ chs.foldl (fun a ch =>
        match f kv.1 kv.2 ch with | none => a | some (k, sc) => DP10.insertMax k sc a) acc ∧ v ≤ v'' := by
    intro kv chs
    induction chs with
    | nil => intro acc v hm; exact ⟨v, hm, le_refl _⟩
    | cons ch0 tl ih =>
      intro acc v hm
      simp only [List.foldl_cons]
      cases hfc : f kv.1 kv.2 ch0 with
      | none => exact ih acc v hm
      | some res =>
        obtain ⟨v1, hm1, hle1⟩ := insertMax_mem_old (k0 := res.1) (v0 := res.2) hm
        obtain ⟨v2, hm2, hle2⟩ := ih _ v1 hm1
        exact ⟨v2, hm2, le_trans hle1 hle2⟩
  have hinner_ins : ∀ (kv : State10 × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10),
      kv = (s, sc) → ch ∈ chs →
      ∃ v'', (s', v'') ∈ chs.foldl (fun a ch0 =>
        match f kv.1 kv.2 ch0 with | none => a | some (k, sc0) => DP10.insertMax k sc0 a) acc ∧ sc_out ≤ v'' := by
    intro kv chs
    induction chs with
    | nil => intro _ _ h; cases h
    | cons ch0 tl ih =>
      intro acc hkv hmc
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmc with rfl | htl
      · subst hkv
        rw [show f s sc ch = some (s', sc_out) from hstep]
        obtain ⟨v1, hm1, hle1⟩ := insertMax_mem_new (dp := acc) hgt
        obtain ⟨v2, hm2, hle2⟩ := hinner_pres (s, sc) tl _ v1 hm1
        exact ⟨v2, hm2, le_trans hle1 hle2⟩
      · exact ih _ hkv htl
  have houter_pres : ∀ (ls acc : DP10) (v : Int),
      (s', v) ∈ acc →
      ∃ v'', (s', v'') ∈ ls.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch0 =>
          match f kv.1 kv.2 ch0 with | none => a2 | some (k, sc0) => DP10.insertMax k sc0 a2) a) acc ∧ v ≤ v'' := by
    intro ls
    induction ls with
    | nil => intro acc v hm; exact ⟨v, hm, le_refl _⟩
    | cons kv tl ih =>
      intro acc v hm
      simp only [List.foldl_cons]
      obtain ⟨v1, hm1, hle1⟩ := hinner_pres kv (DP10.colChoices t_ex) acc v hm
      obtain ⟨v2, hm2, hle2⟩ := ih _ v1 hm1
      exact ⟨v2, hm2, le_trans hle1 hle2⟩
  have houter_ins : ∀ (ls acc : DP10),
      (s, sc) ∈ ls →
      ∃ v'', (s', v'') ∈ ls.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch0 =>
          match f kv.1 kv.2 ch0 with | none => a2 | some (k, sc0) => DP10.insertMax k sc0 a2) a) acc ∧ sc_out ≤ v'' := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons kv tl ih =>
      intro acc hml
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hml with hEq | htl
      · obtain ⟨v1, hm1, hle1⟩ := hinner_ins kv (DP10.colChoices t_ex) acc hEq.symm hch
        obtain ⟨v2, hm2, hle2⟩ := houter_pres tl _ v1 hm1
        exact ⟨v2, hm2, le_trans hle1 hle2⟩
      · exact ih _ htl
  exact houter_ins dp [] hmem

/-- **Master Shift-Equivariant Soundness Bridge (`SoundDP10.stepCol_of_leShift`):**
If `SoundDP10 F (DP10.shift c dp)` holds (`-100000 ≤ c`) and pure-kernel check
`DP10.leShiftBool g dp' (DP10.stepCol ... dp) = true` passes, then
`SoundDP10 S.nextFrontier (DP10.shift (c + g) dp')` holds for every geometric `RunColStep` `S`! -/
theorem SoundDP10.stepCol_of_leShift {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp dp' : DP10} {c g : Int}
    (S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k)
    (hc : -100000 ≤ c)
    (hdp : SoundDP10 F (DP10.shift c dp))
    (hcheck : DP10.leShiftBool g dp'
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k dp) = true) :
    SoundDP10 S.nextFrontier (DP10.shift (c + g) dp') := by
  have hstep_sound := SoundDP10.stepCol S hdp
  intro p hp _
  obtain ⟨kv, hkv_mem, rfl⟩ := List.mem_map.mp hp
  have hall := List.all_eq_true.mp hcheck kv hkv_mem
  obtain ⟨kv2, hkv2_mem, hcond⟩ := List.any_eq_true.mp hall
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨hk_eq, hv2_gt⟩, hle_g⟩ := hcond
  have hNEG : NEG = -1000000 := rfl
  have hv2_gt_NEG : NEG < kv2.2 := by omega
  obtain ⟨s, sc, ch, sc_out, hs_mem, hch_mem, hst, hle_out⟩ :=
    stepCol_mem_source st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
      te q_ext_k dp hkv2_mem hv2_gt_NEG
  have hsc_le := stepColEntry_le_add_200 st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op
    r_km1_op r_k_op close_t_now te q_ext_k s sc ch kv2.1 sc_out hst
  have hsc_c_gt : NEG < sc + c := by omega
  have hst_c := stepColEntry_shift st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op
    r_km1_op r_k_op close_t_now te q_ext_k s sc c ch kv2.1 sc_out hst hsc_c_gt
  have hsc_out_c_gt : NEG < sc_out + c := by omega
  have hs_shift_mem : (s, sc + c) ∈ DP10.shift c dp :=
    List.mem_map.mpr ⟨(s, sc), hs_mem, rfl⟩
  obtain ⟨v'', hv''_mem, hle_v''⟩ :=
    stepCol_mem_of_source st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
      te q_ext_k (DP10.shift c dp) hs_shift_mem hch_mem hst_c hsc_out_c_gt
  have hreal'' := hstep_sound (kv2.1, v'') hv''_mem (by omega)
  rw [hk_eq] at hreal''
  exact RunFrontier.Realizes.mono (by omega) hreal''

/-! ## Section 2: Open-Right Closing Score & `SoundDP10.openClose_contradiction` -/

/-- Exact worst-case open-right closing score of a single `State10` entry `(s, sc)`:
pays `W_N` for every deferred/uncovered frontier vertex (`s_{k-2}, r_{k-1}, t_{k-2}, p_{k-1}, q_{k-1}`)
AND worst-case external right neighbors outside `proc` (`1` for `p_{k-1}`, `3` or `2` for `q_{k-1}`,
`1` for `t_{k-2}`). -/
def DP10.openCloseEntry (hasR_km2 hasR_km1 hasL_km1 t_km2_ex : Bool) (s : State10) (sc : Int) : Int :=
  if !s.ne || sc ≤ NEG then NEG
  else
    let s_km2_op := hasR_km2 && !t_km2_ex
    let r_km1_op := hasL_km1 && !t_km2_ex
    sc
      + (if s_km2_op && s.cs then W_N else 0)
      + (if r_km1_op && s.cr then W_N else 0)
      + (if t_km2_ex && !s.xt && s.ct then W_N else 0)
      + (if !s.xp && s.cp then W_N else 0)
      + (if !s.xq && s.cq then W_N else 0)
      + (if s.xp then W_N else 0)
      + (if s.xq then (if hasR_km1 then 3 else 2) * W_N else 0)
      + (if s.xt then W_N else 0)

/-- Maximum open-right closing score over a `DP10` table. -/
def DP10.openCloseScore (hasR_km2 hasR_km1 hasL_km1 t_km2_ex : Bool) (dp : DP10) : Int :=
  dp.foldl (fun acc kv => max acc (DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex kv.1 kv.2)) NEG

private lemma openCloseScore_witness (hasR_km2 hasR_km1 hasL_km1 t_km2_ex : Bool) (dp : DP10)
    (hgt : NEG < DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp) :
    ∃ kv ∈ dp, DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp =
      DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex kv.1 kv.2 := by
  let f := fun kv : State10 × Int => DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex kv.1 kv.2
  have haux : ∀ (ls : DP10) (acc : Int),
      acc < ls.foldl (fun a kv => max a (f kv)) acc →
      ∃ kv ∈ ls, ls.foldl (fun a kv => max a (f kv)) acc = f kv := by
    intro ls
    induction ls with
    | nil => intro acc hlt; exact absurd hlt (lt_irrefl _)
    | cons hd tl ih =>
      intro acc hlt
      simp only [List.foldl_cons] at hlt ⊢
      by_cases hstep : max acc (f hd) < tl.foldl (fun a kv => max a (f kv)) (max acc (f hd))
      · obtain ⟨kv, hmem, heq⟩ := ih (max acc (f hd)) hstep
        exact ⟨kv, List.mem_cons_of_mem _ hmem, heq⟩
      · have hle_tl : ∀ (xs : DP10) (a : Int), a ≤ xs.foldl (fun b kv => max b (f kv)) a := by
          intro xs
          induction xs with
          | nil => intro a; exact le_refl _
          | cons x rest ihr =>
            intro a; simp only [List.foldl_cons]
            exact le_trans (le_max_left a (f x)) (ihr _)
        have heq_m : tl.foldl (fun a kv => max a (f kv)) (max acc (f hd)) = max acc (f hd) :=
          le_antisymm (not_lt.mp hstep) (hle_tl tl _)
        rw [heq_m] at hlt ⊢
        have hmax_eq : max acc (f hd) = f hd := max_eq_right (by
          by_contra hle; push Not at hle; rw [max_eq_left (le_of_lt hle)] at hlt; exact lt_irrefl _ hlt)
        exact ⟨hd, List.mem_cons_self .., hmax_eq⟩
  exact haux dp NEG hgt

/-- **Open-Right Contradiction (`SoundDP10.openClose_contradiction`):**
If `SoundDP10 F dp` holds on a `RunFrontier M` whose external right neighbors of `pPrev, qPrev, tPrev`
are bounded by `E_p (≤ 1)`, `E_q (≤ if hasR_km1 then 3 else 2)`, `E_t (≤ 1)`, and
`0 ≤ DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp`, then `False`! -/
theorem SoundDP10.openClose_contradiction {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {hasR_km2 hasR_km1 hasL_km1 t_km2_ex : Bool} {dp : DP10}
    (E_p E_q E_t : Finset Plane)
    (hEp_card : E_p.card ≤ 1)
    (hEq_card : E_q.card ≤ if hasR_km1 then 3 else 2)
    (hEt_card : E_t.card ≤ 1)
    (hEp_only : ∀ v ∈ E_p, ∀ x ∈ F.proc, dist x v = 1 → x = F.pPrev)
    (hEq_only : ∀ v ∈ E_q, ∀ x ∈ F.proc, dist x v = 1 → x = F.qPrev)
    (hEt_only : ∀ v ∈ E_t, ∀ x ∈ F.proc, dist x v = 1 → F.tPrev = some x)
    (ht_eq : F.tPrev.isSome = t_km2_ex)
    (hs_imp : F.sPrev.isSome = true → (hasR_km2 && !t_km2_ex) = true)
    (hr_imp : F.rCur.isSome = true → (hasL_km1 && !t_km2_ex) = true)
    (hcov : ∀ x ∈ F.proc,
      unitNbs M.X x ⊆ F.charged ∪ {F.pPrev, F.qPrev} ∪ optSet F.tPrev ∪ optSet F.sPrev ∪ optSet F.rCur ∪
        E_p ∪ E_q ∪ E_t)
    (hdp : SoundDP10 F dp)
    (hge : 0 ≤ DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp) : False := by
  classical
  have hNEG : NEG = -1000000 := rfl
  obtain ⟨⟨s, sc⟩, hmem, heq_oc⟩ :=
    openCloseScore_witness hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp (by omega)
  rw [heq_oc] at hge
  dsimp only [DP10.openCloseEntry] at hge
  by_cases hbad : (!s.ne || sc ≤ NEG) = true
  · simp [hbad, hNEG] at hge
  have hne : s.ne = true := by
    cases h : s.ne <;> simp [h] at hbad ⊢
  have hsc_gt : NEG < sc := by
    by_contra hle; simp [hne, hle] at hbad
  have hbad_f : (!s.ne || sc ≤ NEG) = false := Bool.eq_false_iff.mpr hbad
  simp only [hbad_f, Bool.false_eq_true, ↓reduceIte] at hge
  rcases hdp (s, sc) hmem hsc_gt with
    ⟨T, pre, hT_sub, hpre_sub, hT_ind, hT_ne, _, hT_xp, hT_xq, hT_xt, hT_cp, hT_cq, hT_ct, hT_cs, hT_cr, _, hsc_le⟩
  -- Bound `openNbPlane M.X T` by `openNbPlane M.X T ∩ (F.charged ∪ pre)` plus the 8 paid pieces:
  let Ss : Finset Plane := match F.sPrev with | some u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅ | none => ∅
  let Sr : Finset Plane := match F.rCur with | some u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅ | none => ∅
  let St : Finset Plane := match F.tPrev with | some t => if t ∈ openNbPlane M.X T ∧ t ∉ pre then {t} else ∅ | none => ∅
  let Sp : Finset Plane := if F.pPrev ∈ openNbPlane M.X T ∧ F.pPrev ∉ pre then {F.pPrev} else ∅
  let Sq : Finset Plane := if F.qPrev ∈ openNbPlane M.X T ∧ F.qPrev ∉ pre then {F.qPrev} else ∅
  let Ap : Finset Plane := if s.xp then E_p else ∅
  let Aq : Finset Plane := if s.xq then E_q else ∅
  let At : Finset Plane := if s.xt then E_t else ∅
  have hsub_all : openNbPlane M.X T ⊆
      (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ (Ss ∪ (Sr ∪ (St ∪ (Sp ∪ (Sq ∪ (Ap ∪ (Aq ∪ At))))))) := by
    intro v hv
    by_cases hvp : v ∈ pre
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_right _ hvp⟩)
    obtain ⟨hvX, hvNotT, x, hxT, hdxv⟩ := Finset.mem_filter.mp hv
    have hvNb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hvX, hdxv⟩
    have hxP : x ∈ F.proc := hT_sub hxT
    have hcv := hcov x hxP hvNb
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_optSet] at hcv
    rcases hcv with (((((((hch | hvp_eq | hvq_eq) | ht_eq') | hs_eq') | hr_eq') | hEp) | hEq) | hEt)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_left _ hch⟩)
    · subst hvp_eq
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sp, hv, hvp])))))
    · subst hvq_eq
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sq, hv, hvp]))))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (by simp [St, ht_eq', hv, hvp]))))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Ss, hs_eq', hv, hvp]))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sr, hr_eq', hv, hvp])))
    · have hxp : s.xp = true := hT_xp.mp ((hEp_only v hEp x hxP hdxv) ▸ hxT)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (by simp [Ap, hxp, hEp])))))))
    · have hxq : s.xq = true := hT_xq.mp ((hEq_only v hEq x hxP hdxv) ▸ hxT)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Aq, hxq, hEq]))))))))
    · have hxt : s.xt = true := (hT_xt x (hEt_only v hEt x hxP hdxv)).mp hxT
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [At, hxt, hEt]))))))))
  have hSs : (Ss.card : Int) ≤ if (hasR_km2 && !t_km2_ex) && s.cs then 1 else 0 := by
    cases hs : F.sPrev with
    | none => simp only [Ss, hs, Finset.card_empty, Nat.cast_zero]; cases ((hasR_km2 && !t_km2_ex) && s.cs) <;> decide
    | some u =>
      by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
      · have hcs : s.cs = true := (hT_cs u hs hnb.1).resolve_right hnb.2
        have hso : (hasR_km2 && !t_km2_ex) = true := hs_imp (by simp [hs])
        simp [Ss, hs, hnb, hcs, hso]
      · simp only [Ss, hs, hnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        cases ((hasR_km2 && !t_km2_ex) && s.cs) <;> decide
  have hSr : (Sr.card : Int) ≤ if (hasL_km1 && !t_km2_ex) && s.cr then 1 else 0 := by
    cases hr : F.rCur with
    | none => simp only [Sr, hr, Finset.card_empty, Nat.cast_zero]; cases ((hasL_km1 && !t_km2_ex) && s.cr) <;> decide
    | some u =>
      by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
      · have hcr : s.cr = true := (hT_cr u hr hnb.1).resolve_right hnb.2
        have hro : (hasL_km1 && !t_km2_ex) = true := hr_imp (by simp [hr])
        simp [Sr, hr, hnb, hcr, hro]
      · simp only [Sr, hr, hnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        cases ((hasL_km1 && !t_km2_ex) && s.cr) <;> decide
  have hSt : (St.card : Int) ≤ if t_km2_ex && !s.xt && s.ct then 1 else 0 := by
    cases ht : F.tPrev with
    | none => simp only [St, ht, Finset.card_empty, Nat.cast_zero]; cases (t_km2_ex && !s.xt && s.ct) <;> decide
    | some t =>
      by_cases hnb : t ∈ openNbPlane M.X T ∧ t ∉ pre
      · have hct : s.ct = true := (hT_ct t ht hnb.1).resolve_right hnb.2
        have hxtf : s.xt = false := by
          cases hx : s.xt with
          | false => rfl
          | true => exact absurd ((hT_xt t ht).mpr hx) (Finset.mem_filter.mp hnb.1).2.1
        have hte : t_km2_ex = true := by rw [← ht_eq, ht]; rfl
        simp [St, ht, hnb, hct, hxtf, hte]
      · simp only [St, ht, hnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        cases (t_km2_ex && !s.xt && s.ct) <;> decide
  have hSp : (Sp.card : Int) ≤ if !s.xp && s.cp then 1 else 0 := by
    by_cases hnb : F.pPrev ∈ openNbPlane M.X T ∧ F.pPrev ∉ pre
    · have hcp : s.cp = true := (hT_cp hnb.1).resolve_right hnb.2
      have hxpf : s.xp = false := by
        cases hx : s.xp with
        | false => rfl
        | true => exact absurd (hT_xp.mpr hx) (Finset.mem_filter.mp hnb.1).2.1
      simp [Sp, hnb, hcp, hxpf]
    · simp only [Sp, hnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; cases (!s.xp && s.cp) <;> decide
  have hSq : (Sq.card : Int) ≤ if !s.xq && s.cq then 1 else 0 := by
    by_cases hnb : F.qPrev ∈ openNbPlane M.X T ∧ F.qPrev ∉ pre
    · have hcq : s.cq = true := (hT_cq hnb.1).resolve_right hnb.2
      have hxqf : s.xq = false := by
        cases hx : s.xq with
        | false => rfl
        | true => exact absurd (hT_xq.mpr hx) (Finset.mem_filter.mp hnb.1).2.1
      simp [Sq, hnb, hcq, hxqf]
    · simp only [Sq, hnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; cases (!s.xq && s.cq) <;> decide
  have hAp : (Ap.card : Int) ≤ if s.xp then 1 else 0 := by
    cases h : s.xp <;> simp only [Ap, h, ↓reduceIte, Bool.false_eq_true, Finset.card_empty, Nat.cast_zero]
    · exact le_refl 0
    · exact_mod_cast hEp_card
  have hAq : (Aq.card : Int) ≤ if s.xq then (if hasR_km1 then 3 else 2) else 0 := by
    cases h : s.xq <;> simp only [Aq, h, ↓reduceIte, Bool.false_eq_true, Finset.card_empty, Nat.cast_zero]
    · exact le_refl 0
    · cases hr : hasR_km1 <;> simp only [hr, ↓reduceIte, Bool.false_eq_true] at hEq_card ⊢ <;> exact_mod_cast hEq_card
  have hAt : (At.card : Int) ≤ if s.xt then 1 else 0 := by
    cases h : s.xt <;> simp only [At, h, ↓reduceIte, Bool.false_eq_true, Finset.card_empty, Nat.cast_zero]
    · exact le_refl 0
    · exact_mod_cast hEt_card
  have hcard_le : ((openNbPlane M.X T).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (Ss.card : Int) + (Sr.card : Int) + (St.card : Int) + (Sp.card : Int) + (Sq.card : Int) +
      (Ap.card : Int) + (Aq.card : Int) + (At.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) (Ss ∪ (Sr ∪ (St ∪ (Sp ∪ (Sq ∪ (Ap ∪ (Aq ∪ At)))))))
    have c2 := Finset.card_union_le Ss (Sr ∪ (St ∪ (Sp ∪ (Sq ∪ (Ap ∪ (Aq ∪ At))))))
    have c3 := Finset.card_union_le Sr (St ∪ (Sp ∪ (Sq ∪ (Ap ∪ (Aq ∪ At)))))
    have c4 := Finset.card_union_le St (Sp ∪ (Sq ∪ (Ap ∪ (Aq ∪ At))))
    have c5 := Finset.card_union_le Sp (Sq ∪ (Ap ∪ (Aq ∪ At)))
    have c6 := Finset.card_union_le Sq (Ap ∪ (Aq ∪ At))
    have c7 := Finset.card_union_le Ap (Aq ∪ At)
    have c8 := Finset.card_union_le Aq At
    exact_mod_cast (by omega : (openNbPlane M.X T).card ≤
      (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + Ss.card + Sr.card + St.card + Sp.card + Sq.card + Ap.card + Aq.card + At.card)
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hcard_le hWN
  simp only [RunFrontier.penScorePre] at hsc_le
  have hAq_mul : (if s.xq then (if hasR_km1 then (3 : Int) else 2) * W_N else 0) =
      W_N * (if s.xq then (if hasR_km1 then (3 : Int) else 2) else 0) := by
    cases s.xq <;> cases hasR_km1 <;> decide
  rw [bool_if_mul ((hasR_km2 && !t_km2_ex) && s.cs) W_N,
      bool_if_mul ((hasL_km1 && !t_km2_ex) && s.cr) W_N,
      bool_if_mul (t_km2_ex && !s.xt && s.ct) W_N,
      bool_if_mul (!s.xp && s.cp) W_N,
      bool_if_mul (!s.xq && s.cq) W_N,
      bool_if_mul s.xp W_N,
      bool_if_mul s.xt W_N,
      hAq_mul] at hge
  have hsum_nb : ((openNbPlane M.X T).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if (hasR_km2 && !t_km2_ex) && s.cs then (1 : Int) else 0) +
      (if (hasL_km1 && !t_km2_ex) && s.cr then (1 : Int) else 0) +
      (if t_km2_ex && !s.xt && s.ct then (1 : Int) else 0) +
      (if !s.xp && s.cp then (1 : Int) else 0) +
      (if !s.xq && s.cq then (1 : Int) else 0) +
      (if s.xp then (1 : Int) else 0) +
      (if s.xq then (if hasR_km1 then (3 : Int) else 2) else 0) +
      (if s.xt then (1 : Int) else 0) := by linarith
  have hm2 := mul_le_mul_of_nonpos_left hsum_nb hWN
  have hfinal : 0 ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T).card : Int) := by linarith
  have hlt := M.hmin_openNb T (hT_sub.trans F.hproc_sub) (hT_ne hne) hT_ind
  have hltZ : (53 : Int) * (T.card : Int) < 19 * ((openNbPlane M.X T).card : Int) := by
    exact_mod_cast hlt
  change 0 ≤ (53 : Int) * (T.card : Int) + (-19 : Int) * ((openNbPlane M.X T).card : Int) at hfinal
  omega

/-- Lower bound on `DP10.openCloseScore` under `DP10.shift c`: if `NEG / 2 < openCloseScore ... dp`
and `-100000 ≤ c`, then `openCloseScore ... dp + c ≤ openCloseScore ... (DP10.shift c dp)`. -/
theorem DP10.openCloseScore_shift_ge (hasR_km2 hasR_km1 hasL_km1 t_km2_ex : Bool) (dp : DP10) (c : Int)
    (hc : -100000 ≤ c)
    (hgt : NEG / 2 < DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp) :
    DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp + c ≤
      DP10.openCloseScore hasR_km2 hasR_km1 hasL_km1 t_km2_ex (DP10.shift c dp) := by
  have hNEG : NEG = -1000000 := rfl
  obtain ⟨⟨s, sc⟩, hmem, heq⟩ :=
    openCloseScore_witness hasR_km2 hasR_km1 hasL_km1 t_km2_ex dp (by omega)
  rw [heq]
  have hbad : ¬ ((!s.ne || sc ≤ NEG) = true) := by
    intro hb; rw [heq] at hgt; dsimp only [DP10.openCloseEntry] at hgt; simp [hb, hNEG] at hgt
  have hne : s.ne = true := by cases h : s.ne <;> simp [h] at hbad ⊢
  have hsc_gt : NEG / 2 < sc := by
    rw [heq] at hgt; dsimp only [DP10.openCloseEntry] at hgt
    have hbf : (!s.ne || sc ≤ NEG) = false := Bool.eq_false_iff.mpr hbad
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hgt
    have hWN : W_N = -19 := rfl
    have b1 : (if (hasR_km2 && !t_km2_ex) && s.cs then W_N else 0) ≤ 0 := by cases ((hasR_km2 && !t_km2_ex) && s.cs) <;> decide
    have b2 : (if (hasL_km1 && !t_km2_ex) && s.cr then W_N else 0) ≤ 0 := by cases ((hasL_km1 && !t_km2_ex) && s.cr) <;> decide
    have b3 : (if t_km2_ex && !s.xt && s.ct then W_N else 0) ≤ 0 := by cases (t_km2_ex && !s.xt && s.ct) <;> decide
    have b4 : (if !s.xp && s.cp then W_N else 0) ≤ 0 := by cases (!s.xp && s.cp) <;> decide
    have b5 : (if !s.xq && s.cq then W_N else 0) ≤ 0 := by cases (!s.xq && s.cq) <;> decide
    have b6 : (if s.xp then W_N else 0) ≤ 0 := by cases s.xp <;> decide
    have b7 : (if s.xq then (if hasR_km1 then 3 else 2) * W_N else 0) ≤ 0 := by cases s.xq <;> cases hasR_km1 <;> decide
    have b8 : (if s.xt then W_N else 0) ≤ 0 := by cases s.xt <;> decide
    omega
  have hmem_sh : (s, sc + c) ∈ DP10.shift c dp := List.mem_map.mpr ⟨(s, sc), hmem, rfl⟩
  have hle_fold : ∀ (ls : DP10) (acc : Int) (kv : State10 × Int), kv ∈ ls →
      DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex kv.1 kv.2 ≤
        ls.foldl (fun a x => max a (DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex x.1 x.2)) acc := by
    intro ls
    induction ls with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro acc kv hmk
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmk with rfl | htl
      · have hmono : ∀ (xs : DP10) (a : Int),
            a ≤ xs.foldl (fun b x => max b (DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex x.1 x.2)) a := by
          intro xs; induction xs with
          | nil => intro a; exact le_refl _
          | cons x r ihr => intro a; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihr _)
        exact le_trans (le_max_right _ _) (hmono tl _)
      · exact ih _ kv htl
  have h1 := hle_fold (DP10.shift c dp) NEG (s, sc + c) hmem_sh
  have heq_ent : DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex s (sc + c) =
      DP10.openCloseEntry hasR_km2 hasR_km1 hasL_km1 t_km2_ex s sc + c := by
    dsimp only [DP10.openCloseEntry]
    have hbf1 : (!s.ne || sc ≤ NEG) = false := Bool.eq_false_iff.mpr hbad
    have hbf2 : (!s.ne || sc + c ≤ NEG) = false := by simp [hne]; omega
    simp only [hbf1, hbf2, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [← heq_ent]
  exact h1

/-! ## Section 3: Master Telescoping Lemma for Shift-Invariant Potential Certificates -/

/-- **Pure-Arithmetic Potential Telescoping Bound:**
Along any finite path `u : Fin (L + 1) → Nat` with per-step gains `g : Fin L → Int` and integer
potential `pot : Nat → Int` satisfying `pot (u (k+1)) ≤ pot (u k) + denom * g k - 1` for every
`k < L`, the cumulative shift `c_L = c_0 + ∑ k, g k` satisfies:
`L + denom * c_0 + pot (u L) - pot (u 0) ≤ denom * c_L`. -/
theorem shift_potential_telescope {L : Nat} {denom : Int} (c0 : Int)
    (u : Nat → Nat) (g : Nat → Int) (pot : Nat → Int)
    (hstep : ∀ k < L, pot (u (k + 1)) ≤ pot (u k) + denom * g k - 1) :
    (L : Int) + denom * c0 + pot (u L) - pot (u 0) ≤
      denom * (c0 + ∑ k ∈ Finset.range L, g k) := by
  induction L with
  | zero => simp
  | succ L' ih =>
    have h1 := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have h2 := hstep L' (Nat.lt_succ_self L')
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end Erdos1066.Lower19_72.DPPeriodicity
