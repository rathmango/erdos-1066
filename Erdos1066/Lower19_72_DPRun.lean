module

public import Erdos1066.Lower19_72_DP

@[expose] public section

/-!
# 10-Bit Clean-Run Column DP & Pareto Pool Soundness (`19 / 72`)

Pure-kernel executable 10-bit clean-run column DP (`stepRunCol`) and Pareto pool engine
(`DP13.leBool`, `paretoAdd13`, `paretoMerge13`) with first-principles soundness proofs against
`MinimalCounterexample19_72` (ZERO `sorry`, ZERO `native_decide`, standard kernel axioms only).

## Modules & Responsibilities
1. **`State10` & `DP10`**: Sparse `List (State10 × Int)` representation of the 10-bit open-run
   frontier `(xp, xq, xt, cp, cq, ct, cs_prev, cr_cur, cr_pre, ne)` for clean runs `q_1..q_M`,
   supporting standard columns (`"2", "1L", "1R", "1X", "0"`) and `"3"` (`close_t_now = true`).
2. **`RunFrontier` & `SoundDP10`**: Exact geometric invariant linking every `(k, v) ∈ dp` (`NEG < v`)
   to an independent set `T ⊆ F.proc` realizing all 10 bits with `v ≤ F.penScorePre T pre`.
3. **`SoundDP10.insertMax`, `SoundDP10.merge`, `SoundDP10.stepCol`**: Pure-kernel soundness of
   exact column propagation across arbitrary clean-run strips.
4. **`DP13.leBool`, `SoundPool13`, `paretoAdd13`, `paretoMerge13`**: Pure-kernel Pareto pool engine
   and pool-level contradiction theorem `SoundPool13.closeRight_contradiction`.
-/

namespace Erdos1066.Lower19_72.DPRun

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP

/-! ## Section 1: 10-Bit Open-Run Frontier State & Sparse `DP10` Engine -/

/-- Exact 10-bit open-run frontier state:
`(xp, xq, xt, cp, cq, ct, cskm2, crkm1, crkPre, ne)`. -/
structure State10 where
  xp : Bool      -- p_{k-1} ∈ T
  xq : Bool      -- q_{k-1} ∈ T
  xt : Bool      -- t_{k-2} ∈ T (when t_{k-2} exists and wasn't closed)
  cp : Bool      -- p_{k-1} covered by T
  cq : Bool      -- q_{k-1} covered by T
  ct : Bool      -- t_{k-2} covered by T
  cs : Bool      -- s_{k-2} covered by T (when open)
  cr : Bool      -- r_{k-1} covered by T (when open)
  crPre : Bool   -- r_k pre-covered by t_{k-2} (when u_r = true)
  ne : Bool      -- T nonempty
  deriving DecidableEq, Repr

/-- Sparse pure-kernel association list of `(State10, score)` pairs. -/
abbrev DP10 := List (State10 × Int)

namespace DP10

/-- Insert `(k, v)` keeping the pointwise maximum score for key `k`. -/
def insertMax (k : State10) (v : Int) : DP10 → DP10
  | [] => if v ≤ NEG then [] else [(k, v)]
  | (k', v') :: tl =>
      if k == k' then (k', max v v') :: tl
      else (k', v') :: insertMax k v tl

/-- Merge two `DP10` tables by pointwise maximum. -/
def merge (d₁ d₂ : DP10) : DP10 :=
  d₁.foldl (fun acc kv => insertMax kv.1 kv.2 acc) d₂

/-- All `5` independent-set choices `(xp_k, xq_k, xt_km1)` for column `k` when `t_ex` is present
(or `3` choices with `xt_km1 = false` when `t_ex = false`). -/
def colChoices (t_ex : Bool) : List (Bool × Bool × Bool) :=
  if t_ex then
    [(false, false, false), (true, false, false), (false, true, false),
     (false, false, true), (true, false, true)]
  else
    [(false, false, false), (true, false, false), (false, true, false)]

/-- Single-source transition of `_step_open_run_col` for choice `(xp_k, xq_k, xt_km1)`. -/
def stepColEntry (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (s : State10) (sc_p : Int) (ch : Bool × Bool × Bool) : Option (State10 × Int) :=
  let xp_k := ch.1
  let xq_k := ch.2.1
  let xt_km1 := ch.2.2
  if sc_p ≤ NEG then none
  else if (s.xp && xp_k) || (s.xq && xp_k) then none
  else if (xp_k && xq_k) || (s.xq && xq_k) then none
  else if xt_km1 && (!t_ex || s.xq || xq_k || s.xt) then none
  else
    let nSel : Int := (if xp_k then 1 else 0) + (if xq_k then 1 else 0) + (if xt_km1 then 1 else 0)
    let nExt : Int := (if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)
    let sc0 : Int := sc_p + W_S * nSel + W_N * nExt
    let sc1 : Int := sc0 + (if !s.xp && (s.cp || xp_k) then W_N else 0)
    let sc2 : Int := sc1 + (if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then W_N else 0)
    let sc3 : Int := sc2 + (if t_km2_ex && !s.xt && (s.ct || xt_km1) then W_N else 0)
    let sc4 : Int := sc3 + (if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then W_N else 0)
    let sc5 : Int := sc4 + (if s_km2_op && (s.cs || (u_s && xt_km1)) then W_N else 0)
    let cov_tkm1 : Bool := t_ex && (s.xq || xq_k || s.xt)
    let sc6 : Int := sc5 + (if close_t_now && t_ex && !xt_km1 && cov_tkm1 then W_N else 0)
    let xt_out : Bool := if close_t_now then false else xt_km1
    let ct_out : Bool := if close_t_now then false else cov_tkm1
    let s' : State10 :=
      { xp := xp_k
        xq := xq_k
        xt := xt_out
        cp := s.xp || s.xq || xq_k
        cq := xp_k || s.xq || xt_km1
        ct := ct_out
        cs := s_km1_op && (s.xq || s.xt)
        cr := r_k_op && (s.crPre || xq_k)
        crPre := u_r && xt_km1
        ne := s.ne || xp_k || xq_k || xt_km1 }
    some (s', sc6)

/-- Advance `DP10` by one open-run column `k` (exact mirror of `_step_open_run_col`). -/
def stepCol (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (dp : DP10) : DP10 :=
  dp.foldl (fun acc kv =>
    (colChoices t_ex).foldl (fun acc2 ch =>
      match stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
          te q_ext_k kv.1 kv.2 ch with
      | none => acc2
      | some (s', sc') => insertMax s' sc' acc2) acc) []

end DP10

/-! ## Section 2: `RunFrontier` Semantics & `SoundDP10` Core Lemmas -/

/-- Geometric open-run frontier inside `M.X` at column `k - 1`:
- `proc ⊆ M.X`: finalized vertices `T ⊆ proc`,
- `charged ⊆ M.X`: already-charged neighborhood vertices,
- `pPrev, qPrev ∈ proc`: current boundary vertex `p_{k-1}` and apex `q_{k-1}`,
- `tPrev : Option Plane`: optional shared apex `t_{k-2} ∈ proc`,
- `sPrev, rCur, rNext : Option Plane`: optional deferred non-proc flank vertices `(s_{k-2}, r_{k-1}, r_k)`. -/
structure RunFrontier (M : MinimalCounterexample19_72) where
  proc : Finset Plane
  hproc_sub : proc ⊆ M.X
  charged : Finset Plane
  hcharged_sub : charged ⊆ M.X
  pPrev : Plane
  qPrev : Plane
  hp_mem : pPrev ∈ proc
  hq_mem : qPrev ∈ proc
  hp_not_ch : pPrev ∉ charged
  hq_not_ch : qPrev ∉ charged
  hpq_ne : pPrev ≠ qPrev
  tPrev : Option Plane
  ht_mem : ∀ t, tPrev = some t → t ∈ proc ∧ t ∉ charged ∧ t ≠ pPrev ∧ t ≠ qPrev
  sPrev : Option Plane
  rCur : Option Plane
  rNext : Option Plane
  hs_sub : ∀ u, sPrev = some u → u ∈ M.X ∧ u ∉ proc ∧ u ∉ charged
  hr_sub : ∀ u, rCur = some u → u ∈ M.X ∧ u ∉ proc ∧ u ∉ charged
  hrn_sub : ∀ u, rNext = some u → u ∈ M.X ∧ u ∉ proc ∧ u ∉ charged

/-- Exact penalized score on a `RunFrontier` with optional prepaid open-neighborhood vertices. -/
noncomputable def RunFrontier.penScorePre {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (T pre : Finset Plane) : Int :=
  by classical exact W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int)

/-- `T ⊆ F.proc` realizes `s : State10` on `F` with penalized score at least `val`
(with optional prepaid vertices `pre ⊆ openNbPlane M.X T`). -/
def RunFrontier.Realizes {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (s : State10) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (s.ne = true → T.Nonempty) ∧
    ((s.xp || s.xq || s.xt) = true → s.ne = true) ∧
    (F.pPrev ∈ T ↔ s.xp = true) ∧
    (F.qPrev ∈ T ↔ s.xq = true) ∧
    (∀ t, F.tPrev = some t → (t ∈ T ↔ s.xt = true)) ∧
    (F.pPrev ∈ openNbPlane M.X T → s.cp = true ∨ F.pPrev ∈ pre) ∧
    (F.qPrev ∈ openNbPlane M.X T → s.cq = true ∨ F.qPrev ∈ pre) ∧
    (∀ t, F.tPrev = some t → t ∈ openNbPlane M.X T → s.ct = true ∨ t ∈ pre) ∧
    (∀ u, F.sPrev = some u → u ∈ openNbPlane M.X T → s.cs = true ∨ u ∈ pre) ∧
    (∀ u, F.rCur = some u → u ∈ openNbPlane M.X T → s.cr = true ∨ u ∈ pre) ∧
    (∀ u, F.rNext = some u → u ∈ openNbPlane M.X T → s.crPre = true ∨ u ∈ pre) ∧
    val ≤ F.penScorePre T pre

/-- Sparse `DP10` soundness invariant: every entry `(s, v) ∈ dp` with `NEG < v` is realized on `F`. -/
def SoundDP10 {M : MinimalCounterexample19_72} (F : RunFrontier M) (dp : DP10) : Prop :=
  ∀ p ∈ dp, NEG < p.2 → F.Realizes p.1 p.2

theorem SoundDP10.nil {M : MinimalCounterexample19_72} (F : RunFrontier M) :
    SoundDP10 F [] := by
  intro p hp; cases hp

theorem SoundDP10.insertMax {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {dp : DP10} {k : State10} {v : Int}
    (hdp : SoundDP10 F dp) (hv : NEG < v → F.Realizes k v) :
    SoundDP10 F (DP10.insertMax k v dp) := by
  induction dp with
  | nil =>
    intro p hp hgt
    dsimp only [DP10.insertMax] at hp
    by_cases hle : v ≤ NEG
    · simp [hle] at hp
    · simp only [hle, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hv hgt
  | cons hd tl ih =>
    intro p hp hgt
    dsimp only [DP10.insertMax] at hp
    have hhd : NEG < hd.2 → F.Realizes hd.1 hd.2 := fun h => hdp hd (List.mem_cons_self ..) h
    have htl : SoundDP10 F tl := fun q hq => hdp q (List.mem_cons_of_mem _ hq)
    by_cases heq : (k == hd.1) = true
    · simp only [heq, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · have hkeq : k = hd.1 := eq_of_beq heq
        rcases le_total v hd.2 with hle | hle
        · rw [max_eq_right hle] at hgt ⊢; exact hhd hgt
        · rw [max_eq_left hle] at hgt ⊢; exact hkeq ▸ hv hgt
      · exact htl p hmem hgt
    · have hf : (k == hd.1) = false := Bool.eq_false_iff.mpr heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hhd hgt
      · exact ih htl p hmem hgt

theorem SoundDP10.merge {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {d₁ d₂ : DP10} (h1 : SoundDP10 F d₁) (h2 : SoundDP10 F d₂) :
    SoundDP10 F (DP10.merge d₁ d₂) := by
  unfold DP10.merge
  induction d₁ generalizing d₂ with
  | nil => exact h2
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
    exact SoundDP10.insertMax h2 (fun h => h1 hd (List.mem_cons_self ..) h)

/-- Fold induction helper for `DP10.stepCol`: pointwise soundness of `stepColEntry` implies
global soundness of `DP10.stepCol`! -/
theorem SoundDP10.stepCol_of_entry {M : MinimalCounterexample19_72}
    {F F' : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (hdp : SoundDP10 F dp)
    (hentry : ∀ s sc_p ch s' sc',
      F.Realizes s sc_p → NEG < sc_p →
      ch ∈ DP10.colChoices t_ex →
      DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k s sc_p ch = some (s', sc') →
      NEG < sc' →
      F'.Realizes s' sc') :
    SoundDP10 F'
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  unfold DP10.stepCol
  have hinner : ∀ (acc : DP10) (kv : State10 × Int) (chs : List (Bool × Bool × Bool)),
      SoundDP10 F' acc →
      (NEG < kv.2 → F.Realizes kv.1 kv.2) →
      (∀ ch ∈ chs, ch ∈ DP10.colChoices t_ex) →
      SoundDP10 F' (chs.foldl (fun a ch =>
        match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
            te q_ext_k kv.1 kv.2 ch with
        | none => a
        | some (s', sc') => DP10.insertMax s' sc' a) acc) := by
    intro acc kv chs hacc hkv hchs
    induction chs generalizing acc with
    | nil => exact hacc
    | cons ch tl ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
      cases hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
          te q_ext_k kv.1 kv.2 ch with
      | none => exact hacc
      | some res =>
        apply SoundDP10.insertMax hacc
        intro hgt'
        have hkv_gt : NEG < kv.2 := by
          by_contra hle; push Not at hle
          simp [DP10.stepColEntry, hle] at hstep
        exact hentry kv.1 kv.2 ch res.1 res.2 (hkv hkv_gt) hkv_gt (hchs ch (List.mem_cons_self ..)) hstep hgt'
  have houter : ∀ (l acc : DP10),
      SoundDP10 F l → SoundDP10 F' acc →
      SoundDP10 F' (l.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch =>
          match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
              te q_ext_k kv.1 kv.2 ch with
          | none => a2
          | some (s', sc') => DP10.insertMax s' sc' a2) a) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact hinner acc kv (DP10.colChoices t_ex) hacc (fun h => hl kv (List.mem_cons_self ..) h) (fun _ hc => hc)
  exact houter dp [] hdp (SoundDP10.nil F')

/-- Helper: optional vertex insertion into a `Finset Plane`. -/
noncomputable def insOpt (o : Option Plane) (s : Finset Plane) : Finset Plane :=
  by classical exact match o with | some v => insert v s | none => s

/-- Target `proc'` after adding column `(pK, qK, tCur)`. -/
noncomputable def colNextProc {M : MinimalCounterexample19_72} (F : RunFrontier M) (pK qK : Plane) (tCur : Option Plane) : Finset Plane :=
  by classical exact insert pK (insert qK (insOpt tCur F.proc))

/-- Target `charged'` after closing `(pPrev, qPrev, tPrev, rCur, sPrev)` (and `tCur` if `close_t_now`). -/
noncomputable def colNextCharged {M : MinimalCounterexample19_72} (F : RunFrontier M) (tCur : Option Plane) (close_t_now : Bool) : Finset Plane :=
  by classical
     let ch3 := insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged))))
     exact if close_t_now then insOpt tCur ch3 else ch3

/-- Deferred non-selectable upper flanks introduced by a column step (`sNext`, `rCurNext`, `rNextNext`). -/
noncomputable def colFlanks (sNext rCurNext rNextNext : Option Plane) : Finset Plane :=
  by classical exact insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅))

lemma openNb_inter_preSwap_run {X : Finset Plane} {T ch pre S : Finset Plane} :
    openNbPlane X T ∩ ((ch \ S) ∪ (pre ∪ (openNbPlane X T ∩ (ch ∩ S)))) =
      openNbPlane X T ∩ (ch ∪ pre) := by
  classical
  ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto

/-- Geometric specification of a single clean-run column step `(p_k, q_k, t_{k-1})` advancing
`F : RunFrontier M` to `F' : RunFrontier M` with 1-hop chord-freeness and 2-hop-free `preSwap`. -/
structure RunColStep {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) where
  pK : Plane
  qK : Plane
  tCur : Option Plane
  sNext : Option Plane
  rCurNext : Option Plane
  rNextNext : Option Plane
  ht_prev_eq : F.tPrev.isSome = t_km2_ex
  ht_cur_eq : tCur.isSome = t_ex
  hs_prev_eq : F.sPrev.isSome = s_km2_op
  hr_cur_eq : F.rCur.isSome = r_km1_op
  hs_next_eq : sNext.isSome = s_km1_op
  hr_next_eq : rCurNext.isSome = r_k_op
  hrn_next_eq : rNextNext.isSome = u_r
  hpK_X : pK ∈ M.X
  hqK_X : qK ∈ M.X
  hpK_fresh : pK ∉ F.proc ∧ pK ∉ F.charged
  hqK_fresh : qK ∉ F.proc ∧ qK ∉ F.charged ∧ qK ≠ pK
  htCur_fresh : ∀ t, tCur = some t → t ∈ M.X ∧ t ∉ F.proc ∧ t ∉ F.charged ∧ t ≠ pK ∧ t ≠ qK
  hpK_nbs_proc : ∀ x ∈ F.proc, dist x pK = 1 → x = F.pPrev ∨ x = F.qPrev
  hqK_nbs_proc : ∀ x ∈ F.proc, dist x qK = 1 → x = F.qPrev
  htCur_nbs_proc : ∀ t, tCur = some t → ∀ x ∈ F.proc, dist x t = 1 → x = F.qPrev ∨ F.tPrev = some x
  htCur_not_pK : ∀ t, tCur = some t → dist pK t ≠ 1
  hpK_ext : unitNbs M.X pK ∩ (F.charged \ colFlanks sNext rCurNext rNextNext) = ∅
  hqK_ext : (unitNbs M.X qK ∩ (F.charged \ colFlanks sNext rCurNext rNextNext)).card ≤ q_ext_k
  htCur_ext : ∀ t, tCur = some t → (unitNbs M.X t ∩ (F.charged \ colFlanks sNext rCurNext rNextNext)).card ≤ te
  hpPrev_not_qK : dist F.pPrev qK ≠ 1
  hpPrev_not_tCur : ∀ t, tCur = some t → dist F.pPrev t ≠ 1
  htPrev_not_pK : ∀ t0, F.tPrev = some t0 → dist t0 pK ≠ 1
  htPrev_not_qK : ∀ t0, F.tPrev = some t0 → dist t0 qK ≠ 1
  hsPrev_not_pKqK : ∀ u, F.sPrev = some u → dist pK u ≠ 1 ∧ dist qK u ≠ 1 ∧
    (u_s = false → ∀ t, tCur = some t → dist t u ≠ 1)
  hrCur_not_pKqK : ∀ u, F.rCur = some u → dist pK u ≠ 1 ∧ dist qK u ≠ 1 ∧
    (st_km1_is3 = true → ∀ t, tCur = some t → dist t u ≠ 1)
  hnext_flanks :
    (∀ u, sNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ F.proc ∧ u ∈ F.charged)) ∧
    (∀ u, rCurNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → x = qK ∨ (x ∈ F.proc ∧ (F.rNext = some u ∨ u ∈ F.charged))) ∧
    (∀ u, rNextNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → tCur = some x ∨ (x ∈ F.proc ∧ u ∈ F.charged))
  hnew_ne_old_flanks :
    (∀ u, F.rCur = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t) ∧
    (∀ u, F.sPrev = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t)

lemma insOpt_subset {o : Option Plane} {s A : Finset Plane}
    (hs : s ⊆ A) (ho : ∀ v, o = some v → v ∈ A) : insOpt o s ⊆ A := by
  classical
  unfold insOpt
  cases ho_eq : o with
  | none => exact hs
  | some v => exact Finset.insert_subset (ho v ho_eq) hs

lemma notMem_insOpt {o : Option Plane} {s : Finset Plane} {z : Plane}
    (hz : z ∉ s) (ho : ∀ v, o = some v → v ≠ z) : z ∉ insOpt o s := by
  classical
  unfold insOpt
  cases ho_eq : o with
  | none => exact hz
  | some v =>
    rw [Finset.mem_insert]; push Not
    exact ⟨(ho v ho_eq).symm, hz⟩

/-- Target `RunFrontier` produced by `RunColStep`. -/
noncomputable def RunColStep.nextFrontier {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat}
    (S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k) :
    RunFrontier M := by
  classical
  have hch3_sub : insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) ⊆ M.X :=
    insOpt_subset
      (insOpt_subset
        (insOpt_subset
          (Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.insert_subset (F.hproc_sub F.hq_mem) F.hcharged_sub))
          (fun t0 ht0 => F.hproc_sub (F.ht_mem t0 ht0).1))
        (fun u hu => (F.hr_sub u hu).1))
      (fun u hu => (F.hs_sub u hu).1)
  have hnot_ch3 : ∀ z, z ∉ F.proc → z ∉ F.charged →
      (∀ u, F.rCur = some u → u ≠ z) → (∀ u, F.sPrev = some u → u ≠ z) →
      z ∉ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
    intro z hzp hzch hzr hzs
    refine notMem_insOpt (notMem_insOpt (notMem_insOpt ?_ (fun t0 ht0 h => hzp (h ▸ (F.ht_mem t0 ht0).1))) hzr) hzs
    rw [Finset.mem_insert, Finset.mem_insert]; push Not
    exact ⟨fun h => hzp (h ▸ F.hp_mem), fun h => hzp (h ▸ F.hq_mem), hzch⟩
  exact
    { proc := colNextProc F S.pK S.qK S.tCur
      hproc_sub := Finset.insert_subset S.hpK_X (Finset.insert_subset S.hqK_X
        (insOpt_subset F.hproc_sub (fun t ht => (S.htCur_fresh t ht).1)))
      charged := colNextCharged F S.tCur close_t_now \ colFlanks S.sNext S.rCurNext S.rNextNext
      hcharged_sub := by
        refine Finset.sdiff_subset.trans ?_
        unfold colNextCharged
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte]
          exact insOpt_subset hch3_sub (fun t ht => (S.htCur_fresh t ht).1)
        · simp only [hcl]; exact hch3_sub
      pPrev := S.pK
      qPrev := S.qK
      hp_mem := Finset.mem_insert_self S.pK _
      hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self S.qK _)
      hp_not_ch := by
        intro hmem
        have h3 := hnot_ch3 S.pK S.hpK_fresh.1 S.hpK_fresh.2
          (fun u hu => (S.hnew_ne_old_flanks.1 u hu).1) (fun u hu => (S.hnew_ne_old_flanks.2 u hu).1)
        have h1 := (Finset.mem_sdiff.mp hmem).1
        unfold colNextCharged at h1
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte] at h1
          exact notMem_insOpt h3 (fun t ht => (S.htCur_fresh t ht).2.2.2.1) h1
        · simp only [hcl] at h1; exact h3 h1
      hq_not_ch := by
        intro hmem
        have h3 := hnot_ch3 S.qK S.hqK_fresh.1 S.hqK_fresh.2.1
          (fun u hu => (S.hnew_ne_old_flanks.1 u hu).2.1) (fun u hu => (S.hnew_ne_old_flanks.2 u hu).2.1)
        have h1 := (Finset.mem_sdiff.mp hmem).1
        unfold colNextCharged at h1
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte] at h1
          exact notMem_insOpt h3 (fun t ht => (S.htCur_fresh t ht).2.2.2.2) h1
        · simp only [hcl] at h1; exact h3 h1
      hpq_ne := S.hqK_fresh.2.2.symm
      tPrev := if close_t_now then none else S.tCur
      ht_mem := fun t ht => by
        by_cases hcl : close_t_now = true
        · simp [hcl] at ht
        · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
          simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht
          have htf := S.htCur_fresh t ht
          have h3 := hnot_ch3 t htf.2.1 htf.2.2.1
            (fun u hu => (S.hnew_ne_old_flanks.1 u hu).2.2 t ht)
            (fun u hu => (S.hnew_ne_old_flanks.2 u hu).2.2 t ht)
          refine ⟨?_, ?_, htf.2.2.2.1, htf.2.2.2.2⟩
          · unfold colNextProc insOpt
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [ht]; exact Finset.mem_insert_self _ _))
          · intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
            unfold colNextCharged at h1; simp only [hclf, Bool.false_eq_true, ↓reduceIte] at h1; exact h3 h1
      sPrev := S.sNext
      rCur := S.rCurNext
      rNext := S.rNextNext
      hs_sub := fun u hu => ⟨(S.hnext_flanks.1 u hu).1, (S.hnext_flanks.1 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by unfold colFlanks; simp [insOpt, hu])⟩
      hr_sub := fun u hu => ⟨(S.hnext_flanks.2.1 u hu).1, (S.hnext_flanks.2.1 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by
          unfold colFlanks
          cases hs : S.sNext <;> simp [insOpt, hu])⟩
      hrn_sub := fun u hu => ⟨(S.hnext_flanks.2.2 u hu).1, (S.hnext_flanks.2.2 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by
          unfold colFlanks
          cases hs : S.sNext <;> cases hr : S.rCurNext <;> simp [insOpt, hu])⟩ }

private noncomputable def optSet (o : Option Plane) : Finset Plane :=
  by classical exact match o with | some v => {v} | none => ∅

private noncomputable def optNb (X : Finset Plane) (o : Option Plane) : Finset Plane :=
  by classical exact match o with | some v => unitNbs X v | none => ∅

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

/-- Full geometric soundness of `DP10.stepCol` across any valid `RunColStep`. -/
theorem SoundDP10.stepCol {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k)
    (hdp : SoundDP10 F dp) :
    SoundDP10 S.nextFrontier
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  classical
  apply SoundDP10.stepCol_of_entry hdp
  intro s sc_p ch s' sc' hreal hsc_gt _ hstep _
  rcases ch with ⟨xp_k, xq_k, xt_km1⟩
  dsimp only [DP10.stepColEntry] at hstep
  have hnot_neg : ¬ (sc_p ≤ NEG) := not_le.mpr hsc_gt
  simp only [hnot_neg, ↓reduceIte] at hstep
  by_cases hg1 : ((s.xp && xp_k) || (s.xq && xp_k)) = true
  · simp [hg1] at hstep
  have hg1f : ((s.xp && xp_k) || (s.xq && xp_k)) = false := Bool.eq_false_iff.mpr hg1
  simp only [hg1f, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg2 : ((xp_k && xq_k) || (s.xq && xq_k)) = true
  · simp [hg2] at hstep
  have hg2f : ((xp_k && xq_k) || (s.xq && xq_k)) = false := Bool.eq_false_iff.mpr hg2
  simp only [hg2f, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg3 : (xt_km1 && (!t_ex || s.xq || xq_k || s.xt)) = true
  · simp [hg3] at hstep
  have hg3f : (xt_km1 && (!t_ex || s.xq || xq_k || s.xt)) = false := Bool.eq_false_iff.mpr hg3
  simp only [hg3f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
  rcases hstep with ⟨hs'_eq, hsc'_eq⟩
  subst hs'_eq; subst hsc'_eq
  -- Unpack the realization of `s` on `F`:
  rcases hreal with ⟨T, pre, hT_sub, hpre, hT_ind, hT_ne, _, hT_xp, hT_xq, hT_xt, hT_cp, hT_cq, hT_ct, hT_cs, hT_cr, hT_crPre, hsc_le⟩
  -- Guard consequences:
  have hxp_no_pPrev : xp_k = true → s.xp = false := by
    intro h; cases hs : s.xp with | false => rfl | true => simp [h, hs] at hg1f
  have hxp_no_qPrev : xp_k = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg1f
  have hxq_no_xp : xq_k = true → xp_k = false := by
    intro h; cases hp : xp_k with | false => rfl | true => simp [h, hp] at hg2f
  have hxq_no_qPrev : xq_k = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg2f
  have hxt_tex : xt_km1 = true → t_ex = true := by
    intro h; cases ht : t_ex with | true => rfl | false => simp [h, ht] at hg3f
  have hxt_no_qPrev : xt_km1 = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg3f
  have hxt_no_xq : xt_km1 = true → xq_k = false := by
    intro h; cases hq : xq_k with | false => rfl | true => simp [h, hq] at hg3f
  have hxt_no_tPrev : xt_km1 = true → s.xt = false := by
    intro h; cases hs : s.xt with | false => rfl | true => simp [h, hs] at hg3f
  -- Construct `T' = T ∪ A`:
  let Ap : Finset Plane := if xp_k then {S.pK} else ∅
  let Aq : Finset Plane := if xq_k then {S.qK} else ∅
  let At : Finset Plane := if xt_km1 then optSet S.tCur else ∅
  let A : Finset Plane := Ap ∪ (Aq ∪ At)
  let T' : Finset Plane := T ∪ A
  let Sfl : Finset Plane := colFlanks S.sNext S.rCurNext S.rNextNext
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hmem_T' : ∀ x, x ∈ T' ↔ x ∈ T ∨ (xp_k = true ∧ x = S.pK) ∨ (xq_k = true ∧ x = S.qK) ∨ (xt_km1 = true ∧ S.tCur = some x) := by
    intro x
    simp only [T', A, Ap, Aq, At, Finset.mem_union]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · cases hp : xp_k with
        | false => simp [hp] at h
        | true => simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · cases hq : xq_k with
        | false => simp [hq] at h
        | true => simp [hq] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · cases ht : xt_km1 with
        | false => simp [ht] at h
        | true =>
          simp only [ht, ↓reduceIte, optSet] at h
          cases htc : S.tCur with
          | none => simp [htc] at h
          | some v => simp [htc] at h; subst h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (h | ⟨hp, rfl⟩ | ⟨hq, rfl⟩ | ⟨ht, htc⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [hp]))
      · exact Or.inr (Or.inr (Or.inl (by simp [hq])))
      · exact Or.inr (Or.inr (Or.inr (by simp [ht, optSet, htc])))
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    intro x hx
    change x ∈ colNextProc F S.pK S.qK S.tCur
    unfold colNextProc
    rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, htc⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (hT_sub hxT))))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl htc)))
  have hT'_ind : IsIndepPlane T' := by
    intro x hx y hy hne hd
    rcases (hmem_T' x).mp hx with hxT | ⟨hxp, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, htcx⟩ <;>
      rcases (hmem_T' y).mp hy with hyT | ⟨hyp, rfl⟩ | ⟨hyq, rfl⟩ | ⟨hyt, htcy⟩
    · exact hT_ind hxT hyT hne hd
    · rcases S.hpK_nbs_proc x (hT_sub hxT) hd with rfl | rfl
      · exact absurd (hT_xp.mp hxT) (by simp [hxp_no_pPrev hyp])
      · exact absurd (hT_xq.mp hxT) (by simp [hxp_no_qPrev hyp])
    · have hxq_eq := S.hqK_nbs_proc x (hT_sub hxT) hd
      subst hxq_eq; exact absurd (hT_xq.mp hxT) (by simp [hxq_no_qPrev hyq])
    · rcases S.htCur_nbs_proc y htcy x (hT_sub hxT) hd with rfl | htp
      · exact absurd (hT_xq.mp hxT) (by simp [hxt_no_qPrev hyt])
      · exact absurd ((hT_xt x htp).mp hxT) (by simp [hxt_no_tPrev hyt])
    · rw [dist_comm] at hd
      rcases S.hpK_nbs_proc y (hT_sub hyT) hd with rfl | rfl
      · exact absurd (hT_xp.mp hyT) (by simp [hxp_no_pPrev hxp])
      · exact absurd (hT_xq.mp hyT) (by simp [hxp_no_qPrev hxp])
    · exact hne rfl
    · exact absurd hxp (by simp [hxq_no_xp hyq])
    · exact S.htCur_not_pK y htcy hd
    · rw [dist_comm] at hd
      have hyq_eq := S.hqK_nbs_proc y (hT_sub hyT) hd
      subst hyq_eq; exact absurd (hT_xq.mp hyT) (by simp [hxq_no_qPrev hxq])
    · exact absurd hyp (by simp [hxq_no_xp hxq])
    · exact hne rfl
    · exact absurd hxq (by simp [hxt_no_xq hyt])
    · rw [dist_comm] at hd
      rcases S.htCur_nbs_proc x htcx y (hT_sub hyT) hd with rfl | htp
      · exact absurd (hT_xq.mp hyT) (by simp [hxt_no_qPrev hxt])
      · exact absurd ((hT_xt y htp).mp hyT) (by simp [hxt_no_tPrev hxt])
    · rw [dist_comm] at hd; exact S.htCur_not_pK x htcx hd
    · exact absurd hyq (by simp [hxt_no_xq hxt])
    · rw [htcx] at htcy; cases htcy; exact hne rfl
  have hT'_ne : (s.ne || xp_k || xq_k || xt_km1) = true → T'.Nonempty := by
    intro h
    by_cases h1 : s.ne = true
    · obtain ⟨v, hv⟩ := hT_ne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
    · by_cases h2 : xp_k = true
      · exact ⟨S.pK, (hmem_T' S.pK).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · by_cases h3 : xq_k = true
        · exact ⟨S.qK, (hmem_T' S.qK).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
        · have h4 : xt_km1 = true := by
            cases hs1 : s.ne <;> cases hs2 : xp_k <;> cases hs3 : xq_k <;> cases hs4 : xt_km1 <;> simp_all
          have his : S.tCur.isSome = true := by rw [S.ht_cur_eq]; exact hxt_tex h4
          cases htc : S.tCur with
          | none => simp [htc] at his
          | some t => exact ⟨t, (hmem_T' t).mpr (Or.inr (Or.inr (Or.inr ⟨h4, htc⟩)))⟩
  have hT'_xp : S.pK ∈ T' ↔ xp_k = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨h, _⟩ | ⟨_, hne⟩ | ⟨_, htc⟩)
      · exact absurd (hT_sub hT) S.hpK_fresh.1
      · exact h
      · exact absurd hne.symm S.hqK_fresh.2.2
      · exact absurd rfl (S.htCur_fresh S.pK htc).2.2.2.1
    · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
  have hT'_xq : S.qK ∈ T' ↔ xq_k = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨_, hne⟩ | ⟨h, _⟩ | ⟨_, htc⟩)
      · exact absurd (hT_sub hT) S.hqK_fresh.1
      · exact absurd hne S.hqK_fresh.2.2
      · exact h
      · exact absurd rfl (S.htCur_fresh S.qK htc).2.2.2.2
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  have hT'_xt : ∀ t, (if close_t_now then none else S.tCur) = some t →
      (t ∈ T' ↔ (if close_t_now then false else xt_km1) = true) := by
    intro t ht
    by_cases hcl : close_t_now = true
    · simp [hcl] at ht
    · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      have htf := S.htCur_fresh t ht
      rw [hmem_T']; constructor
      · rintro (hT | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨h, _⟩)
        · exact absurd (hT_sub hT) htf.2.1
        · exact absurd heq htf.2.2.2.1
        · exact absurd heq htf.2.2.2.2
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, ht⟩))
  have hT'_cp : S.pK ∈ openNbPlane M.X T' → (s.xp || s.xq || xq_k) = true ∨ S.pK ∈ pre' := by
    intro hnb; left
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨_, htc⟩
    · rcases S.hpK_nbs_proc x (hT_sub hxT) hd with rfl | rfl
      · simp [hT_xp.mp hxT]
      · simp [hT_xq.mp hxT]
    · simp at hd
    · simp [hxq]
    · rw [dist_comm] at hd; exact absurd hd (S.htCur_not_pK x htc)
  have hT'_cq : S.qK ∈ openNbPlane M.X T' → (xp_k || s.xq || xt_km1) = true ∨ S.qK ∈ pre' := by
    intro hnb; left
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, _⟩
    · have heq := S.hqK_nbs_proc x (hT_sub hxT) hd
      subst heq; simp [hT_xq.mp hxT]
    · simp [hxp]
    · simp at hd
    · simp [hxt]
  have hcov_tCur : ∀ t, S.tCur = some t → t ∈ openNbPlane M.X T' → (t_ex && (s.xq || xq_k || s.xt)) = true := by
    intro t ht hnb
    have htex : t_ex = true := by rw [← S.ht_cur_eq, ht]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨_, htcx⟩
    · rcases S.htCur_nbs_proc t ht x (hT_sub hxT) hd with rfl | htp
      · simp [htex, hT_xq.mp hxT]
      · simp [htex, (hT_xt x htp).mp hxT]
    · exact absurd hd (S.htCur_not_pK t ht)
    · simp [htex, hxq]
    · rw [ht] at htcx; cases htcx; simp at hd
  have hT'_ct : ∀ t, (if close_t_now then none else S.tCur) = some t →
      t ∈ openNbPlane M.X T' → (if close_t_now then false else t_ex && (s.xq || xq_k || s.xt)) = true ∨ t ∈ pre' := by
    intro t ht hnb; left
    by_cases hcl : close_t_now = true
    · simp [hcl] at ht
    · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      exact hcov_tCur t ht hnb
  have hT'_cs : ∀ u, S.sNext = some u → u ∈ openNbPlane M.X T' → (s_km1_op && (s.xq || s.xt)) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hso : s_km1_op = true := by rw [← S.hs_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.1 u hu).2.2 x (hT'_sub hxT') hd with rfl | htp | ⟨hxP, huCh⟩
    · left
      have hxT : F.qPrev ∈ T := by
        rcases (hmem_T' F.qPrev).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ F.hq_mem) S.hpK_fresh.1
        · exact absurd (heq ▸ F.hq_mem) S.hqK_fresh.1
        · exact absurd F.hq_mem (S.htCur_fresh F.qPrev htc).2.1
      simp [hso, hT_xq.mp hxT]
    · left
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ (F.ht_mem x htp).1) S.hpK_fresh.1
        · exact absurd (heq ▸ (F.ht_mem x htp).1) S.hqK_fresh.1
        · exact absurd (F.ht_mem x htp).1 (S.htCur_fresh x htc).2.1
      simp [hso, (hT_xt x htp).mp hxT]
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
  have hT'_cr : ∀ u, S.rCurNext = some u → u ∈ openNbPlane M.X T' → (r_k_op && (s.crPre || xq_k)) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hro : r_k_op = true := by rw [← S.hr_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.2.1 u hu).2.2 x (hT'_sub hxT') hd with rfl | ⟨hxP, hrn | huCh⟩
    · left; simp [hro, hT'_xq.mp hxT']
    · have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunb : u ∈ openNbPlane M.X T := by
        simp only [openNbPlane, Finset.mem_filter]
        exact ⟨huX, fun h => (F.hrn_sub u hrn).2.1 (hT_sub h), x, hxT, hd⟩
      rcases hT_crPre u hrn hunb with hcrp | hupre
      · left; simp [hro, hcrp]
      · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hupre, hu_not_T'⟩
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
  have hT'_crPre : ∀ u, S.rNextNext = some u → u ∈ openNbPlane M.X T' → (u_r && xt_km1) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hur : u_r = true := by rw [← S.hrn_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.2.2 u hu).2.2 x (hT'_sub hxT') hd with htcx | ⟨hxP, huCh⟩
    · left
      have htf := S.htCur_fresh x htcx
      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hxt, _⟩
      · exact absurd (hT_sub hxT) htf.2.1
      · exact absurd heq htf.2.2.2.1
      · exact absurd heq htf.2.2.2.2
      · simp [hur, hxt]
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
  -- Exact cardinality `|T'| = |T| + nSel`:
  have hdisj_TA : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro x hxT hxA
    have hxP := hT_sub hxT
    simp only [A, Ap, Aq, At, Finset.mem_union] at hxA
    rcases hxA with h | h | h
    · cases hp : xp_k <;> simp [hp] at h; exact S.hpK_fresh.1 (h ▸ hxP)
    · cases hq : xq_k <;> simp [hq] at h; exact S.hqK_fresh.1 (h ▸ hxP)
    · cases ht : xt_km1 <;> simp [ht, optSet] at h
      cases htc : S.tCur with
      | none => simp [htc] at h
      | some v => simp [htc] at h; exact (S.htCur_fresh v htc).2.1 (h ▸ hxP)
  have hdisj_p_qt : Disjoint Ap (Aq ∪ At) := by
    rw [Finset.disjoint_left]
    intro x hxp hqt
    cases hp : xp_k <;> simp [Ap, hp] at hxp; subst hxp
    simp only [Aq, At, Finset.mem_union] at hqt
    rcases hqt with h | h
    · cases hq : xq_k <;> simp [hq] at h; exact S.hqK_fresh.2.2 h.symm
    · cases ht : xt_km1 <;> simp [ht, optSet] at h
      cases htc : S.tCur with
      | none => simp [htc] at h
      | some v => simp [htc] at h; exact (S.htCur_fresh v htc).2.2.2.1 h.symm
  have hdisj_q_t : Disjoint Aq At := by
    rw [Finset.disjoint_left]
    intro x hxq hxt
    cases hq : xq_k <;> simp [Aq, hq] at hxq; subst hxq
    cases ht : xt_km1 <;> simp [At, ht, optSet] at hxt
    cases htc : S.tCur with
    | none => simp [htc] at hxt
    | some v => simp [htc] at hxt; exact (S.htCur_fresh v htc).2.2.2.2 hxt.symm
  have hAp_c : (Ap.card : Int) = if xp_k then 1 else 0 := by cases xp_k <;> simp [Ap]
  have hAq_c : (Aq.card : Int) = if xq_k then 1 else 0 := by cases xq_k <;> simp [Aq]
  have hAt_c : (At.card : Int) = if xt_km1 then 1 else 0 := by
    cases ht : xt_km1 with
    | false => simp [At, ht]
    | true =>
      have his : S.tCur.isSome = true := by rw [S.ht_cur_eq]; exact hxt_tex ht
      cases htc : S.tCur with
      | none => simp [htc] at his
      | some v => simp [At, ht, optSet, htc]
  have hT'_card : (T'.card : Int) = (T.card : Int) +
      ((if xp_k then (1 : Int) else 0) + (if xq_k then 1 else 0) + (if xt_km1 then 1 else 0)) := by
    have hc1 : T'.card = T.card + A.card := Finset.card_union_of_disjoint hdisj_TA
    have hc2 : A.card = Ap.card + (Aq ∪ At).card := Finset.card_union_of_disjoint hdisj_p_qt
    have hc3 : (Aq ∪ At).card = Aq.card + At.card := Finset.card_union_of_disjoint hdisj_q_t
    have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aq.card : Int) + (At.card : Int) := by
      exact_mod_cast (by omega : T'.card = T.card + Ap.card + Aq.card + At.card)
    linarith
  -- Bound `openNbPlane M.X T' ∩ (ch_sw ∪ pre')`:
  have hch_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      ((if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)) := by
    let EqS : Finset Plane := if xq_k then unitNbs M.X S.qK ∩ ch_sw else ∅
    let EtS : Finset Plane := if xt_km1 then optNb M.X S.tCur ∩ ch_sw else ∅
    have hsub : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ (openNbPlane M.X T ∩ (ch_sw ∪ pre_sw)) ∪ (EqS ∪ EtS) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · simp only [openNbPlane, Finset.mem_filter] at hvNb
        obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := hvNb
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, htcx⟩
        · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ hvCh⟩)
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hvX, fun h => hv_not_T' ((hmem_T' v).mpr (Or.inl h)), x, hxT, hdxv⟩
        · have hmem : v ∈ unitNbs M.X S.pK ∩ ch_sw :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩
          rw [S.hpK_ext] at hmem; cases hmem
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [EqS, hxq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, hdxv⟩, hvCh⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [EtS, hxt, ↓reduceIte, optNb, htcx, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, hdxv⟩, hvCh⟩
      · have hvPre : v ∈ pre_sw := (Finset.mem_sdiff.mp hvPre').1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre_sw_sub hvPre, Finset.mem_union_right _ hvPre⟩)
    have hsw_eq : openNbPlane M.X T ∩ (ch_sw ∪ pre_sw) = openNbPlane M.X T ∩ (F.charged ∪ pre) :=
      openNb_inter_preSwap_run
    rw [hsw_eq] at hsub
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) (EqS ∪ EtS)
    have hc3 := Finset.card_union_le EqS EtS
    have hEq_le : (EqS.card : Int) ≤ if xq_k then (q_ext_k : Int) else 0 := by
      cases hq : xq_k with
      | false => simp [EqS, hq]
      | true => simp only [EqS, hq, ↓reduceIte]; exact_mod_cast S.hqK_ext
    have hEt_le : (EtS.card : Int) ≤ if xt_km1 then (te : Int) else 0 := by
      cases ht : xt_km1 with
      | false => simp [EtS, ht]
      | true =>
        simp only [EtS, ht, ↓reduceIte, optNb]
        cases htc : S.tCur with
        | none => simp
        | some t => exact_mod_cast S.htCur_ext t htc
    have hci : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (EqS.card : Int) + (EtS.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card ≤
        (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + EqS.card + EtS.card)
    linarith
  -- Bound the 6 newly closed vertices (ignoring vertices already in `pre'`!):
  let S1 : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
  let S2 : Finset Plane := if F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre' then {F.qPrev} else ∅
  let S3 : Finset Plane := F.tPrev.elim ∅ (fun t0 => if t0 ∈ openNbPlane M.X T' ∧ t0 ∉ pre' then {t0} else ∅)
  let S4 : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let S5 : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let S6 : Finset Plane := if close_t_now then S.tCur.elim ∅ (fun t => if t ∈ openNbPlane M.X T' ∧ t ∉ pre' then {t} else ∅) else ∅
  have hS1_le : (S1.card : Int) ≤ if !s.xp && (s.cp || xp_k) then 1 else 0 := by
    by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
    · have hEq : S1 = {F.pPrev} := by simp [S1, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with
        | false => rfl
        | true => exact absurd ((hmem_T' F.pPrev).mpr (Or.inl (hT_xp.mpr h))) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, htc⟩
      · have hpnbT : F.pPrev ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hpX, fun h => hp_not_T' ((hmem_T' F.pPrev).mpr (Or.inl h)), x, hxT, hdxp⟩
        simp [hsxp_f, (hT_cp hpnbT).resolve_right hp_not_pre]
      · simp [hsxp_f, hxp]
      · rw [dist_comm] at hdxp; exact absurd hdxp S.hpPrev_not_qK
      · rw [dist_comm] at hdxp; exact absurd hdxp (S.hpPrev_not_tCur x htc)
    · have hEq : S1 = ∅ := by simp [S1, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]
      cases (!s.xp && (s.cp || xp_k)) <;> decide
  have hS2_le : (S2.card : Int) ≤ if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then 1 else 0 := by
    by_cases hnb : F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre'
    · have hEq : S2 = {F.qPrev} := by simp [S2, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
      have hq_not_pre : F.qPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
      have hsxq_f : s.xq = false := by
        cases h : s.xq with
        | false => rfl
        | true => exact absurd ((hmem_T' F.qPrev).mpr (Or.inl (hT_xq.mpr h))) hq_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, _⟩
      · have hqnbT : F.qPrev ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hqX, fun h => hq_not_T' ((hmem_T' F.qPrev).mpr (Or.inl h)), x, hxT, hdxq⟩
        simp [hsxq_f, (hT_cq hqnbT).resolve_right hq_not_pre]
      · simp [hsxq_f, hxp]
      · simp [hsxq_f, hxq]
      · simp [hsxq_f, hxt]
    · have hEq : S2 = ∅ := by simp [S2, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]
      cases (!s.xq && (s.cq || xp_k || xq_k || xt_km1)) <;> decide
  have hS3_le : (S3.card : Int) ≤ if t_km2_ex && !s.xt && (s.ct || xt_km1) then 1 else 0 := by
    cases ht0 : F.tPrev with
    | none =>
      simp only [S3, ht0, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (t_km2_ex && !s.xt && (s.ct || xt_km1)) <;> decide
    | some t0 =>
      have htkm : t_km2_ex = true := by rw [← S.ht_prev_eq, ht0]; rfl
      by_cases hnb : t0 ∈ openNbPlane M.X T' ∧ t0 ∉ pre'
      · have hEq : S3 = {t0} := by simp [S3, ht0, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨htX, ht_not_T', x, hxT', hdxt⟩ := Finset.mem_filter.mp hnb.1
        have ht_not_pre : t0 ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, ht_not_T'⟩)
        have hsxt_f : s.xt = false := by
          cases h : s.xt with
          | false => rfl
          | true => exact absurd ((hmem_T' t0).mpr (Or.inl ((hT_xt t0 ht0).mpr h))) ht_not_T'
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, _⟩
        · have htnbT : t0 ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨htX, fun h => ht_not_T' ((hmem_T' t0).mpr (Or.inl h)), x, hxT, hdxt⟩
          simp [htkm, hsxt_f, (hT_ct t0 ht0 htnbT).resolve_right ht_not_pre]
        · rw [dist_comm] at hdxt; exact absurd hdxt (S.htPrev_not_pK t0 ht0)
        · rw [dist_comm] at hdxt; exact absurd hdxt (S.htPrev_not_qK t0 ht0)
        · simp [htkm, hsxt_f, hxt]
      · have hEq : S3 = ∅ := by simp [S3, ht0, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (t_km2_ex && !s.xt && (s.ct || xt_km1)) <;> decide
  have hS4_le : (S4.card : Int) ≤ if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then 1 else 0 := by
    cases hr : F.rCur with
    | none =>
      simp only [S4, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) <;> decide
    | some u =>
      have hro : r_km1_op = true := by rw [← S.hr_cur_eq, hr]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : S4 = {u} := by simp [S4, hr, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, htcx⟩
        · have hunbT : u ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨huX, fun h => hu_not_T' ((hmem_T' u).mpr (Or.inl h)), x, hxT, hdxu⟩
          simp [hro, (hT_cr u hr hunbT).resolve_right hu_not_pre]
        · exact absurd hdxu (S.hrCur_not_pKqK u hr).1
        · exact absurd hdxu (S.hrCur_not_pKqK u hr).2.1
        · have hstf : st_km1_is3 = false := by
            cases hst : st_km1_is3 with
            | false => rfl
            | true => exact absurd hdxu ((S.hrCur_not_pKqK u hr).2.2 hst x htcx)
          simp [hro, hxt, hstf]
      · have hEq : S4 = ∅ := by simp [S4, hr, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) <;> decide
  have hS5_le : (S5.card : Int) ≤ if s_km2_op && (s.cs || (u_s && xt_km1)) then 1 else 0 := by
    cases hs : F.sPrev with
    | none =>
      simp only [S5, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (s_km2_op && (s.cs || (u_s && xt_km1))) <;> decide
    | some u =>
      have hso : s_km2_op = true := by rw [← S.hs_prev_eq, hs]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : S5 = {u} := by simp [S5, hs, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, htcx⟩
        · have hunbT : u ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨huX, fun h => hu_not_T' ((hmem_T' u).mpr (Or.inl h)), x, hxT, hdxu⟩
          simp [hso, (hT_cs u hs hunbT).resolve_right hu_not_pre]
        · exact absurd hdxu (S.hsPrev_not_pKqK u hs).1
        · exact absurd hdxu (S.hsPrev_not_pKqK u hs).2.1
        · have hus : u_s = true := by
            cases hu_eq : u_s with
            | true => rfl
            | false => exact absurd hdxu ((S.hsPrev_not_pKqK u hs).2.2 hu_eq x htcx)
          simp [hso, hus, hxt]
      · have hEq : S5 = ∅ := by simp [S5, hs, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (s_km2_op && (s.cs || (u_s && xt_km1))) <;> decide
  have hS6_le : (S6.card : Int) ≤
      if close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt)) then 1 else 0 := by
    cases hcl : close_t_now with
    | false =>
      simp only [S6, hcl, Bool.false_eq_true, ↓reduceIte, Finset.card_empty, Nat.cast_zero, Bool.false_and]
      decide
    | true =>
      cases htc : S.tCur with
      | none =>
        simp only [S6, hcl, htc, Option.elim_none, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        cases (true && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) <;> decide
      | some t =>
        by_cases hnb : t ∈ openNbPlane M.X T' ∧ t ∉ pre'
        · have hEq : S6 = {t} := by simp [S6, hcl, htc, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          have htex : t_ex = true := by rw [← S.ht_cur_eq, htc]; rfl
          have hcov := hcov_tCur t htc hnb.1
          have hxtf : xt_km1 = false := by
            cases hx : xt_km1 with
            | false => rfl
            | true =>
              exact absurd ((hmem_T' t).mpr (Or.inr (Or.inr (Or.inr ⟨hx, htc⟩)))) (Finset.mem_filter.mp hnb.1).2.1
          rw [htex] at hcov
          simp only [Bool.true_and] at hcov
          simp [htex, hxtf, hcov]
        · have hEq : S6 = ∅ := by simp [S6, hcl, htc, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]
          cases (true && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) <;> decide
  -- Partition `openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')`:
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
      · have hvS : v ∈ colNextCharged F S.tCur close_t_now ∧ v ∉ Sfl := Finset.mem_sdiff.mp hvCh
        obtain ⟨hvCh1, hvNotSfl⟩ := hvS
        unfold colNextCharged at hvCh1
        have hch3_case : v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) →
            v ∈ (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))) := by
          intro hv3
          rcases mem_insOpt_iff.mp hv3 with hs | hv2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S5, hs, hvNb, hvp]))))))
          · rcases mem_insOpt_iff.mp hv2 with hr | hv1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S4, hr, hvNb, hvp])))))
            · rcases mem_insOpt_iff.mp hv1 with ht0 | hv0
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (by simp [S3, ht0, hvNb, hvp]))))
              · rcases Finset.mem_insert.mp hv0 with rfl | hv0'
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S1, hvNb, hvp]))
                · rcases Finset.mem_insert.mp hv0' with rfl | hvF
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S2, hvNb, hvp])))
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvF, hvNotSfl⟩)⟩)
        cases hcl : close_t_now with
        | false =>
          simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hvCh1
          exact hch3_case hvCh1
        | true =>
          simp only [hcl, ↓reduceIte] at hvCh1
          rcases mem_insOpt_iff.mp hvCh1 with htc | hv3
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [S6, hcl, htc, hvNb, hvp]))))))
          · exact hch3_case hv3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) +
      (S1.card : Int) + (S2.card : Int) + (S3.card : Int) + (S4.card : Int) + (S5.card : Int) + (S6.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6)))))
    have c2 := Finset.card_union_le S1 (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))
    have c3 := Finset.card_union_le S2 (S3 ∪ (S4 ∪ (S5 ∪ S6)))
    have c4 := Finset.card_union_le S3 (S4 ∪ (S5 ∪ S6))
    have c5 := Finset.card_union_le S4 (S5 ∪ S6)
    have c6 := Finset.card_union_le S5 S6
    exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card + S1.card + S2.card + S3.card + S4.card + S5.card + S6.card)
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
    by cases s.ne <;> cases xp_k <;> cases xq_k <;> cases xt_km1 <;> cases close_t_now <;> simp,
    hT'_xp, hT'_xq, hT'_xt, hT'_cp, hT'_cq, hT'_ct, hT'_cs, hT'_cr, hT'_crPre, ?_⟩
  simp only [RunFrontier.penScorePre] at hsc_le ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_bound : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      ((if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)) +
      (if !s.xp && (s.cp || xp_k) then (1 : Int) else 0) +
      (if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then (1 : Int) else 0) +
      (if t_km2_ex && !s.xt && (s.ct || xt_km1) then (1 : Int) else 0) +
      (if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then (1 : Int) else 0) +
      (if s_km2_op && (s.cs || (u_s && xt_km1)) then (1 : Int) else 0) +
      (if close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt)) then (1 : Int) else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_bound hWN
  rw [bool_if_mul (!s.xp && (s.cp || xp_k)) W_N,
      bool_if_mul (!s.xq && (s.cq || xp_k || xq_k || xt_km1)) W_N,
      bool_if_mul (t_km2_ex && !s.xt && (s.ct || xt_km1)) W_N,
      bool_if_mul (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) W_N,
      bool_if_mul (s_km2_op && (s.cs || (u_s && xt_km1))) W_N,
      bool_if_mul (close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) W_N]
  linarith

/-! ## Section 2.5: Pareto Pool `Pool13` & Soundness (`SoundPool13`) -/

/-- Decidable pointwise dominance `d₁ ≤ d₂` on `DP13`. -/
def DP13.leBool (d₁ d₂ : DP13) : Bool :=
  State13.all.all (fun s => decide (d₁.get s ≤ d₂.get s))

lemma DP13.le_of_leBool {d₁ d₂ : DP13} (h : DP13.leBool d₁ d₂ = true) : DP13.le d₁ d₂ := by
  intro s
  have hmem := State13.mem_all s
  have hall := List.all_eq_true.mp h s hmem
  exact of_decide_eq_true hall

/-- A finite pool of `DP13` frontier tables is sound on `F` if at least one table in `P` is sound. -/
def SoundPool13 {M : MinimalCounterexample19_72} (F : Frontier M) (P : List DP13) : Prop :=
  ∃ d ∈ P, SoundDP13 F d

/-- Pareto-minimal insertion into a `List DP13` (drops any entry `d'` dominated by `d`,
and skips `d` if dominated by some existing entry `d₀ ∈ P`). -/
def paretoAdd13 (P : List DP13) (d : DP13) : List DP13 :=
  if P.any (fun d0 => DP13.leBool d0 d) then P
  else d :: P.filter (fun d' => !DP13.leBool d d')

theorem SoundPool13.paretoAdd {M : MinimalCounterexample19_72} {F : Frontier M}
    {P : List DP13} {d : DP13}
    (h : SoundPool13 F P ∨ SoundDP13 F d) :
    SoundPool13 F (paretoAdd13 P d) := by
  unfold paretoAdd13
  by_cases hany : P.any (fun d0 => DP13.leBool d0 d) = true
  · simp only [hany, ↓reduceIte]
    rcases h with hP | hd
    · exact hP
    · obtain ⟨d0, hd0P, hle⟩ := List.any_eq_true.mp hany
      exact ⟨d0, hd0P, SoundDP13.mono (DP13.le_of_leBool hle) hd⟩
  · have hanyf : P.any (fun d0 => DP13.leBool d0 d) = false := Bool.eq_false_iff.mpr hany
    simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
    rcases h with ⟨d', hd'P, hd'⟩ | hd
    · by_cases hdom : DP13.leBool d d' = true
      · exact ⟨d, List.mem_cons_self .., SoundDP13.mono (DP13.le_of_leBool hdom) hd'⟩
      · have hdomf : DP13.leBool d d' = false := Bool.eq_false_iff.mpr hdom
        exact ⟨d', List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd'P, by simp [hdomf]⟩), hd'⟩
    · exact ⟨d, List.mem_cons_self .., hd⟩

/-- Pareto merge of two pools `P₁, P₂ : List DP13`. -/
def paretoMerge13 (P₁ P₂ : List DP13) : List DP13 :=
  P₁.foldl paretoAdd13 P₂

theorem SoundPool13.paretoMerge {M : MinimalCounterexample19_72} {F : Frontier M}
    {P₁ P₂ : List DP13}
    (h : SoundPool13 F P₁ ∨ SoundPool13 F P₂) :
    SoundPool13 F (paretoMerge13 P₁ P₂) := by
  unfold paretoMerge13
  induction P₁ generalizing P₂ with
  | nil =>
    rcases h with ⟨d, hd, _⟩ | h2
    · cases hd
    · exact h2
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases h with ⟨d, hdmem, hds⟩ | h2
    · rcases List.mem_cons.mp hdmem with rfl | htl
      · exact ih (Or.inr (SoundPool13.paretoAdd (Or.inr hds)))
      · exact ih (Or.inl ⟨d, htl, hds⟩)
    · exact ih (Or.inr (SoundPool13.paretoAdd (Or.inl h2)))

theorem SoundPool13.closeRight_contradiction {M : MinimalCounterexample19_72}
    {F : Frontier M} {P : List DP13} {tL_prev : Bool} {extRightP : Nat}
    (E_right : Finset Plane)
    (hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (hE_card : E_right.card ≤ extRightP)
    (hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right)
    (htL : F.qCur.isSome = tL_prev)
    (hP : SoundPool13 F P)
    (hall : P.all (fun d => decide (0 ≤ DP13.closeRightScore d tL_prev extRightP)) = true) :
    False := by
  obtain ⟨d, hdP, hd⟩ := hP
  have hge : 0 ≤ DP13.closeRightScore d tL_prev extRightP :=
    of_decide_eq_true (List.all_eq_true.mp hall d hdP)
  exact SoundDP13.closeRight_contradiction E_right hE_only_p hE_card hcov_end htL hd hge

end Erdos1066.Lower19_72.DPRun
