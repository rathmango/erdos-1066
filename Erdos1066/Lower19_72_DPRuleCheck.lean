module

public import Erdos1066.Lower19_72_DPCorner

@[expose] public section

/-!
# Generic Pareto Pool Soundness, Anchor Start/Close Pools, & Rule-Level Contradiction Framework (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only Lean 4 pool & rule-evaluation bridge built on
top of the complete compiled DP soundness stack (`DP`, `DPRun`, `DPM1`, `DPBridge`, `DPCorner`):

1. **Universal Pareto Pool Framework (`paretoAdd`, `paretoMerge`, `soundPool_paretoAdd`, `soundPool_paretoMerge`):**
   Proves ONCE for any DP type `α` with a boolean lower-envelope preorder `leB : α → α → Bool`
   and soundness predicate `S : α → Prop` (`leB x y = true → S y → S x`) that Pareto addition and
   merging preserve `∃ d ∈ P, S d`.
2. **Concrete Order & Soundness Instances Across All 5 DP Types:**
   - `DP13.leBool` & `SoundPool13` (`DP13`)
   - `DP14.leBool` & `SoundPoolM1Out` (`DP14`, imported from `Lower19_72_DPM1`)
   - Generic `AssocDP.leBool` & `SoundAssocDP.mono_leBool` specialized in 5 lines each to:
     * `DP10` (`SoundPool10`)
     * `DP6` (`SoundPool6`)
     * `DPMidNt` (`SoundPoolMidNt`)
3. **Pool-Lifted Contradiction & Anchor Close Theorems (`SoundPool13.closeRight_contradiction`,
   `SoundPool13.closeRightAnchor_contradiction`, `SoundPoolM1Out.closeRightM1_contradiction`):**
   If EVERY element `d ∈ P` of a sound pool evaluates to a nonnegative close score (`≥ 0`), then
   `False` follows immediately from `MinimalCounterexample19_72.hmin_openNb`!
4. **Anchor Start & Right-Close Evaluators (`initStartPool`, `closeRightAnchorScore`):**
   Exact kernel definitions matching Python `make_start_pool5(la, edge0_tri)` and
   `close_right_pool_v7(pool, tL_last, from_m1, ra)` for `la, ra ∈ {0=none, 1=tri4, 2=m1}`.
-/

namespace Erdos1066.Lower19_72.DPRuleCheck

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner

/-! ## Section 1: Universal Pareto Pool Framework -/

/-- Insert `d` into Pareto pool `P` under boolean lower-envelope order `leB`
(dropping `d` if dominated by an existing lower envelope `old ≤ d`, otherwise filtering out
entries dominated by `d`). -/
def paretoAdd {α : Type} (leB : α → α → Bool) (P : List α) (d : α) : List α :=
  if P.any (fun old => leB old d) then P
  else d :: P.filter (fun old => !leB d old)

/-- Merge a list of Pareto pools under `leB`. -/
def paretoMerge {α : Type} (leB : α → α → Bool) (pools : List (List α)) : List α :=
  pools.foldl (fun acc pl => pl.foldl (paretoAdd leB) acc) []

/-- Universal soundness of `paretoAdd`: whenever `leB x y = true → S y → S x`, Pareto insertion
preserves `∃ x ∈ P, S x`. -/
theorem soundPool_paretoAdd {α : Type} {leB : α → α → Bool} {S : α → Prop}
    (hmono : ∀ x y, leB x y = true → S y → S x) {P : List α} {d : α}
    (h : (∃ x ∈ P, S x) ∨ S d) :
    ∃ x ∈ paretoAdd leB P d, S x := by
  unfold paretoAdd
  by_cases hany : P.any (fun old => leB old d) = true
  · simp only [hany, ↓reduceIte]
    rcases h with hP | hd
    · exact hP
    · obtain ⟨old, hold_mem, hle⟩ := List.any_eq_true.mp hany
      exact ⟨old, hold_mem, hmono old d hle hd⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    rcases h with ⟨old, hold_mem, hold_S⟩ | hd
    · by_cases hdom : leB d old = true
      · exact ⟨d, List.mem_cons_self .., hmono d old hdom hold_S⟩
      · refine ⟨old, List.mem_cons_of_mem d ?_, hold_S⟩
        exact List.mem_filter.mpr ⟨hold_mem, by simp [Bool.eq_false_iff.mpr hdom]⟩
    · exact ⟨d, List.mem_cons_self .., hd⟩

/-- Universal soundness of `paretoMerge`. -/
theorem soundPool_paretoMerge {α : Type} {leB : α → α → Bool} {S : α → Prop}
    (hmono : ∀ x y, leB x y = true → S y → S x) {pools : List (List α)}
    (h : ∃ pl ∈ pools, ∃ x ∈ pl, S x) :
    ∃ x ∈ paretoMerge leB pools, S x := by
  have hfold_pl : ∀ (pl acc : List α),
      (∃ x ∈ acc, S x) ∨ (∃ x ∈ pl, S x) →
      ∃ x ∈ pl.foldl (paretoAdd leB) acc, S x := by
    intro pl
    induction pl with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hx, _⟩
      · exact ha
      · cases hx
    | cons d tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨x, hx, hxS⟩
      · exact Or.inl (soundPool_paretoAdd hmono (Or.inl ha))
      · rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Or.inl (soundPool_paretoAdd hmono (Or.inr hxS))
        · exact Or.inr ⟨x, hxtl, hxS⟩
  have hfold_all : ∀ (ps : List (List α)) (acc : List α),
      (∃ x ∈ acc, S x) ∨ (∃ pl ∈ ps, ∃ x ∈ pl, S x) →
      ∃ x ∈ ps.foldl (fun a pl => pl.foldl (paretoAdd leB) a) acc, S x := by
    intro ps
    induction ps with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hp, _⟩
      · exact ha
      · cases hp
    | cons pl tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨q, hq, hqS⟩
      · exact Or.inl (hfold_pl pl acc (Or.inl ha))
      · rcases List.mem_cons.mp hq with rfl | hqtl
        · exact Or.inl (hfold_pl q acc (Or.inr hqS))
        · exact Or.inr ⟨q, hqtl, hqS⟩
  exact hfold_all pools [] (Or.inr h)

/-- Map a deterministic DP transition `f : α → β` over a pool with Pareto pruning under `leB`. -/
def paretoMap {α β : Type} (leB : β → β → Bool) (f : α → β) (P : List α) : List β :=
  P.foldl (fun acc d => paretoAdd leB acc (f d)) []

/-- Flat-map a branching DP transition `f : α → List β` over a pool with Pareto pruning under `leB`. -/
def paretoFlatMap {α β : Type} (leB : β → β → Bool) (f : α → List β) (P : List α) : List β :=
  P.foldl (fun acc d => (f d).foldl (paretoAdd leB) acc) []

/-- Universal soundness of `paretoMap`. -/
theorem soundPool_paretoMap {α β : Type} {leB : β → β → Bool} {SA : α → Prop} {SB : β → Prop}
    (hmono : ∀ x y, leB x y = true → SB y → SB x)
    {f : α → β} (hf : ∀ d, SA d → SB (f d))
    {P : List α} (hP : ∃ d ∈ P, SA d) :
    ∃ y ∈ paretoMap leB f P, SB y := by
  have hfold : ∀ (xs : List α) (acc : List β),
      (∃ y ∈ acc, SB y) ∨ (∃ d ∈ xs, SA d) →
      ∃ y ∈ xs.foldl (fun a d => paretoAdd leB a (f d)) acc, SB y := by
    intro xs
    induction xs with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hx, _⟩
      · exact ha
      · cases hx
    | cons d tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨x, hx, hxS⟩
      · exact Or.inl (soundPool_paretoAdd hmono (Or.inl ha))
      · rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Or.inl (soundPool_paretoAdd hmono (Or.inr (hf x hxS)))
        · exact Or.inr ⟨x, hxtl, hxS⟩
  exact hfold P [] (Or.inr hP)

/-- Universal soundness of `paretoFlatMap`. -/
theorem soundPool_paretoFlatMap {α β : Type} {leB : β → β → Bool} {SA : α → Prop} {SB : β → Prop}
    (hmono : ∀ x y, leB x y = true → SB y → SB x)
    {f : α → List β} (hf : ∀ d, SA d → ∃ y ∈ f d, SB y)
    {P : List α} (hP : ∃ d ∈ P, SA d) :
    ∃ y ∈ paretoFlatMap leB f P, SB y := by
  have hfold_one : ∀ (ys acc : List β),
      (∃ y ∈ acc, SB y) ∨ (∃ y ∈ ys, SB y) →
      ∃ y ∈ ys.foldl (paretoAdd leB) acc, SB y := by
    intro ys
    induction ys with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hx, _⟩
      · exact ha
      · cases hx
    | cons y tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨z, hz, hzS⟩
      · exact Or.inl (soundPool_paretoAdd hmono (Or.inl ha))
      · rcases List.mem_cons.mp hz with rfl | hztl
        · exact Or.inl (soundPool_paretoAdd hmono (Or.inr hzS))
        · exact Or.inr ⟨z, hztl, hzS⟩
  have hfold : ∀ (xs : List α) (acc : List β),
      (∃ y ∈ acc, SB y) ∨ (∃ d ∈ xs, SA d) →
      ∃ y ∈ xs.foldl (fun a d => (f d).foldl (paretoAdd leB) a) acc, SB y := by
    intro xs
    induction xs with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hx, _⟩
      · exact ha
      · cases hx
    | cons d tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨x, hx, hxS⟩
      · exact Or.inl (hfold_one (f d) acc (Or.inl ha))
      · rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Or.inl (hfold_one (f x) acc (Or.inr (hf x hxS)))
        · exact Or.inr ⟨x, hxtl, hxS⟩
  exact hfold P [] (Or.inr hP)

/-! ## Section 2: Concrete Lower-Envelope Preorders & Monotonicity Across All 5 DP Types -/

/-- Decidable coordinatewise `≤` on `DP13`. -/
def DP13.leBool (d₁ d₂ : DP13) : Bool :=
  State13.all.all (fun s => decide (d₁.get s ≤ d₂.get s))

theorem DP13.le_of_leBool {d₁ d₂ : DP13} (h : DP13.leBool d₁ d₂ = true) : DP13.le d₁ d₂ := by
  intro s
  have hall := List.all_eq_true.mp h s (State13.mem_all s)
  exact of_decide_eq_true hall

theorem SoundDP13.mono_leBool {M : MinimalCounterexample19_72} {F : Frontier M} {d₁ d₂ : DP13}
    (h : DP13.leBool d₁ d₂ = true) (h2 : SoundDP13 F d₂) : SoundDP13 F d₁ :=
  h2.mono (DP13.le_of_leBool h)

/-- Disjunctive soundness invariant for a `DP13` pool on `Frontier M`. -/
def SoundPool13 {M : MinimalCounterexample19_72} (F : Frontier M) (P : List DP13) : Prop :=
  ∃ d ∈ P, SoundDP13 F d

abbrev paretoAdd13 : List DP13 → DP13 → List DP13 := paretoAdd DP13.leBool
abbrev paretoMerge13 : List (List DP13) → List DP13 := paretoMerge DP13.leBool

theorem SoundPool13.paretoAdd {M : MinimalCounterexample19_72} {F : Frontier M}
    {P : List DP13} {d : DP13} (h : SoundPool13 F P ∨ SoundDP13 F d) :
    SoundPool13 F (paretoAdd13 P d) :=
  soundPool_paretoAdd (fun _ _ hle hs => SoundDP13.mono_leBool hle hs) h

theorem SoundPool13.paretoMerge {M : MinimalCounterexample19_72} {F : Frontier M}
    {pools : List (List DP13)} (h : ∃ pl ∈ pools, SoundPool13 F pl) :
    SoundPool13 F (paretoMerge13 pools) :=
  soundPool_paretoMerge (fun _ _ hle hs => SoundDP13.mono_leBool hle hs) h

/-- Generic decidable lower-envelope preorder on sparse association-list DP tables `List (K × Int)`. -/
def AssocDP.leBool {K : Type} [DecidableEq K] (d₁ d₂ : List (K × Int)) : Bool :=
  d₁.all (fun p => decide (p.2 ≤ NEG) || d₂.any (fun q => decide (q.1 = p.1) && decide (p.2 ≤ q.2)))

theorem AssocDP.sound_of_leBool {K : Type} [DecidableEq K] {Realizes : K → Int → Prop}
    (hdown : ∀ k v₁ v₂, v₁ ≤ v₂ → Realizes k v₂ → Realizes k v₁)
    {d₁ d₂ : List (K × Int)} (hle : AssocDP.leBool d₁ d₂ = true)
    (h2 : ∀ q ∈ d₂, NEG < q.2 → Realizes q.1 q.2) :
    ∀ p ∈ d₁, NEG < p.2 → Realizes p.1 p.2 := by
  intro p hp hgt
  have h1 := List.all_eq_true.mp hle p hp
  rw [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hleN | hany
  · exact absurd hgt (not_lt_of_ge hleN)
  · obtain ⟨q, hq_mem, hq_cond⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq_cond
    have hq_gt : NEG < q.2 := lt_of_lt_of_le hgt hq_cond.2
    have hqR := h2 q hq_mem hq_gt
    rw [hq_cond.1] at hqR
    exact hdown p.1 p.2 q.2 hq_cond.2 hqR

/-! ### Specialization to `DP10`, `DP6`, `DPMidNt` -/

abbrev DP10.leBool : DP10 → DP10 → Bool := AssocDP.leBool
abbrev paretoAdd10 : List DP10 → DP10 → List DP10 := paretoAdd DP10.leBool
abbrev paretoMerge10 : List (List DP10) → List DP10 := paretoMerge DP10.leBool
def SoundPool10 {M : MinimalCounterexample19_72} (F : RunFrontier M) (P : List DP10) : Prop :=
  ∃ d ∈ P, SoundDP10 F d

theorem SoundDP10.mono_leBool {M : MinimalCounterexample19_72} {F : RunFrontier M} {d₁ d₂ : DP10}
    (hle : DP10.leBool d₁ d₂ = true) (h2 : SoundDP10 F d₂) : SoundDP10 F d₁ :=
  AssocDP.sound_of_leBool (fun k v₁ v₂ hleV hR => by
    obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsc⟩ := hR
    exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, le_trans hleV hsc⟩) hle h2

theorem SoundPool10.paretoAdd {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {P : List DP10} {d : DP10} (h : SoundPool10 F P ∨ SoundDP10 F d) :
    SoundPool10 F (paretoAdd10 P d) :=
  soundPool_paretoAdd (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) h

theorem SoundPool10.paretoMerge {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {pools : List (List DP10)} (h : ∃ pl ∈ pools, SoundPool10 F pl) :
    SoundPool10 F (paretoMerge10 pools) :=
  soundPool_paretoMerge (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) h

abbrev DP6.leBool : DP6 → DP6 → Bool := AssocDP.leBool
abbrev paretoAdd6 : List DP6 → DP6 → List DP6 := paretoAdd DP6.leBool
abbrev paretoMerge6 : List (List DP6) → List DP6 := paretoMerge DP6.leBool
def SoundPool6 {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (P : List DP6) : Prop :=
  ∃ d ∈ P, SoundDP6 F d

theorem SoundDP6.mono_leBool {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {d₁ d₂ : DP6}
    (hle : DP6.leBool d₁ d₂ = true) (h2 : SoundDP6 F d₂) : SoundDP6 F d₁ :=
  AssocDP.sound_of_leBool (fun k v₁ v₂ hleV hR => by
    obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, hsc⟩ := hR
    exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, le_trans hleV hsc⟩) hle h2

theorem SoundPool6.paretoAdd {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {P : List DP6} {d : DP6}
    (h : SoundPool6 F P ∨ SoundDP6 F d) : SoundPool6 F (paretoAdd6 P d) :=
  soundPool_paretoAdd (fun _ _ hle hs => SoundDP6.mono_leBool hle hs) h

theorem SoundPool6.paretoMerge {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {pools : List (List DP6)}
    (h : ∃ pl ∈ pools, SoundPool6 F pl) : SoundPool6 F (paretoMerge6 pools) :=
  soundPool_paretoMerge (fun _ _ hle hs => SoundDP6.mono_leBool hle hs) h

abbrev DPMidNt.leBool : DPMidNt → DPMidNt → Bool := AssocDP.leBool
abbrev paretoAddMidNt : List DPMidNt → DPMidNt → List DPMidNt := paretoAdd DPMidNt.leBool
abbrev paretoMergeMidNt : List (List DPMidNt) → List DPMidNt := paretoMerge DPMidNt.leBool
def SoundPoolMidNt {M : MinimalCounterexample19_72} (F : MidNtFrontier M) (P : List DPMidNt) : Prop :=
  ∃ d ∈ P, SoundDPMidNt F d

theorem SoundDPMidNt.mono_leBool {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {d₁ d₂ : DPMidNt} (hle : DPMidNt.leBool d₁ d₂ = true) (h2 : SoundDPMidNt F d₂) :
    SoundDPMidNt F d₁ :=
  AssocDP.sound_of_leBool (fun k v₁ v₂ hleV hR => by
    obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, hsc⟩ := hR
    exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, le_trans hleV hsc⟩) hle h2

theorem SoundPoolMidNt.paretoAdd {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {P : List DPMidNt} {d : DPMidNt} (h : SoundPoolMidNt F P ∨ SoundDPMidNt F d) :
    SoundPoolMidNt F (paretoAddMidNt P d) :=
  soundPool_paretoAdd (fun _ _ hle hs => SoundDPMidNt.mono_leBool hle hs) h

theorem SoundPoolMidNt.paretoMerge {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {pools : List (List DPMidNt)} (h : ∃ pl ∈ pools, SoundPoolMidNt F pl) :
    SoundPoolMidNt F (paretoMergeMidNt pools) :=
  soundPool_paretoMerge (fun _ _ hle hs => SoundDPMidNt.mono_leBool hle hs) h

/-! ## Section 3: Pool-Level Contradiction Theorems & Anchor Start/Close Pools -/

/-- Check that every DP vector in a `DP13` pool achieves nonnegative `closeRightScore`. -/
def poolCloseRightNonNeg (P : List DP13) (tL_prev : Bool) (extRightP : Nat) : Bool :=
  P.all (fun d => decide (0 ≤ d.closeRightScore tL_prev extRightP))

theorem SoundPool13.closeRight_contradiction {M : MinimalCounterexample19_72} {F : Frontier M}
    {P : List DP13} {tL_prev : Bool} {extRightP : Nat}
    (E_right : Finset Plane)
    (hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (hE_card : E_right.card ≤ extRightP)
    (hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right)
    (htL : F.qCur.isSome = tL_prev)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightNonNeg P tL_prev extRightP = true) : False := by
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ d.closeRightScore tL_prev extRightP :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  exact hsound.closeRight_contradiction E_right hE_only_p hE_card hcov_end htL hge

/-- Check that every DP vector in a `DP14` (`M1Out`) pool achieves nonnegative `closeRightM1Score`. -/
def poolCloseRightM1NonNeg (P : List DP14) : Bool :=
  P.all (fun d => decide (0 ≤ closeRightM1Score d))

theorem SoundPoolM1Out.closeRightM1_contradiction {M : MinimalCounterexample19_72}
    {F : M1OutFrontier M} {P : List DP14}
    (pNext qB : Plane) (E_ext : Finset Plane)
    (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (hqB_not_proc : qB ∉ F.proc) (hqB_ne_pN : qB ≠ pNext)
    (hqB_only : ∀ x ∈ F.proc, dist x qB = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hE_card : E_ext.card ≤ 2)
    (hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur (insert qB E_ext))
    (hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert pNext (insert qB (insOpt F.qLeft F.charged))))
    (hP : SoundPoolM1Out F P)
    (hall : poolCloseRightM1NonNeg P = true) : False := by
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightM1Score d :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  exact hsound.closeRightM1_contradiction pNext qB E_ext hpN_X hpN_not_proc hpN_only_p
    hqB_not_proc hqB_ne_pN hqB_only hE_card hcov_pN hcov_proc hge

/-- Exact kernel start pool at left deg-3 anchor `la ∈ {0=none, 1=tri4, 2=m1}` entering an interval
whose first edge has `edge0_tri : Bool` (`make_start_pool5` in Python). -/
def initStartPool (la : Nat) (edge0_tri : Bool) : List DP13 × Bool :=
  if la == 0 then
    ([DP13.initP0 (if edge0_tri then 1 else 2)], false)
  else if la == 1 then
    ([(DP13.initP0 2).stepPlain 0 true false false], true)
  else
    ([(DP13.initP0 2).stepPlain (if edge0_tri then 0 else 1) false false false], false)

/-- Exact right-anchor close score for a single `DP13` (`ra ∈ {0=none, 1=tri4, 2=m1}`). -/
def closeRightAnchor13 (d : DP13) (tL_last : Bool) (ra : Nat) : Int :=
  let d0 := d.closeS
  if ra == 0 then
    d0.closeRightScore tL_last (if tL_last then 1 else 2)
  else if ra == 1 then
    (d0.stepPlain 2 true tL_last tL_last).closeRightScore true 0
  else
    let extEnd := if tL_last then 0 else 1
    ((d0.chargeXp extEnd).stepPlain 2 false tL_last false).closeRightScore false 0

/-- Exact right-anchor close score for a `DP14` (`from_m1 = true`) (`ra ∈ {0=none, 1=tri4, 2=m1}`). -/
def closeRightAnchor14 (d : DP14) (ra : Nat) : Int :=
  if ra == 1 then
    closeRightM1Score d
  else
    closeRightAnchor13 (closeM1NonTri d) false ra

def poolCloseRightAnchor13NonNeg (P : List DP13) (tL_last : Bool) (ra : Nat) : Bool :=
  P.all (fun d => decide (0 ≤ closeRightAnchor13 d tL_last ra))

def poolCloseRightAnchor14NonNeg (P : List DP14) (ra : Nat) : Bool :=
  P.all (fun d => decide (0 ≤ closeRightAnchor14 d ra))

/-- Map a `DP13` pool through `DP13.closeS` with Pareto pruning. -/
def poolCloseS13 (P : List DP13) : List DP13 :=
  P.foldl (fun acc d => paretoAdd13 acc d.closeS) []

theorem SoundPool13.closeS {M : MinimalCounterexample19_72} {F : Frontier M} {P : List DP13}
    (hP : SoundPool13 F P) :
    SoundPool13
      { F with
        charged := match F.sCur with | some u => insert u F.charged | none => F.charged
        hcharged_sub := by
          cases hs : F.sCur with
          | none => exact F.hcharged_sub
          | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
        hp_not_ch := by
          cases hs : F.sCur with
          | none => exact F.hp_not_ch
          | some u =>
            rw [Finset.mem_insert]; push Not
            exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
        hq_sub := fun q hq => by
          refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
          cases hs : F.sCur with
          | none => exact (F.hq_sub q hq).2.2
          | some u =>
            rw [Finset.mem_insert]; push Not
            exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
        sCur := none
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (poolCloseS13 P) := by
  let F' : Frontier M :=
    { F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hfold : ∀ (xs acc : List DP13),
      SoundPool13 F' acc ∨ SoundPool13 F xs →
      SoundPool13 F' (xs.foldl (fun a d => paretoAdd13 a d.closeS) acc) := by
    intro xs
    induction xs with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hx, _⟩
      · exact ha
      · cases hx
    | cons d tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨x, hx, hxS⟩
      · exact Or.inl (SoundPool13.paretoAdd (Or.inl ha))
      · rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Or.inl (SoundPool13.paretoAdd (Or.inr hxS.closeS))
        · exact Or.inr ⟨x, hxtl, hxS⟩
  exact hfold P [] (Or.inr hP)

/-- Map a `DP13` pool through `DP13.chargeXp ext_j` with Pareto pruning. -/
def poolChargeXp13 (P : List DP13) (ext_j : Nat) : List DP13 :=
  if ext_j == 0 then P
  else P.foldl (fun acc d => paretoAdd13 acc (d.chargeXp ext_j)) []

theorem SoundPool13.chargeXp {M : MinimalCounterexample19_72} {F : Frontier M} {P : List DP13}
    (E : Finset Plane) (hE_sub : E ⊆ M.X) (hE_not_p : F.pCur ∉ E)
    (hE_not_q : ∀ q, F.qCur = some q → q ∉ E)
    (hE_not_s : ∀ u, F.sCur = some u → u ∉ E)
    (hE_only_p : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (ext_j : Nat) (hE_card : E.card ≤ ext_j)
    (hP : SoundPool13 F P) :
    SoundPool13
      { F with
        charged := F.charged ∪ E
        hcharged_sub := Finset.union_subset F.hcharged_sub hE_sub
        hp_not_ch := by simp [F.hp_not_ch, hE_not_p]
        hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, by simp [(F.hq_sub q hq).2.2, hE_not_q q hq]⟩
        hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, by simp [(F.hs_sub u hu).2.2, hE_not_s u hu]⟩ }
      (poolChargeXp13 P ext_j) := by
  let F' : Frontier M :=
    { F with
      charged := F.charged ∪ E
      hcharged_sub := Finset.union_subset F.hcharged_sub hE_sub
      hp_not_ch := by simp [F.hp_not_ch, hE_not_p]
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, by simp [(F.hq_sub q hq).2.2, hE_not_q q hq]⟩
      hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, by simp [(F.hs_sub u hu).2.2, hE_not_s u hu]⟩ }
  unfold poolChargeXp13
  by_cases he0 : ext_j = 0
  · subst he0
    simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨d, hd_mem, hsound⟩ := hP
    refine ⟨d, hd_mem, ?_⟩
    have hc := hsound.chargeXp E hE_sub hE_not_p hE_not_q hE_not_s hE_only_p 0 hE_card
    simpa [DP13.chargeXp] using hc
  · have hb : (ext_j == 0) = false := beq_false_of_ne he0
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ (xs acc : List DP13),
        SoundPool13 F' acc ∨ SoundPool13 F xs →
        SoundPool13 F' (xs.foldl (fun a d => paretoAdd13 a (d.chargeXp ext_j)) acc) := by
      intro xs
      induction xs with
      | nil =>
        intro acc hor
        rcases hor with ha | ⟨_, hx, _⟩
        · exact ha
        · cases hx
      | cons d tl ih =>
        intro acc hor
        simp only [List.foldl_cons]
        apply ih
        rcases hor with ha | ⟨x, hx, hxS⟩
        · exact Or.inl (SoundPool13.paretoAdd (Or.inl ha))
        · rcases List.mem_cons.mp hx with rfl | hxtl
          · exact Or.inl (SoundPool13.paretoAdd (Or.inr
              (hxS.chargeXp E hE_sub hE_not_p hE_not_q hE_not_s hE_only_p ext_j hE_card)))
          · exact Or.inr ⟨x, hxtl, hxS⟩
    exact hfold P [] (Or.inr hP)

/-- Map a `DP13` pool through `DP13.stepPlain` with Pareto pruning. -/
def poolStepPlain13 (P : List DP13) (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool) : List DP13 :=
  P.foldl (fun acc d => paretoAdd13 acc (d.stepPlain ext_next edge_is_tri prev_q_alive merge_q)) []

theorem SoundPool13.stepPlain {M : MinimalCounterexample19_72} {F : Frontier M} {P : List DP13}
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
    (hP : SoundPool13 F P) :
    let chNext : Finset Plane :=
      insert F.pCur (if merge_q then F.charged else match F.qCur with | some q => insert q F.charged | none => F.charged)
    SoundPool13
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
        hq_sub := fun q hq => by
          refine ⟨(hqN_sub q hq).1, (hqN_sub q hq).2.1, ?_⟩
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨(hqN_sub q hq).2.2.1, ?_⟩
          cases hm : merge_q with
          | true =>
            have hqOld : F.qCur = some q := (hmerge_eq hm).trans hq
            exact (F.hq_sub q hqOld).2.2
          | false =>
            cases hqo : F.qCur with
            | none => exact (hqN_sub q hq).2.2.2 hm |>.1
            | some qOld =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨(hqN_sub q hq).2.2.2 hm |>.2.1 qOld hqo, (hqN_sub q hq).2.2.2 hm |>.1⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (poolStepPlain13 P ext_next edge_is_tri prev_q_alive merge_q) := by
  let chNext : Finset Plane :=
    insert F.pCur (if merge_q then F.charged else match F.qCur with | some q => insert q F.charged | none => F.charged)
  let F' : Frontier M :=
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
      hq_sub := fun q hq => by
        refine ⟨(hqN_sub q hq).1, (hqN_sub q hq).2.1, ?_⟩
        simp only [chNext, Finset.mem_insert]; push Not
        refine ⟨(hqN_sub q hq).2.2.1, ?_⟩
        cases hm : merge_q with
        | true =>
          have hqOld : F.qCur = some q := (hmerge_eq hm).trans hq
          exact (F.hq_sub q hqOld).2.2
        | false =>
          cases hqo : F.qCur with
          | none => exact (hqN_sub q hq).2.2.2 hm |>.1
          | some qOld =>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
            exact ⟨(hqN_sub q hq).2.2.2 hm |>.2.1 qOld hqo, (hqN_sub q hq).2.2.2 hm |>.1⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hfold : ∀ (xs acc : List DP13),
      SoundPool13 F' acc ∨ SoundPool13 F xs →
      SoundPool13 F' (xs.foldl (fun a d => paretoAdd13 a (d.stepPlain ext_next edge_is_tri prev_q_alive merge_q)) acc) := by
    intro xs
    induction xs with
    | nil =>
      intro acc hor
      rcases hor with ha | ⟨_, hx, _⟩
      · exact ha
      · cases hx
    | cons d tl ih =>
      intro acc hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with ha | ⟨x, hx, hxS⟩
      · exact Or.inl (SoundPool13.paretoAdd (Or.inl ha))
      · rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Or.inl (SoundPool13.paretoAdd (Or.inr
            (hxS.stepPlain hsNone pNext hpN_X hpN_not_proc hpN_not_ch hpN_only_p ext_next hpN_ext
              qNext edge_is_tri prev_q_alive merge_q htri hprevq hmerge_eq hqOld_not_pN hqOld_dist_pN hqN_sub)))
        · exact Or.inr ⟨x, hxtl, hxS⟩
  exact hfold P [] (Or.inr hP)

/-! ## Section 4: Anchor Initialization & Right-Anchor Contradiction Bridges (`la, ra ∈ {0, 1, 2}`) -/

/-- Left-anchor `la = 0` (`none`) start pool soundness at initial deg-3 vertex `p₀`. -/
theorem SoundPool13.initStartNone {M : MinimalCounterexample19_72}
    (p₀ : Plane) (hp₀ : p₀ ∈ M.X) (charged₀ : Finset Plane) (hch_sub : charged₀ ⊆ M.X)
    (hp₀_not_ch : p₀ ∉ charged₀) (edge0_tri : Bool)
    (hext : (unitNbs M.X p₀ ∩ charged₀).card ≤ if edge0_tri then 1 else 2) :
    SoundPool13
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
      (initStartPool 0 edge0_tri).1 := by
  refine ⟨DP13.initP0 (if edge0_tri then 1 else 2), by simp [initStartPool], ?_⟩
  exact SoundDP13.initP0 p₀ hp₀ charged₀ hch_sub hp₀_not_ch (if edge0_tri then 1 else 2) hext

/-- Left-anchor `la = 1` (`tri4`) start pool soundness across the preceding `tri4` anchor edge
`(pPrev, p₀)` with apex `qPrev`. -/
theorem SoundPool13.initStartTri4 {M : MinimalCounterexample19_72}
    (pPrev p₀ qPrev : Plane) (charged₀ : Finset Plane)
    (hpP_X : pPrev ∈ M.X) (hp₀_X : p₀ ∈ M.X) (hqP_X : qPrev ∈ M.X)
    (hch_sub : charged₀ ⊆ M.X) (hpP_not_ch : pPrev ∉ charged₀)
    (hp₀_ne_pP : p₀ ≠ pPrev) (hp₀_not_ch : p₀ ∉ charged₀)
    (hqP_ne_pP : qPrev ≠ pPrev) (hqP_ne_p₀ : qPrev ≠ p₀) (hqP_not_ch : qPrev ∉ charged₀)
    (hpP_ext : (unitNbs M.X pPrev ∩ charged₀).card ≤ 2)
    (hp₀_ext : (unitNbs M.X p₀ ∩ charged₀).card = 0)
    (edge0_tri : Bool) :
    SoundPool13
      { proc := {p₀, pPrev}
        hproc_sub := Finset.insert_subset hp₀_X (Finset.singleton_subset_iff.mpr hpP_X)
        charged := insert pPrev charged₀
        hcharged_sub := Finset.insert_subset hpP_X hch_sub
        pCur := p₀
        hp_mem := Finset.mem_insert_self p₀ {pPrev}
        hp_not_ch := by rw [Finset.mem_insert]; push Not; exact ⟨hp₀_ne_pP, hp₀_not_ch⟩
        qCur := some qPrev
        sCur := none
        hq_sub := fun q hq => by
          cases hq
          refine ⟨hqP_X, ?_, ?_⟩
          · rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hqP_ne_p₀, hqP_ne_pP⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hqP_ne_pP, hqP_not_ch⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (initStartPool 1 edge0_tri).1 := by
  have h0 := SoundDP13.initP0 pPrev hpP_X charged₀ hch_sub hpP_not_ch 2 hpP_ext
  have h1 := h0.stepPlain rfl p₀ hp₀_X (by simp [hp₀_ne_pP]) hp₀_not_ch
    (fun x hx _ => Finset.mem_singleton.mp hx) 0 (le_of_eq hp₀_ext)
    (some qPrev) true false false rfl rfl (fun h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun q' hq' => by
      cases hq'
      refine ⟨hqP_X, ?_, hqP_ne_pP, fun _ => ⟨hqP_not_ch, (fun _ h => by cases h), fun x hx _ => Finset.mem_singleton.mp hx⟩⟩
      rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hqP_ne_p₀, hqP_ne_pP⟩)
  exact ⟨(DP13.initP0 2).stepPlain 0 true false false, by simp [initStartPool], h1⟩

/-- Left-anchor `la = 2` (`m1`) start pool soundness across the preceding `M1` anchor edge `(pPrev, p₀)`. -/
theorem SoundPool13.initStartM1 {M : MinimalCounterexample19_72}
    (pPrev p₀ : Plane) (charged₀ : Finset Plane)
    (hpP_X : pPrev ∈ M.X) (hp₀_X : p₀ ∈ M.X)
    (hch_sub : charged₀ ⊆ M.X) (hpP_not_ch : pPrev ∉ charged₀)
    (hp₀_ne_pP : p₀ ≠ pPrev) (hp₀_not_ch : p₀ ∉ charged₀)
    (hpP_ext : (unitNbs M.X pPrev ∩ charged₀).card ≤ 2)
    (edge0_tri : Bool)
    (hp₀_ext : (unitNbs M.X p₀ ∩ charged₀).card ≤ if edge0_tri then 0 else 1) :
    SoundPool13
      { proc := {p₀, pPrev}
        hproc_sub := Finset.insert_subset hp₀_X (Finset.singleton_subset_iff.mpr hpP_X)
        charged := insert pPrev charged₀
        hcharged_sub := Finset.insert_subset hpP_X hch_sub
        pCur := p₀
        hp_mem := Finset.mem_insert_self p₀ {pPrev}
        hp_not_ch := by rw [Finset.mem_insert]; push Not; exact ⟨hp₀_ne_pP, hp₀_not_ch⟩
        qCur := none
        sCur := none
        hq_sub := fun _ h => by cases h
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (initStartPool 2 edge0_tri).1 := by
  have h0 := SoundDP13.initP0 pPrev hpP_X charged₀ hch_sub hpP_not_ch 2 hpP_ext
  have h1 := h0.stepPlain rfl p₀ hp₀_X (by simp [hp₀_ne_pP]) hp₀_not_ch
    (fun x hx _ => Finset.mem_singleton.mp hx) (if edge0_tri then 0 else 1) hp₀_ext
    none false false false rfl rfl (fun h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
  exact ⟨(DP13.initP0 2).stepPlain (if edge0_tri then 0 else 1) false false false, by simp [initStartPool], h1⟩

/-- Right-anchor `ra = 0` (`none`) contradiction on a sound `DP13` pool. -/
theorem SoundPool13.closeRightAnchorNone_contradiction {M : MinimalCounterexample19_72}
    {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (E_right : Finset Plane)
    (hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (hE_card : E_right.card ≤ if tL_last then 1 else 2)
    (hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right)
    (htL : F.qCur.isSome = tL_last)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 0 = true) : False := by
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightAnchor13 d tL_last 0 :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  simp only [closeRightAnchor13, beq_self_eq_true, ↓reduceIte] at hge
  let F1 : Frontier M :=
    { F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hcs : SoundDP13 F1 d.closeS := hsound.closeS
  have hcov1 : ∀ x ∈ F1.proc, unitNbs M.X x ⊆ F1.charged ∪ F1.deferred ∪ E_right := by
    intro x hx v hv
    have h1 := hcov_end x hx hv
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with (hc | hd) | he
    · left; left
      show v ∈ match F.sCur with | some u => insert u F.charged | none => F.charged
      cases hs : F.sCur with
      | none => exact hc
      | some u => exact Finset.mem_insert_of_mem hc
    · unfold Frontier.deferred at hd ⊢
      cases hs : F.sCur with
      | none =>
        rw [hs] at hd; left; right; exact hd
      | some u =>
        rw [hs, Finset.mem_insert] at hd
        rcases hd with hv_eq | hd'
        · subst hv_eq; left; left
          show v ∈ match F.sCur with | some u => insert u F.charged | none => F.charged
          rw [hs]; exact Finset.mem_insert_self v F.charged
        · left; right; exact hd'
    · right; exact he
  exact SoundDP13.closeRight_contradiction (F := F1) E_right hE_only_p hE_card hcov1 htL hcs hge

/-- Right-anchor `ra = 0` (`none`) contradiction on a sound `DP13` pool with `F.preSet` support. -/
theorem SoundPool13.closeRightAnchorNone_preSet_contradiction {M : MinimalCounterexample19_72}
    {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (E_right : Finset Plane)
    (hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur ∨ v ∈ F.preSet)
    (hE_card : E_right.card ≤ if tL_last then 1 else 2)
    (hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right)
    (htL : F.qCur.isSome = tL_last)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 0 = true) : False := by
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightAnchor13 d tL_last 0 :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  simp only [closeRightAnchor13, beq_self_eq_true, ↓reduceIte] at hge
  let F1 : Frontier M :=
    { F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hcs : SoundDP13 F1 d.closeS := hsound.closeS
  have hcov1 : ∀ x ∈ F1.proc, unitNbs M.X x ⊆ F1.charged ∪ F1.deferred ∪ E_right := by
    intro x hx v hv
    have h1 := hcov_end x hx hv
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with (hc | hd) | he
    · left; left
      show v ∈ match F.sCur with | some u => insert u F.charged | none => F.charged
      cases hs : F.sCur with
      | none => exact hc
      | some u => exact Finset.mem_insert_of_mem hc
    · unfold Frontier.deferred at hd ⊢
      cases hs : F.sCur with
      | none =>
        rw [hs] at hd; left; right; exact hd
      | some u =>
        rw [hs, Finset.mem_insert] at hd
        rcases hd with hv_eq | hd'
        · subst hv_eq; left; left
          show v ∈ match F.sCur with | some u => insert u F.charged | none => F.charged
          rw [hs]; exact Finset.mem_insert_self v F.charged
        · left; right; exact hd'
    · right; exact he
  exact SoundDP13.closeRight_contradiction_preSet (F := F1) E_right hE_only_p hE_card hcov1 htL hcs hge

private theorem DP13.ext_get {d₁ d₂ : DP13} (h : ∀ s, d₁.get s = d₂.get s) : d₁ = d₂ := by
  cases d₁; cases d₂
  simp only [DP13.mk.injEq]
  exact ⟨h .empty, h (.off false false false), h (.off false false true),
    h (.off false true false), h (.off false true true),
    h (.off true false false), h (.off true false true),
    h (.off true true false), h (.off true true true),
    h (.on false false), h (.on false true), h (.on true false), h (.on true true)⟩

private lemma le_foldl_max_mem {α : Type*} (l : List α) (f : α → Int) (acc : Int) {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun a y => max a (f y)) acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with hxa | hxtl
    · subst hxa; exact le_trans (le_max_right acc (f x)) (le_foldl_max tl f (max acc (f x)))
    · exact ih (max acc (f a)) hxtl

/-- Helper: `stepPlain` never populates `cs = true`, so `closeS` is the identity on its output. -/
theorem DP13.stepPlain_get_cs_true (d : DP13) (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool)
    (s' : State13) (hcs : s'.cs = true) :
    (d.stepPlain ext_next edge_is_tri prev_q_alive merge_q).get s' = NEG := by
  unfold DP13.stepPlain
  rw [DP13.get_ofFn]
  have hfold : ∀ (l : List (State13 × Bool)),
      l.foldl (fun acc sb =>
        let (t, sc) := DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2
        max acc (if t == s' then sc else NEG)) NEG = NEG := by
    intro l
    induction l with
    | nil => rfl
    | cons sb tl ih =>
      simp only [List.foldl_cons]
      have hne : (DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2).1 ≠ s' := by
        intro heq
        have hcs_out : (DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2).1.cs = false := by
          dsimp only [DP13.stepPlainEdge]
          split_ifs <;> rfl
        rw [heq, hcs] at hcs_out
        cases hcs_out
      have hbeq : ((DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2).1 == s') = false :=
        beq_false_of_ne hne
      rw [hbeq]
      simpa using ih
  exact hfold DP13.stateBoolPairs

theorem DP13.stepPlain_closeS (d : DP13) (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool) :
    (d.stepPlain ext_next edge_is_tri prev_q_alive merge_q).closeS =
      d.stepPlain ext_next edge_is_tri prev_q_alive merge_q := by
  apply DP13.ext_get
  intro s
  cases s with
  | empty =>
    rw [DP13.closeS, DP13.get_ofFn]; rfl
  | off cp cq cs =>
    cases cs with
    | true =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      exact (DP13.stepPlain_get_cs_true d ext_next edge_is_tri prev_q_alive merge_q (.off cp cq true) rfl).symm
    | false =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      have hneg := DP13.stepPlain_get_cs_true d ext_next edge_is_tri prev_q_alive merge_q (.off cp cq true) rfl
      rw [hneg]
      simp only [gt_iff_lt, lt_irrefl, ↓reduceIte]
      exact max_eq_left (by
        simp only [DP13.stepPlain, DP13.get_ofFn]
        exact le_foldl_max _ _ _)
  | on cq cs =>
    cases cs with
    | true =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      exact (DP13.stepPlain_get_cs_true d ext_next edge_is_tri prev_q_alive merge_q (.on cq true) rfl).symm
    | false =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      have hneg := DP13.stepPlain_get_cs_true d ext_next edge_is_tri prev_q_alive merge_q (.on cq true) rfl
      rw [hneg]
      simp only [gt_iff_lt, lt_irrefl, ↓reduceIte]
      exact max_eq_left (by
        simp only [DP13.stepPlain, DP13.get_ofFn]
        exact le_foldl_max _ _ _)

/-- Helper: `closeM1NonTri` never populates `cs = true`, so `closeS` is the identity on its output. -/
theorem closeM1NonTri_get_cs_true (d : DP14) (s' : State13) (hcs : s'.cs = true) :
    (closeM1NonTri d).get s' = NEG := by
  unfold closeM1NonTri
  rw [DP13.get_ofFn]
  have hfold : ∀ (l : List M1State),
      l.foldl (fun acc s =>
        let v := d.get s
        if v ≤ NEG then acc
        else
          let sc := v + (if s.cs then W_N else 0)
          let t : State13 := if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false
          if t == s' then max acc sc else acc) NEG = NEG := by
    intro l
    induction l with
    | nil => rfl
    | cons s tl ih =>
      simp only [List.foldl_cons]
      by_cases hv : d.get s ≤ NEG
      · simp only [hv, ↓reduceIte]; exact ih
      · simp only [hv, ↓reduceIte]
        have hne : (if !s.ne then State13.empty else if s.xp then .on false false else .off s.cp false false) ≠ s' := by
          intro heq
          have hcs0 : (if !s.ne then State13.empty else if s.xp then .on false false else .off s.cp false false).cs = false := by
            split_ifs <;> rfl
          rw [heq, hcs] at hcs0; cases hcs0
        have hbeq : ((if !s.ne then State13.empty else if s.xp then .on false false else .off s.cp false false) == s') = false :=
          beq_false_of_ne hne
        rw [hbeq]; simpa using ih
  exact hfold M1State.all

theorem closeM1NonTri_closeS (d : DP14) : (closeM1NonTri d).closeS = closeM1NonTri d := by
  have hge_neg : ∀ s', NEG ≤ (closeM1NonTri d).get s' := by
    intro s'
    unfold closeM1NonTri
    rw [DP13.get_ofFn]
    have hinv : ∀ (l : List M1State) (acc : Int), NEG ≤ acc →
        NEG ≤ l.foldl (fun a s =>
          let v := d.get s
          if v ≤ NEG then a
          else
            let sc := v + (if s.cs then W_N else 0)
            let t : State13 := if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false
            if t == s' then max a sc else a) acc := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons s tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        by_cases hv : d.get s ≤ NEG
        · simp only [hv, ↓reduceIte]; exact ih acc h
        · simp only [hv, ↓reduceIte]
          by_cases ht : (if !s.ne then State13.empty else if s.xp then .on false false else .off s.cp false false) == s'
          · simp only [ht, ↓reduceIte]; exact ih _ (le_trans h (le_max_left _ _))
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact ih acc h
    exact hinv M1State.all NEG (le_refl NEG)
  apply DP13.ext_get
  intro s
  cases s with
  | empty =>
    rw [DP13.closeS, DP13.get_ofFn]; rfl
  | off cp cq cs =>
    cases cs with
    | true =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      exact (closeM1NonTri_get_cs_true d (.off cp cq true) rfl).symm
    | false =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      rw [closeM1NonTri_get_cs_true d (.off cp cq true) rfl]
      simp only [gt_iff_lt, lt_irrefl, ↓reduceIte]
      exact max_eq_left (hge_neg (.off cp cq false))
  | on cq cs =>
    cases cs with
    | true =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      exact (closeM1NonTri_get_cs_true d (.on cq true) rfl).symm
    | false =>
      rw [DP13.closeS, DP13.get_ofFn]; dsimp only
      rw [closeM1NonTri_get_cs_true d (.on cq true) rfl]
      simp only [gt_iff_lt, lt_irrefl, ↓reduceIte]
      exact max_eq_left (hge_neg (.on cq false))

/-- Splitting external penalty across `stepPlain` and `closeRightScore`:
if `a + b ≤ extTot` and `0 ≤ (d0.stepPlain extTot ...).closeRightScore edge_is_tri 0`, then
`0 ≤ (d0.stepPlain a ...).closeRightScore edge_is_tri b`! -/
theorem DP13.stepPlain_closeRightScore_split {d0 : DP13}
    {a b extTot : Nat} (hab : a + b ≤ extTot)
    {edge_is_tri prev_q_alive merge_q : Bool}
    (hge : 0 ≤ (d0.stepPlain extTot edge_is_tri prev_q_alive merge_q).closeRightScore edge_is_tri 0) :
    0 ≤ (d0.stepPlain a edge_is_tri prev_q_alive merge_q).closeRightScore edge_is_tri b := by
  set d_lo := d0.stepPlain extTot edge_is_tri prev_q_alive merge_q
  set d_hi := d0.stepPlain a edge_is_tri prev_q_alive merge_q
  unfold DP13.closeRightScore at hge ⊢
  rw [DP13.stepPlain_closeS] at hge ⊢
  have hlt : NEG < State13.all.foldl (fun acc s => max acc (
      if !s.ne then NEG else
        let v := d_lo.get s
        if v ≤ NEG then NEG else
          v + (if s.xp then ((0 : Nat) : Int) * W_N else if s.cp then W_N else 0) +
          (if edge_is_tri && s.cq then W_N else 0))) NEG :=
    lt_of_lt_of_le (by decide : NEG < 0) hge
  obtain ⟨s', _, hs'_eq⟩ := exists_eq_foldl_max_of_gt State13.all _ NEG hlt
  have hs'_ge : 0 ≤ (if !s'.ne then NEG else
      let v := d_lo.get s'
      if v ≤ NEG then NEG else
        v + (if s'.xp then ((0 : Nat) : Int) * W_N else if s'.cp then W_N else 0) +
        (if edge_is_tri && s'.cq then W_N else 0)) := hs'_eq ▸ hge
  have hne : s'.ne = true := by
    by_contra h; have hf := Bool.eq_false_iff.mpr h; simp [hf, NEG] at hs'_ge
  have hv_gt : NEG < d_lo.get s' := by
    by_contra h; push Not at h; simp [hne, h, NEG] at hs'_ge
  simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_le.mpr hv_gt] at hs'_ge
  let f_lo : State13 × Bool → Int := fun sb =>
    let res := DP13.stepPlainEdge sb.1 (d0.closeS.get sb.1) extTot edge_is_tri prev_q_alive merge_q sb.2
    if res.1 == s' then res.2 else NEG
  let f_hi : State13 × Bool → Int := fun sb =>
    let res := DP13.stepPlainEdge sb.1 (d0.closeS.get sb.1) a edge_is_tri prev_q_alive merge_q sb.2
    if res.1 == s' then res.2 else NEG
  have hlo_def : d_lo.get s' = DP13.stateBoolPairs.foldl (fun acc sb => max acc (f_lo sb)) NEG := by
    simp [d_lo, DP13.stepPlain, DP13.get_ofFn, f_lo]
  have hhi_def : d_hi.get s' = DP13.stateBoolPairs.foldl (fun acc sb => max acc (f_hi sb)) NEG := by
    simp [d_hi, DP13.stepPlain, DP13.get_ofFn, f_hi]
  have hlt_lo : NEG < DP13.stateBoolPairs.foldl (fun acc sb => max acc (f_lo sb)) NEG := hlo_def ▸ hv_gt
  obtain ⟨sb, hsb_mem, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs f_lo NEG hlt_lo
  have hval_hi_le : f_hi sb ≤ d_hi.get s' := by
    rw [hhi_def]; exact le_foldl_max_mem DP13.stateBoolPairs f_hi NEG hsb_mem
  have hgt' : NEG < f_lo sb := hsb_eq ▸ hlt_lo
  have hbound : d_lo.get s' ≤ d_hi.get s' + (if s'.xp then (b : Int) * W_N else 0) := by
    rw [hlo_def, ← hsb_eq]
    dsimp only [f_lo, f_hi, DP13.stepPlainEdge] at hgt' hval_hi_le ⊢
    by_cases hguard : d0.closeS.get sb.1 ≤ NEG || (sb.1.xp && sb.2)
    · simp [hguard] at hgt'
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hgt' hval_hi_le ⊢
      set t_out : State13 :=
        if !(sb.1.ne || sb.2) then .empty
        else if sb.2 then .on (if merge_q then (sb.1.cq || sb.1.xp || sb.2) else if edge_is_tri then (sb.1.xp || sb.2) else false) false
        else .off sb.1.xp (if merge_q then (sb.1.cq || sb.1.xp || sb.2) else if edge_is_tri then (sb.1.xp || sb.2) else false) false
      have ht_eq : t_out = s' := by
        by_contra hne_t
        have hbf : (t_out == s') = false := beq_false_of_ne hne_t
        have hgt_t : NEG < (if t_out == s' then
            d0.closeS.get sb.1 + (if sb.2 then W_S + (extTot : Int) * W_N else 0) +
            (if !sb.1.xp && (sb.1.cp || sb.2) then W_N else 0) +
            (if !merge_q && prev_q_alive && (sb.1.cq || sb.1.xp) then W_N else 0) else NEG) := hgt'
        rw [hbf] at hgt_t
        simp at hgt_t
      have ht_beq : (t_out == s') = true := beq_iff_eq.mpr ht_eq
      simp only [t_out, ht_beq, ↓reduceIte] at hval_hi_le ⊢
      have hs'xp : s'.xp = sb.2 := by
        rw [← ht_eq]
        cases hxn : sb.2 with
        | true => simp [t_out, hxn, State13.xp]
        | false => cases hne1 : sb.1.ne <;> simp [t_out, hxn, hne1, State13.xp]
      rw [hs'xp]
      cases hxn : sb.2 with
      | false =>
        simp only [hxn, Bool.false_eq_true, ↓reduceIte, add_zero] at hval_hi_le ⊢
        exact hval_hi_le
      | true =>
        simp only [hxn, ↓reduceIte] at hval_hi_le ⊢
        have hWN : W_N ≤ 0 := by decide
        have habi : (a : Int) + (b : Int) ≤ (extTot : Int) := by exact_mod_cast hab
        have hmul : (extTot : Int) * W_N ≤ ((a : Int) + (b : Int)) * W_N :=
          mul_le_mul_of_nonpos_right habi hWN
        linarith
  have hv_hi_gt : NEG < d_hi.get s' := by
    have hb_nonpos : (if s'.xp then (b : Int) * W_N else 0) ≤ 0 := by
      cases s'.xp with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b) (by decide)
    linarith
  have hmem_le := le_foldl_max_mem State13.all (fun s =>
      if !s.ne then NEG else
        let v := d_hi.get s
        if v ≤ NEG then NEG else
          v + (if s.xp then (b : Int) * W_N else if s.cp then W_N else 0) +
          (if edge_is_tri && s.cq then W_N else 0)) NEG (State13.mem_all s')
  refine le_trans ?_ hmem_le
  simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_le.mpr hv_hi_gt]
  cases hxp : s'.xp <;> simp [hxp] at hs'_ge hbound ⊢ <;> linarith

/-- Splitting `closeRightScore false 2` on `closeM1NonTri d` into `chargeXp 1` + `closeRightScore false 1`. -/
theorem closeM1NonTri_chargeXp_closeRightScore {d : DP14}
    (hge : 0 ≤ (closeM1NonTri d).closeRightScore false 2) :
    0 ≤ ((closeM1NonTri d).chargeXp 1).closeRightScore false 1 := by
  set d0 := closeM1NonTri d
  set d1 := d0.chargeXp 1
  unfold DP13.closeRightScore at hge ⊢
  rw [closeM1NonTri_closeS] at hge
  have hlt : NEG < State13.all.foldl (fun acc s => max acc (
      if !s.ne then NEG else
        let v := d0.get s
        if v ≤ NEG then NEG else
          v + (if s.xp then ((2 : Nat) : Int) * W_N else if s.cp then W_N else 0) +
          (if false && s.cq then W_N else 0))) NEG :=
    lt_of_lt_of_le (by decide : NEG < 0) hge
  obtain ⟨s', _, hs'_eq⟩ := exists_eq_foldl_max_of_gt State13.all _ NEG hlt
  have hs'_ge : 0 ≤ (if !s'.ne then NEG else
      let v := d0.get s'
      if v ≤ NEG then NEG else
        v + (if s'.xp then ((2 : Nat) : Int) * W_N else if s'.cp then W_N else 0) +
        (if false && s'.cq then W_N else 0)) := hs'_eq ▸ hge
  have hne : s'.ne = true := by
    by_contra h; have hf := Bool.eq_false_iff.mpr h; simp [hf, NEG] at hs'_ge
  have hv_gt : NEG < d0.get s' := by
    by_contra h; push Not at h; simp [hne, h, NEG] at hs'_ge
  simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_le.mpr hv_gt, Bool.false_and, add_zero] at hs'_ge
  have hcs_f : s'.cs = false := by
    by_contra h
    have ht : s'.cs = true := by cases hc : s'.cs <;> simp_all
    have hneg := closeM1NonTri_get_cs_true d s' ht
    change d0.get s' = NEG at hneg
    linarith
  have hd1_val : d1.get s' = d0.get s' + (if s'.xp then W_N else 0) := by
    simp only [d1, DP13.chargeXp, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      DP13.get_ofFn, not_le.mpr hv_gt, Nat.cast_one, one_mul]
    cases s'.xp <;> simp
  have hd1_le_cs : d1.get s' ≤ d1.closeS.get s' := by
    cases s' with
    | empty => simp [State13.ne] at hne
    | off cp cq cs =>
      simp only [State13.cs] at hcs_f; subst hcs_f
      rw [DP13.closeS, DP13.get_ofFn]; exact le_max_left _ _
    | on cq cs =>
      simp only [State13.cs] at hcs_f; subst hcs_f
      rw [DP13.closeS, DP13.get_ofFn]; exact le_max_left _ _
  have hd1_gt : NEG < d1.closeS.get s' := by
    have hW : W_N = -19 := rfl
    have hN : NEG < -100 := by decide
    cases hxp : s'.xp <;> simp [hxp] at hs'_ge hd1_val <;> linarith
  have hmem_le := le_foldl_max_mem State13.all (fun s =>
      if !s.ne then NEG else
        let v := d1.closeS.get s
        if v ≤ NEG then NEG else
          v + (if s.xp then ((1 : Nat) : Int) * W_N else if s.cp then W_N else 0) +
          (if false && s.cq then W_N else 0)) NEG (State13.mem_all s')
  refine le_trans ?_ hmem_le
  simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_le.mpr hd1_gt, Bool.false_and, add_zero]
  cases hxp : s'.xp <;> simp [hxp] at hs'_ge hd1_val ⊢ <;> linarith

/-- Right-anchor `ra = 1` (`tri4`) contradiction on a sound `DP13` pool. -/
theorem SoundPool13.closeRightAnchorTri4_contradiction {M : MinimalCounterexample19_72}
    {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (pNext qNext : Plane) (E_pN : Finset Plane)
    (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc) (hpN_not_ch : pNext ∉ F.charged)
    (hpN_not_s : ∀ u, F.sCur = some u → pNext ≠ u)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (hE_card : E_pN.card ≤ 2)
    (hE_only_pN : ∀ v ∈ E_pN, ∀ x ∈ insert pNext F.proc, dist x v = 1 → x = pNext)
    (htL : F.qCur.isSome = tL_last)
    (hmerge_eq : tL_last = true → F.qCur = some qNext)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext)
    (hqN_sub : qNext ∈ M.X ∧ qNext ∉ insert pNext F.proc ∧ qNext ≠ F.pCur ∧
      (tL_last = false → qNext ∉ F.charged ∧ (∀ u, F.sCur = some u → qNext ≠ u) ∧
        (∀ x ∈ F.proc, dist x qNext = 1 → x = F.pCur)))
    (hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur (insert qNext E_pN))
    (hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ {pNext, qNext})
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 1 = true) : False := by
  classical
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightAnchor13 d tL_last 1 :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  simp only [closeRightAnchor13, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true] at hge
  let ch1 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  let F1 : Frontier M :=
    { F with
      charged := ch1
      hcharged_sub := by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hcs : SoundDP13 F1 d.closeS := hsound.closeS
  have hpN_not_ch1 : pNext ∉ ch1 := by
    dsimp only [ch1]; cases hs : F.sCur with
    | none => exact hpN_not_ch
    | some u => rw [Finset.mem_insert]; push Not; exact ⟨hpN_not_s u hs, hpN_not_ch⟩
  have hEin_sub : unitNbs M.X pNext ∩ ch1 ⊆ E_pN ∩ ch1 := by
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    refine ⟨?_, hv.2⟩
    have h1 := hcov_pN hv.1
    rw [Finset.mem_insert, Finset.mem_insert] at h1
    rcases h1 with hvp | hvq | hE
    · subst hvp
      exact absurd hv.2 (by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩)
    · subst hvq
      exfalso
      cases ht : tL_last with
      | true =>
        have hq := hmerge_eq ht
        have hq_not_ch1 : v ∉ ch1 := by
          dsimp only [ch1]; cases hs : F.sCur with
          | none => exact (F.hq_sub v hq).2.2
          | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne v u hq hs, (F.hq_sub v hq).2.2⟩
        exact hq_not_ch1 hv.2
      | false =>
        have hq_not_ch1 : v ∉ ch1 := by
          dsimp only [ch1]; cases hs : F.sCur with
          | none => exact (hqN_sub.2.2.2 ht).1
          | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hqN_sub.2.2.2 ht).2.1 u hs, (hqN_sub.2.2.2 ht).1⟩
        exact hq_not_ch1 hv.2
    · exact hE
  let E_out : Finset Plane := E_pN \ ch1
  have hab : (unitNbs M.X pNext ∩ ch1).card + E_out.card ≤ 2 := by
    dsimp only [E_out]
    have h1 := Finset.card_le_card hEin_sub
    have h2 : (E_pN ∩ ch1).card + (E_pN \ ch1).card = E_pN.card := Finset.card_inter_add_card_sdiff E_pN ch1
    omega
  have hge_split := DP13.stepPlain_closeRightScore_split hab hge
  have hstep := SoundDP13.stepPlain (F := F1) rfl pNext hpN_X hpN_not_proc hpN_not_ch1 hpN_only_p
    (unitNbs M.X pNext ∩ ch1).card (le_refl _)
    (some qNext) true tL_last tL_last rfl htL hmerge_eq hqOld_not_pN
    (fun hf q hq => by rw [hq] at htL; simp [hf] at htL)
    (fun q' hq' => by
      cases hq'
      refine ⟨hqN_sub.1, hqN_sub.2.1, hqN_sub.2.2.1, fun hf => ?_⟩
      refine ⟨?_, fun q hq => by rw [hq] at htL; simp [hf] at htL, (hqN_sub.2.2.2 hf).2.2⟩
      show qNext ∉ ch1
      dsimp only [ch1]; cases hs : F.sCur with
      | none => exact (hqN_sub.2.2.2 hf).1
      | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hqN_sub.2.2.2 hf).2.1 u hs, (hqN_sub.2.2.2 hf).1⟩)
    hcs
  have hcov_end : ∀ x ∈ insert pNext F.proc,
      unitNbs M.X x ⊆
        insert F.pCur (if tL_last then ch1 else match F.qCur with | some q => insert q ch1 | none => ch1) ∪
        {qNext, pNext} ∪ E_out := by
    intro x hx v hv
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxP
    · have h1 := hcov_pN hv
      rw [Finset.mem_insert, Finset.mem_insert] at h1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with rfl | rfl | hE
      · left; left; left; rfl
      · left; right; left; rfl
      · by_cases hvc : v ∈ ch1
        · left; left; right
          cases ht : tL_last with
          | true => exact hvc
          | false =>
            cases hq : F.qCur with
            | none => exact hvc
            | some q => exact Finset.mem_insert_of_mem hvc
        · right; exact Finset.mem_sdiff.mpr ⟨hE, hvc⟩
    · have h1 := hcov_proc x hxP hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      rcases h1 with (hc | hd) | (rfl | rfl)
      · left; left; right
        have hvc : v ∈ ch1 := by
          dsimp only [ch1]; cases hs : F.sCur with
          | none => exact hc
          | some u => exact Finset.mem_insert_of_mem hc
        cases ht : tL_last with
        | true => exact hvc
        | false =>
          cases hq : F.qCur with
          | none => exact hvc
          | some q => exact Finset.mem_insert_of_mem hvc
      · unfold Frontier.deferred at hd
        cases hs : F.sCur with
        | none =>
          rw [hs] at hd
          cases hq : F.qCur with
          | none =>
            rw [hq, Finset.mem_singleton] at hd; subst hd
            left; left; left; rfl
          | some q =>
            rw [hq, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with hvq | hvp
            · subst hvq
              cases ht : tL_last with
              | true =>
                have hqq : v = qNext := Option.some.inj (hq.symm.trans (hmerge_eq ht))
                subst hqq; left; right; left; rfl
              | false =>
                rw [hq] at htL; simp [ht] at htL
            · subst hvp; left; left; left; rfl
        | some u =>
          rw [hs, Finset.mem_insert] at hd
          rcases hd with hvu | hd'
          · subst hvu; left; left; right
            have hvc : v ∈ ch1 := by dsimp only [ch1]; rw [hs]; exact Finset.mem_insert_self v F.charged
            cases ht : tL_last with
            | true => exact hvc
            | false =>
              cases hq : F.qCur with
              | none => exact hvc
              | some q => exact Finset.mem_insert_of_mem hvc
          · cases hq : F.qCur with
            | none =>
              rw [hq, Finset.mem_singleton] at hd'; subst hd'
              left; left; left; rfl
            | some q =>
              rw [hq, Finset.mem_insert, Finset.mem_singleton] at hd'
              rcases hd' with hvq | hvp
              · subst hvq
                cases ht : tL_last with
                | true =>
                  have hqq : v = qNext := Option.some.inj (hq.symm.trans (hmerge_eq ht))
                  subst hqq; left; right; left; rfl
                | false =>
                  rw [hq] at htL; simp [ht] at htL
              · subst hvp; left; left; left; rfl
      · left; right; right; rfl
      · left; right; left; rfl
  exact hstep.closeRight_contradiction E_out
    (fun v hv => hE_only_pN v (Finset.mem_sdiff.mp hv).1) (le_refl _) hcov_end rfl hge_split

/-- Right-anchor `ra = 2` (`m1`) contradiction on a sound `DP13` pool. -/
theorem SoundPool13.closeRightAnchorM1_contradiction {M : MinimalCounterexample19_72}
    {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (E_cur : Finset Plane) (pNext : Plane) (E_pN : Finset Plane)
    (hEcur_sub : E_cur ⊆ M.X) (hEcur_not_p : F.pCur ∉ E_cur)
    (hEcur_not_q : ∀ q, F.qCur = some q → q ∉ E_cur)
    (hEcur_only_p : ∀ v ∈ E_cur, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur)
    (hEcur_card : E_cur.card ≤ if tL_last then 0 else 1)
    (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc)
    (hpN_not_ch : pNext ∉ F.charged) (hpN_not_s : ∀ u, F.sCur = some u → pNext ≠ u)
    (hpN_not_Ecur : pNext ∉ E_cur)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (htL : F.qCur.isSome = tL_last)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext)
    (hqOld_dist_pN : ∀ q, F.qCur = some q → dist pNext q ≠ 1)
    (hE_card : E_pN.card ≤ 2)
    (hE_only_pN : ∀ v ∈ E_pN, ∀ x ∈ insert pNext F.proc, dist x v = 1 → x = pNext)
    (hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur E_pN)
    (hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_cur ∪ {pNext})
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 2 = true) : False := by
  classical
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightAnchor13 d tL_last 2 :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  simp only [closeRightAnchor13, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hge
  let ch1 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  let F1 : Frontier M :=
    { F with
      charged := ch1
      hcharged_sub := by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hcs : SoundDP13 F1 d.closeS := hsound.closeS
  have hchg := SoundDP13.chargeXp (F := F1) E_cur hEcur_sub
    hEcur_not_p hEcur_not_q (fun _ h => by cases h) hEcur_only_p
    (if tL_last then 0 else 1) hEcur_card hcs
  let ch2 : Finset Plane := ch1 ∪ E_cur
  have hpN_not_ch2 : pNext ∉ ch2 := by
    rw [Finset.mem_union]; push Not
    refine ⟨?_, hpN_not_Ecur⟩
    dsimp only [ch1]; cases hs : F.sCur with
    | none => exact hpN_not_ch
    | some u => rw [Finset.mem_insert]; push Not; exact ⟨hpN_not_s u hs, hpN_not_ch⟩
  have hEin_sub : unitNbs M.X pNext ∩ ch2 ⊆ E_pN ∩ ch2 := by
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    refine ⟨?_, hv.2⟩
    have h1 := hcov_pN hv.1
    rw [Finset.mem_insert] at h1
    rcases h1 with rfl | hE
    · exfalso
      rw [Finset.mem_union] at hv
      rcases hv.2 with hvc | hve
      · dsimp only [ch1] at hvc; cases hs : F.sCur with
        | none => rw [hs] at hvc; exact F.hp_not_ch hvc
        | some u =>
          rw [hs, Finset.mem_insert] at hvc
          rcases hvc with hpu | hch
          · exact (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem)
          · exact F.hp_not_ch hch
      · exact hEcur_not_p hve
    · exact hE
  let E_out : Finset Plane := E_pN \ ch2
  have hab : (unitNbs M.X pNext ∩ ch2).card + E_out.card ≤ 2 := by
    dsimp only [E_out]
    have h1 := Finset.card_le_card hEin_sub
    have h2 : (E_pN ∩ ch2).card + (E_pN \ ch2).card = E_pN.card := Finset.card_inter_add_card_sdiff E_pN ch2
    omega
  have hge_split := DP13.stepPlain_closeRightScore_split hab hge
  let F2 : Frontier M :=
    { F1 with
      charged := ch2
      hcharged_sub := Finset.union_subset F1.hcharged_sub hEcur_sub
      hp_not_ch := by
        show F1.pCur ∉ ch1 ∪ E_cur
        rw [Finset.mem_union]; push Not; exact ⟨F1.hp_not_ch, hEcur_not_p⟩
      hq_sub := fun q hq => ⟨(F1.hq_sub q hq).1, (F1.hq_sub q hq).2.1, by
        show q ∉ ch1 ∪ E_cur
        rw [Finset.mem_union]; push Not; exact ⟨(F1.hq_sub q hq).2.2, hEcur_not_q q hq⟩⟩
      hs_sub := fun _ h => by cases h }
  have hchg' : SoundDP13 F2 (d.closeS.chargeXp (if tL_last then 0 else 1)) := hchg
  have hstep := SoundDP13.stepPlain (F := F2) rfl pNext hpN_X hpN_not_proc hpN_not_ch2 hpN_only_p
    (unitNbs M.X pNext ∩ ch2).card (le_refl _)
    none false tL_last false rfl htL (fun h => by cases h) hqOld_not_pN
    (fun _ => hqOld_dist_pN) (fun _ h => by cases h) hchg'
  have hcov_end : ∀ x ∈ insert pNext F.proc,
      unitNbs M.X x ⊆
        insert F.pCur (match F.qCur with | some q => insert q ch2 | none => ch2) ∪
        {pNext} ∪ E_out := by
    intro x hx v hv
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxP
    · have h1 := hcov_pN hv
      rw [Finset.mem_insert] at h1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with rfl | hE
      · left; left; left; rfl
      · by_cases hvc : v ∈ ch2
        · left; left; right
          cases hq : F.qCur with
          | none => exact hvc
          | some q => exact Finset.mem_insert_of_mem hvc
        · right; exact Finset.mem_sdiff.mpr ⟨hE, hvc⟩
    · have h1 := hcov_proc x hxP hv
      simp only [Finset.mem_union, Finset.mem_singleton] at h1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with ((hc | hd) | he) | rfl
      · left; left; right
        have hvc : v ∈ ch2 := Finset.mem_union_left _ (by
          dsimp only [ch1]; cases hs : F.sCur with
          | none => exact hc
          | some u => exact Finset.mem_insert_of_mem hc)
        cases hq : F.qCur with
        | none => exact hvc
        | some q => exact Finset.mem_insert_of_mem hvc
      · unfold Frontier.deferred at hd
        cases hs : F.sCur with
        | none =>
          rw [hs] at hd
          cases hq : F.qCur with
          | none => rw [hq, Finset.mem_singleton] at hd; subst hd; left; left; left; rfl
          | some q =>
            rw [hq, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with hvq | hvp
            · subst hvq; left; left; right; exact Finset.mem_insert_self v ch2
            · subst hvp; left; left; left; rfl
        | some u =>
          rw [hs, Finset.mem_insert] at hd
          rcases hd with hvu | hd'
          · subst hvu; left; left; right
            have hvc : v ∈ ch2 := Finset.mem_union_left _ (by
              dsimp only [ch1]; rw [hs]; exact Finset.mem_insert_self v F.charged)
            cases hq : F.qCur with
            | none => exact hvc
            | some q => exact Finset.mem_insert_of_mem hvc
          · cases hq : F.qCur with
            | none => rw [hq, Finset.mem_singleton] at hd'; subst hd'; left; left; left; rfl
            | some q =>
              rw [hq, Finset.mem_insert, Finset.mem_singleton] at hd'
              rcases hd' with hvq | hvp
              · subst hvq; left; left; right; exact Finset.mem_insert_self v ch2
              · subst hvp; left; left; left; rfl
      · left; left; right
        have hvc : v ∈ ch2 := Finset.mem_union_right _ he
        cases hq : F.qCur with
        | none => exact hvc
        | some q => exact Finset.mem_insert_of_mem hvc
      · left; right; rfl
  exact hstep.closeRight_contradiction E_out
    (fun v hv => hE_only_pN v (Finset.mem_sdiff.mp hv).1) (le_refl _) hcov_end rfl hge_split

/-- Right-anchor `ra = 0` (`none`) contradiction on a sound `DP14` (`from_m1`) pool (2-hop-free via `F.preSet`). -/
theorem SoundPoolM1Out.closeRightAnchor14_none_contradiction {M : MinimalCounterexample19_72}
    {F : M1OutFrontier M} {P : List DP14}
    (wB pNext : Plane)
    (_hwB_X : wB ∈ M.X) (_hwB_not_proc : wB ∉ F.proc)
    (hwB_only : ∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet)
    (hpN_only : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur ∨ pNext ∈ F.preSet)
    (hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert wB (insert pNext (insOpt F.qLeft F.charged))))
    (hP : SoundPoolM1Out F P)
    (hall : poolCloseRightAnchor14NonNeg P 0 = true) : False := by
  classical
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ (closeM1NonTri d).closeRightScore false 2 := by
    have h0 : 0 ≤ closeRightAnchor14 d 0 := of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
    simp only [closeRightAnchor14, closeRightAnchor13, show (0 == 1) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, closeM1NonTri_closeS] at h0
    exact h0
  unfold DP13.closeRightScore at hge
  rw [closeM1NonTri_closeS] at hge
  set d0 := closeM1NonTri d
  set evalS : State13 → Int := fun s =>
    if !s.ne then NEG else
      let v := d0.get s
      if v ≤ NEG then NEG else
        v + (if s.xp then ((2 : Nat) : Int) * W_N else if s.cp then W_N else 0) +
        (if false && s.cq then W_N else 0)
  have hlt : NEG < State13.all.foldl (fun acc s => max acc (evalS s)) NEG :=
    lt_of_lt_of_le (by decide : NEG < 0) hge
  obtain ⟨s, _, hs_eq⟩ := exists_eq_foldl_max_of_gt State13.all evalS NEG hlt
  have hs_ge : 0 ≤ evalS s := hs_eq ▸ hge
  have hne : s.ne = true := by
    by_contra h; have hf := Bool.eq_false_iff.mpr h; dsimp only [evalS] at hs_ge; simp [hf, NEG] at hs_ge
  have hv_gt : NEG < d0.get s := by
    by_contra h; push Not at h; dsimp only [evalS] at hs_ge; simp [hne, h, NEG] at hs_ge
  dsimp only [evalS] at hs_ge
  simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_le.mpr hv_gt, Bool.false_and, add_zero] at hs_ge
  obtain ⟨T, pre', hsub, _hpre', hind, hneT, hxp, hcp, hw_pre, hpreSet, hsc⟩ :=
    SoundM1Out.closeNonTri_realizes (some wB) hsound s hv_gt
  have hmin := M.hmin_openNb T (hsub.trans F.hproc_sub) (hneT hne) hind
  let C0 : Finset Plane := openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')
  have hcard : (openNbPlane M.X T).card ≤ C0.card + (if s.xp then 2 else if s.cp then 1 else 0) := by
    cases hxp_b : s.xp with
    | true =>
      have hpT : F.pCur ∈ T := hxp.mpr hxp_b
      have hsub_all : openNbPlane M.X T ⊆ insert wB (insert pNext C0) := by
        intro v hv
        obtain ⟨hvX, hv_not_T, x, hxT, hdxv⟩ := Finset.mem_filter.mp hv
        have hc := hcov_proc x (hsub hxT) (Finset.mem_filter.mpr ⟨hvX, hdxv⟩)
        simp only [Finset.mem_insert] at hc ⊢
        rcases hc with rfl | rfl | rfl | hch
        · exact absurd hpT hv_not_T
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_left _ hch⟩))
      have h1 := Finset.card_le_card hsub_all
      have h2 := Finset.card_insert_le wB (insert pNext C0)
      have h3 := Finset.card_insert_le pNext C0
      simp only [↓reduceIte]; omega
    | false =>
      have hp_not_T : F.pCur ∉ T := fun h => by have := hxp.mp h; simp [hxp_b] at this
      have hTeq : T.erase F.pCur = T := Finset.erase_eq_of_notMem hp_not_T
      let Sp : Finset Plane := if s.cp then {F.pCur} else ∅
      have hsub_all : openNbPlane M.X T ⊆ C0 ∪ Sp := by
        intro v hv
        obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hv
        have hc := hcov_proc x (hsub hxT) (Finset.mem_filter.mpr ⟨hvX, hdxv⟩)
        simp only [Finset.mem_insert] at hc
        rcases hc with rfl | rfl | rfl | hch
        · rcases hcp hv with hcpT | hvPre
          · exact Finset.mem_union_right _ (by simp [Sp, hcpT])
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_right _ hvPre⟩)
        · rcases hwB_only x (hsub hxT) hdxv with rfl | hqx | hwp
          · exact absurd hxT hp_not_T
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_right _ (hw_pre v rfl x hqx hxT hv)⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_right _ (hpreSet v hwp (hTeq.symm ▸ hv))⟩)
        · rcases hpN_only x (hsub hxT) hdxv with rfl | hpp
          · exact absurd hxT hp_not_T
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_right _ (hpreSet v hpp (hTeq.symm ▸ hv))⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_union_left _ hch⟩)
      have h1 := le_trans (Finset.card_le_card hsub_all) (Finset.card_union_le C0 Sp)
      cases hcp_b : s.cp <;> simp only [Sp, hcp_b, Bool.false_eq_true, ↓reduceIte,
        Finset.card_empty, Finset.card_singleton, add_zero] at h1 ⊢ <;> exact h1
  have hWN : W_N ≤ 0 := by decide
  have hcardZ : ((openNbPlane M.X T).card : Int) ≤
      (C0.card : Int) + (if s.xp then 2 else if s.cp then 1 else 0) := by
    have h := Int.ofNat_le.mpr hcard
    cases hxp_b : s.xp <;> cases hcp_b : s.cp <;> simp [hxp_b, hcp_b] at h ⊢ <;> omega
  have hmul := mul_le_mul_of_nonpos_left hcardZ hWN
  have hW_rel : 0 ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T).card : Int) := by
    cases hxp_b : s.xp <;> cases hcp_b : s.cp <;> simp [hxp_b, hcp_b] at hs_ge hmul ⊢ <;> linarith
  have hWS_def : W_S = 53 := rfl
  have hWN_def : W_N = -19 := rfl
  have hminZ : (53 : Int) * (T.card : Int) < 19 * ((openNbPlane M.X T).card : Int) := by
    exact_mod_cast hmin
  linarith

/-- Right-anchor `ra = 2` (`m1`) contradiction on a sound `DP14` (`from_m1`) pool. -/
theorem SoundPoolM1Out.closeRightAnchor14_m1_contradiction {M : MinimalCounterexample19_72}
    {F : M1OutFrontier M} {P : List DP14}
    (wB pNext : Plane) (E_pN : Finset Plane)
    (hwB_X : wB ∈ M.X) (hwB_not_proc : wB ∉ F.proc)
    (hwB_only : ∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet)
    (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc)
    (hpN_not_ch : pNext ∉ insOpt F.qLeft F.charged) (hpN_ne_wB : pNext ≠ wB)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (hE_card : E_pN.card ≤ 2)
    (hE_only_pN : ∀ v ∈ E_pN, ∀ x ∈ insert pNext F.proc, dist x v = 1 → x = pNext)
    (hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur E_pN)
    (hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert wB (insert pNext (insOpt F.qLeft F.charged))))
    (hP : SoundPoolM1Out F P)
    (hall : poolCloseRightAnchor14NonNeg P 2 = true) : False := by
  classical
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightAnchor14 d 2 :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  simp only [closeRightAnchor14, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
    closeRightAnchor13, show (2 == 0) = false by decide, closeM1NonTri_closeS] at hge
  have h13 := hsound.closeNonTri_chargeXp wB hwB_X hwB_not_proc hwB_only
  let ch2 : Finset Plane := insert wB (insOpt F.qLeft F.charged)
  have hpN_not_ch2 : pNext ∉ ch2 := by
    rw [Finset.mem_insert]; push Not; exact ⟨hpN_ne_wB, hpN_not_ch⟩
  have hEin_sub : unitNbs M.X pNext ∩ ch2 ⊆ E_pN ∩ ch2 := by
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    refine ⟨?_, hv.2⟩
    have h1 := hcov_pN hv.1
    rw [Finset.mem_insert] at h1
    rcases h1 with rfl | hE
    · exfalso
      rw [Finset.mem_insert] at hv
      rcases hv.2 with hpw | hch
      · exact hwB_not_proc (hpw ▸ F.hp_mem)
      · exact notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2) hch
    · exact hE
  let E_out : Finset Plane := E_pN \ ch2
  have hab : (unitNbs M.X pNext ∩ ch2).card + E_out.card ≤ 2 := by
    dsimp only [E_out]
    have h1 := Finset.card_le_card hEin_sub
    have h2 : (E_pN ∩ ch2).card + (E_pN \ ch2).card = E_pN.card := Finset.card_inter_add_card_sdiff E_pN ch2
    omega
  have hge_split := DP13.stepPlain_closeRightScore_split hab hge
  have hstep := SoundDP13.stepPlain rfl pNext hpN_X hpN_not_proc hpN_not_ch2 hpN_only_p
    (unitNbs M.X pNext ∩ ch2).card (le_refl _)
    none false false false rfl rfl (fun h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by cases h) h13
  have hcov_end : ∀ x ∈ insert pNext F.proc,
      unitNbs M.X x ⊆ insert F.pCur ch2 ∪ {pNext} ∪ E_out := by
    intro x hx v hv
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxP
    · have h1 := hcov_pN hv
      rw [Finset.mem_insert] at h1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with rfl | hE
      · left; left; left; rfl
      · by_cases hvc : v ∈ ch2
        · left; left; right; exact hvc
        · right; exact Finset.mem_sdiff.mpr ⟨hE, hvc⟩
    · have h1 := hcov_proc x hxP hv
      simp only [Finset.mem_insert] at h1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with rfl | hvw | rfl | hc
      · left; left; left; rfl
      · subst hvw; left; left; right; exact Finset.mem_insert_self v _
      · left; right; rfl
      · left; left; right; exact Finset.mem_insert_of_mem hc
  exact hstep.closeRight_contradiction E_out
    (fun v hv => hE_only_pN v (Finset.mem_sdiff.mp hv).1) (le_refl _) hcov_end rfl hge_split

end Erdos1066.Lower19_72.DPRuleCheck
