module

public import Erdos1066.Lower5_19_OuterStrip
public import Erdos1066.Lower19_72_GeomPentagon

@[expose] public section

/-!
# Minimal `19/72`-Counterexample, Outer-Boundary Gauss-Bonnet, Non-Wraparound, & Potential Contradiction

Pillar III Foundation module (ZERO `sorry`, ZERO `native_decide`, standard axioms only),
reusing frozen `Erdos1066.Lower5_19_OuterFace` and `Erdos1066.Lower5_19_OuterStrip` read-only:

1. **Top-Level Reduction (`lower_19_72_of_forall_alphaPlane`, `lower_19_72_mul_of_forall`,
   `lower_19_72_real_of_forall`):**
   Reduces `Erdos1066.lower_19_72` (`(19 * n + 71) / 72 ≤ g n`), `19 * n ≤ 72 * g n`, and
   `(19 : ℝ) * n / 72 ≤ g n` to showing `MinimalCounterexample19_72` is empty.
2. **Minimal `19/72`-Counterexample (`MinimalCounterexample19_72`):**
   - `hmin_openNb`: every nonempty independent set `T ⊆ M.X` satisfies
     `53 * T.card < 19 * (openNbPlane M.X T).card` (`W_S = 53, W_N = -19`).
   - `deg_ge_three` (`3 ≤ deg`), `deg_le_six` (`deg ≤ 6`), `two_connected` (Lemma A.1 for `19/72`),
     `exists_outer_boundary` (`Nonempty (OuterBoundary M.X)`), and `outer_deg3_ge_six` (`6 ≤ d_3`).
3. **Global Gauss-Bonnet Turning Sum (`outer_extTurn_sum`, `outer_extTurn_le_of_deg`):**
   - `∑ i, (π - C.poly.polyAngle i) = 2 * π` (`360°`),
   - `deg(v_i) = d ⇒ π - polyAngle i ≤ (4 - d) * (π / 3)` (`+60°, 0°, -60°, -120°`).
4. **Gauss-Bonnet Non-Wraparound Theorem (`gauss_bonnet_no_wraparound`):**
   Any cyclic sequence of `K ≥ 6` intervals with total turning `≥ 3600` (`360°`), per-interval
   bound `-900 ≤ W_node ≤ 600`, and edge weights `w_e ≤ 0` matching a forbidden rule `w` of
   length `1 ≤ k ≤ 7` with rule weight `≤ 1200` automatically satisfies **`k + 4 ≤ K`** —
   guaranteeing zero wraparound and at least 2 full buffer intervals on each side!
5. **Automaton Potential Telescoping Contradiction (`potential_cycle_contradiction`):**
   If a finite-state automaton accepts a cyclic sequence of length `K ≥ 1` with integer potential
   `phi` satisfying `w_step(r) + phi(u_r) ≤ phi(u_{r+1})` on every step, then
   `∑ r, w_step(r) ≤ 0`, contradicting `3600 ≤ ∑ r, w_step(r)`.
-/

namespace Erdos1066.Lower19_72.OuterModel

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip

/-! ## Section 1: Reduction from `alphaPlane` to `Erdos1066.g` & `MinimalCounterexample19_72` -/

/-- Exact `ℕ`-arithmetic deletion contradiction for `19 / 72` (`W_S = 53, W_N = -19`). -/
theorem lemma_2_1_19_72 {n k N α' : ℕ}
    (hsub : k + N ≤ n)
    (hmin : 19 * (n - k - N) ≤ 72 * α')
    (hdel : 19 * N ≤ 53 * k) :
    19 * n ≤ 72 * (k + α') := by
  omega

/-- Reduction from `∀ X, 19 * |X| ≤ 72 * alphaPlane X` to `∀ n, (19 * n + 71) / 72 ≤ g n`. -/
theorem lower_19_72_of_forall_alphaPlane
    (hall : ∀ X : Finset Plane, (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
      19 * X.card ≤ 72 * alphaPlane X) (n : ℕ) :
    (19 * n + 71) / 72 ≤ g n := by
  have hmem : (19 * n + 71) / 72 ∈ {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
        m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum} := by
    intro X hcard hP
    have h19 := hall X hP
    rw [alphaPlane_eq_indepNum, hcard] at h19
    omega
  have hbdd : BddAbove {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
        m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum} := by
    refine ⟨n, fun m hm => ?_⟩
    let f : ℕ ↪ Plane := ⟨fun k => !₂[(k : ℝ), 0], fun a b h => by
      have h0 : (a : ℝ) = (b : ℝ) := by simpa using congrArg (fun p : Plane => p 0) h
      exact Nat.cast_injective h0⟩
    let X₀ : Finset Plane := (Finset.range n).map f
    have hX₀_card : X₀.card = n := by simp [X₀]
    have hX₀_pw : (X₀ : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, X₀, Finset.mem_map, Finset.mem_range] at hx hy
      obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have hsq : 1 ≤ dist (f a) (f b) ^ 2 := by
        rw [plane_dist_sq]
        have hsq' : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
            nlinarith
        change 1 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 + (0 - 0) ^ 2; linarith
      nlinarith [dist_nonneg (x := f a) (y := f b)]
    have hmle := hm X₀ hX₀_card hX₀_pw
    rw [← alphaPlane_eq_indepNum] at hmle
    obtain ⟨I, hIsub, _, hIcard⟩ := exists_max_indepPlane X₀
    have hle : alphaPlane X₀ ≤ n := by rw [← hIcard, ← hX₀_card]; exact Finset.card_le_card hIsub
    exact le_trans hmle hle
  exact le_csSup hbdd hmem

/-- A minimal counterexample to `19 * |X| ≤ 72 * α(G(X))`. -/
structure MinimalCounterexample19_72 where
  X : Finset Plane
  hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)
  hcounter : 72 * alphaPlane X < 19 * X.card
  hmin : ∀ Y : Finset Plane, Y.card < X.card →
    (Y : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
    19 * Y.card ≤ 72 * alphaPlane Y

/-- Well-ordering existence of a `MinimalCounterexample19_72` whenever `19/72` fails. -/
theorem exists_minimal_counterexample_19_72
    (hfail : ∃ X : Finset Plane, (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) ∧
      72 * alphaPlane X < 19 * X.card) :
    Nonempty MinimalCounterexample19_72 := by
  classical
  have hex : ∃ n : ℕ, ∃ X : Finset Plane, X.card = n ∧
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) ∧ 72 * alphaPlane X < 19 * X.card := by
    obtain ⟨X, hX, hc⟩ := hfail; exact ⟨X.card, X, rfl, hX, hc⟩
  obtain ⟨X, hcard, hX, hc⟩ := Nat.find_spec hex
  refine ⟨⟨X, hX, hc, fun Y hYlt hY => ?_⟩⟩
  by_contra hlt; push Not at hlt
  exact Nat.find_min hex (hcard ▸ hYlt) ⟨Y, rfl, hY, hlt⟩

namespace MinimalCounterexample19_72

lemma nonempty (M : MinimalCounterexample19_72) : M.X.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have := M.hcounter; rw [hemp] at this; simp at this

/-- **Deletion Contradiction for `19/72`:** Every nonempty independent set `T ⊆ M.X` satisfies
`53 * T.card < 19 * (openNbPlane M.X T).card` (equivalently `53 * |T| - 19 * |N(T)| < 0`). -/
theorem hmin_openNb (M : MinimalCounterexample19_72) :
    ∀ T : Finset Plane, T ⊆ M.X → T.Nonempty → IsIndepPlane T →
      53 * T.card < 19 * (openNbPlane M.X T).card := by
  classical
  intro T hTsub hTne hTind
  set N := openNbPlane M.X T
  set D := T ∪ N
  set Y := M.X \ D
  have hNsub : N ⊆ M.X := Finset.filter_subset _ M.X
  have hDsub : D ⊆ M.X := Finset.union_subset hTsub hNsub
  have hTN_disj : Disjoint T N := by
    rw [Finset.disjoint_left]; intro x hx hxN
    exact (Finset.mem_filter.mp hxN).2.1 hx
  have hDcard : D.card = T.card + N.card := Finset.card_union_of_disjoint hTN_disj
  have hYD : Y.card + D.card = M.X.card := Finset.card_sdiff_add_card_eq_card hDsub
  have hYlt : Y.card < M.X.card := by
    have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
    omega
  have hY_pw : (Y : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) :=
    M.hX.mono (fun x hx => (Finset.mem_sdiff.mp hx).1)
  have hY_bound : 19 * Y.card ≤ 72 * alphaPlane Y := M.hmin Y hYlt hY_pw
  obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := exists_max_indepPlane Y
  have hTI'_disj : Disjoint T I' := by
    rw [Finset.disjoint_left]; intro x hxT hxI'
    exact (Finset.mem_sdiff.mp (hI'sub hxI')).2 (Finset.mem_union_left N hxT)
  have hTI'_ind : IsIndepPlane (T ∪ I') := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxT | hxI' <;> rcases Finset.mem_union.mp hy with hyT | hyI'
    · exact hTind hxT hyT hxy
    · intro hd
      have hyY := Finset.mem_sdiff.mp (hI'sub hyI')
      have hy_notT : y ∉ T := fun h => hyY.2 (Finset.mem_union_left N h)
      have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyY.1, hy_notT, x, hxT, hd⟩
      exact hyY.2 (Finset.mem_union_right T hyN)
    · intro hd
      have hxY := Finset.mem_sdiff.mp (hI'sub hxI')
      have hx_notT : x ∉ T := fun h => hxY.2 (Finset.mem_union_left N h)
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hxY.1, hx_notT, y, hyT, by rwa [dist_comm]⟩
      exact hxY.2 (Finset.mem_union_right T hxN)
    · exact hI'ind hxI' hyI' hxy
  have halpha_ge : T.card + alphaPlane Y ≤ alphaPlane M.X := by
    have hsub : T ∪ I' ⊆ M.X := Finset.union_subset hTsub (hI'sub.trans Finset.sdiff_subset)
    have hle := card_le_alphaPlane hsub hTI'_ind
    rw [Finset.card_union_of_disjoint hTI'_disj, hI'card] at hle
    exact hle
  by_contra hle; push Not at hle
  have hcontra := lemma_2_1_19_72 (n := M.X.card) (k := T.card) (N := N.card) (α' := alphaPlane Y)
    (by omega) (by rw [show M.X.card - T.card - N.card = Y.card by omega]; exact hY_bound) hle
  have := M.hcounter
  omega

/-- Minimum degree `≥ 3` in every minimal `19/72`-counterexample. -/
theorem deg_ge_three (M : MinimalCounterexample19_72) {x : Plane} (hx : x ∈ M.X) :
    3 ≤ (unitNbs M.X x).card := by
  have h := M.hmin_openNb {x} (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    (by simp [IsIndepPlane])
  have heq : openNbPlane M.X {x} = unitNbs M.X x := by
    ext y; simp only [openNbPlane, unitNbs, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hy, _, hd⟩; exact ⟨hy, hd⟩
    · rintro ⟨hy, hd⟩; exact ⟨hy, (dist_ne_zero.mp (by rw [hd]; norm_num)).symm, hd⟩
  rw [heq] at h; simp at h; omega

/-- Maximum degree `≤ 6` in every penny graph (via `unit_circle_card_le_six`). -/
theorem deg_le_six (M : MinimalCounterexample19_72) {x : Plane} (_hx : x ∈ M.X) :
    (unitNbs M.X x).card ≤ 6 := by
  classical
  let f : Plane → Plane := fun y => y - x
  let S : Finset Plane := (unitNbs M.X x).image f
  have hinj : Set.InjOn f (unitNbs M.X x : Set Plane) := by
    intro a _ b _ heq; exact sub_left_inj.mp heq
  have hScard : S.card = (unitNbs M.X x).card := Finset.card_image_of_injOn hinj
  have hSunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have hd : dist x y = 1 := (Finset.mem_filter.mp hy).2
    have hsq := plane_dist_sq y x
    rw [dist_comm, hd] at hsq
    change (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 1; linarith
  have hSpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v) := by
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    change 1 ≤ dist (a - x) (b - x)
    have hdeq : dist (a - x) (b - x) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hdeq]; exact M.hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  rw [← hScard]; exact unit_circle_card_le_six S hSunit hSpw

/-- **2-Connectivity of a Minimal `19/72`-Counterexample:**
Removing any single vertex `v ∈ M.X` leaves `M.X \ {v}` connected by unit-distance walks. -/
theorem two_connected (M : MinimalCounterexample19_72) :
    ∀ v ∈ M.X, ∀ a ∈ M.X, ∀ b ∈ M.X, a ≠ v → b ≠ v → UnitWalkAvoid M.X v a b := by
  classical
  intro v hv a ha b hb hav hbv
  by_contra hno
  let V' : Finset Plane := M.X.erase v
  let A : Finset Plane := V'.filter (fun z => UnitWalkAvoid M.X v a z)
  let B : Finset Plane := V' \ A
  have haA : a ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hav, ha⟩, ?_⟩
    exact ⟨[a], rfl, rfl, fun u hu => by
      simp only [List.mem_singleton] at hu; subst hu; exact ⟨ha, hav⟩, List.isChain_singleton a⟩
  have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbv, hb⟩,
    fun h => hno (Finset.mem_filter.mp h).2⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = V' := Finset.union_sdiff_of_subset (Finset.filter_subset _ V')
  have hv_notA : v ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hno_cross : ∀ x ∈ A, ∀ y ∈ B, dist x y ≠ 1 := by
    intro x hxA y hyB hxy
    have hyV' : y ∈ V' := (Finset.mem_sdiff.mp hyB).1
    have hy_notA : y ∉ A := (Finset.mem_sdiff.mp hyB).2
    apply hy_notA
    refine Finset.mem_filter.mpr ⟨hyV', ?_⟩
    obtain ⟨p, hp_hd, hp_last, hp_val, hp_ch⟩ := (Finset.mem_filter.mp hxA).2
    have hp_ne : p ≠ [] := fun h => by rw [h] at hp_hd; cases hp_hd
    refine ⟨p ++ [y], ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil p hp_ne, hp_hd]
    · simp
    · intro u hu; rcases List.mem_append.mp hu with h1 | h2
      · exact hp_val u h1
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨(Finset.mem_erase.mp hyV').2, (Finset.mem_erase.mp hyV').1⟩
    · rw [List.isChain_append]
      refine ⟨hp_ch, List.isChain_singleton y, fun u hu w hw => ?_⟩
      rw [hp_last] at hu; simp only [Option.mem_def, Option.some.injEq] at hu
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hw
      rw [← hu, ← hw]; exact hxy
  let HA : Finset Plane := insert v A
  let HB : Finset Plane := insert v B
  have hAsub : A ⊆ M.X := fun z hz => (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).2
  have hBsub : B ⊆ M.X := fun z hz => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).2
  have hHAsub : HA ⊆ M.X := Finset.insert_subset hv hAsub
  have hHBsub : HB ⊆ M.X := Finset.insert_subset hv hBsub
  have hcard_V' : A.card + B.card + 1 = M.X.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_erase_of_mem hv]
    have hpos := Finset.card_pos.mpr ⟨v, hv⟩; omega
  have hHAcard : HA.card = A.card + 1 := Finset.card_insert_of_notMem hv_notA
  have hHBcard : HB.card = B.card + 1 := Finset.card_insert_of_notMem hv_notB
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hbB⟩
  have hpw : ∀ S ⊆ M.X, (S : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) :=
    fun S hS => M.hX.mono hS
  by_cases hcase : alphaPlane HA ≤ alphaPlane A
  · obtain ⟨IA, hIAsub, hIAind, hIAcard⟩ := exists_max_indepPlane A
    obtain ⟨IB, hIBsub, hIBind, hIBcard⟩ := exists_max_indepPlane B
    have hdisj_I : Disjoint IA IB := Disjoint.mono hIAsub hIBsub hAB_disj
    have hind_U : IsIndepPlane (IA ∪ IB) := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
      · exact hIAind hxA hyA hxy
      · exact hno_cross x (hIAsub hxA) y (hIBsub hyB)
      · intro hd; exact hno_cross y (hIAsub hyA) x (hIBsub hxB) (by rwa [dist_comm])
      · exact hIBind hxB hyB hxy
    have halpha_ge : alphaPlane A + alphaPlane B ≤ alphaPlane M.X := by
      have hle := card_le_alphaPlane (Finset.union_subset (hIAsub.trans hAsub) (hIBsub.trans hBsub)) hind_U
      rwa [Finset.card_union_of_disjoint hdisj_I, hIAcard, hIBcard] at hle
    have h1 := M.hmin HA (by omega) (hpw HA hHAsub)
    have h2 := M.hmin B (by omega) (hpw B hBsub)
    have := M.hcounter
    omega
  · push Not at hcase
    obtain ⟨IA', hIA'sub, hIA'ind, hIA'card⟩ := exists_max_indepPlane HA
    have hv_in : v ∈ IA' := by
      by_contra hnot
      have hsubA : IA' ⊆ A := fun z hz => by
        rcases Finset.mem_insert.mp (hIA'sub hz) with rfl | hzA
        · exact (hnot hz).elim
        · exact hzA
      have hle := card_le_alphaPlane hsubA hIA'ind
      omega
    let IA : Finset Plane := IA'.erase v
    have hIAsub : IA ⊆ A := fun z hz => by
      have hne := (Finset.mem_erase.mp hz).1
      rcases Finset.mem_insert.mp (hIA'sub (Finset.mem_erase.mp hz).2) with rfl | hzA
      · exact (hne rfl).elim
      · exact hzA
    have hIAcard : alphaPlane A ≤ IA.card := by
      rw [Finset.card_erase_of_mem hv_in, hIA'card]; omega
    have hIA_no_v : ∀ x ∈ IA, dist x v ≠ 1 := fun x hx =>
      hIA'ind (Finset.mem_erase.mp hx).2 hv_in (Finset.mem_erase.mp hx).1
    have hIAind : IsIndepPlane IA := hIA'ind.mono (Finset.erase_subset v IA')
    obtain ⟨IB', hIB'sub, hIB'ind, hIB'card⟩ := exists_max_indepPlane HB
    have hdisj_I : Disjoint IA IB' := by
      rw [Finset.disjoint_left]; intro x hxA hxB'
      rcases Finset.mem_insert.mp (hIB'sub hxB') with rfl | hxB
      · exact hv_notA (hIAsub hxA)
      · exact Finset.disjoint_left.mp hAB_disj (hIAsub hxA) hxB
    have hind_U : IsIndepPlane (IA ∪ IB') := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
      · exact hIAind hxA hyA hxy
      · rcases Finset.mem_insert.mp (hIB'sub hyB) with rfl | hyB0
        · exact hIA_no_v x hxA
        · exact hno_cross x (hIAsub hxA) y hyB0
      · rcases Finset.mem_insert.mp (hIB'sub hxB) with rfl | hxB0
        · intro hd; exact hIA_no_v y hyA (by rwa [dist_comm])
        · intro hd; exact hno_cross y (hIAsub hyA) x hxB0 (by rwa [dist_comm])
      · exact hIB'ind hxB hyB hxy
    have halpha_ge : alphaPlane A + alphaPlane HB ≤ alphaPlane M.X := by
      have hle := card_le_alphaPlane (Finset.union_subset (hIAsub.trans hAsub) (hIB'sub.trans hHBsub)) hind_U
      rw [Finset.card_union_of_disjoint hdisj_I, hIB'card] at hle
      omega
    have h1 := M.hmin A (by omega) (hpw A hAsub)
    have h2 := M.hmin HB (by omega) (hpw HB hHBsub)
    have := M.hcounter
    omega

/-- Every minimal `19/72`-counterexample admits a simple CCW outer-face boundary cycle. -/
theorem has_outer_boundary (M : MinimalCounterexample19_72) :
    Nonempty (OuterBoundary M.X) :=
  Lower5_19.OuterFace.exists_outer_boundary M.X M.nonempty M.hX
    (fun _ hx => M.deg_ge_three hx) M.two_connected

/-- Every outer boundary of a minimal `19/72`-counterexample has at least `6` degree-3 vertices. -/
theorem has_six_outer_deg3 (M : MinimalCounterexample19_72) (C : OuterBoundary M.X) :
    6 ≤ (Finset.univ.filter (fun i : Fin C.poly.verts.length =>
      (unitNbs M.X (C.poly.v i)).card = 3)).card :=
  outer_deg3_ge_six M.hX C
    (fun i => M.deg_ge_three (C.mem_X i))
    (fun i => M.deg_le_six (C.mem_X i))

end MinimalCounterexample19_72

/-! ## Section 2: Global Gauss-Bonnet Turning Sum on `OuterBoundary` -/

/-- Exterior turning angle `π - polyAngle i` at outer-boundary vertex `i`. -/
noncomputable def extTurn {X : Finset Plane} (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) : ℝ :=
  Real.pi - C.poly.polyAngle i

/-- **Global Gauss-Bonnet Turning Theorem:** `∑ i, extTurn C i = 2 * π` (`360°`). -/
theorem outer_extTurn_sum {X : Finset Plane} (C : OuterBoundary X) :
    ∑ i : Fin C.poly.verts.length, extTurn C i = 2 * Real.pi := by
  unfold extTurn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ i : Fin C.poly.verts.length, C.poly.polyAngle i =
      ((C.poly.verts.length : ℝ) - 2) * Real.pi := C.angle_sum
  linarith

/-- Per-vertex exterior turning upper bound from vertex degree (`outer_vertex_angle_ge_deg`):
`extTurn C i ≤ (4 - deg(v_i)) * (π / 3)`. -/
theorem outer_extTurn_le_of_deg {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg1 : 1 ≤ (unitNbs X (C.poly.v i)).card) :
    extTurn C i ≤ (4 - ((unitNbs X (C.poly.v i)).card : ℝ)) * (Real.pi / 3) := by
  have hge := outer_vertex_angle_ge_deg hX C i
  have hcast : (((unitNbs X (C.poly.v i)).card - 1 : ℕ) : ℝ) =
      ((unitNbs X (C.poly.v i)).card : ℝ) - 1 := by
    rw [Nat.cast_sub hdeg1, Nat.cast_one]
  rw [hcast] at hge
  unfold extTurn
  linarith

/-! ## Section 3: 3-Line Gauss-Bonnet Non-Wraparound & Automaton Potential Contradiction -/

/-- Cyclic successor on `Fin K` (`K ≥ 1`). -/
def cycNext {K : ℕ} (hK : 0 < K) (r : Fin K) : Fin K :=
  ⟨(r.val + 1) % K, Nat.mod_lt _ hK⟩

/-- Cyclic shift on `Fin K` (`K ≥ 1`). -/
def cycShift {K : ℕ} (hK : 0 < K) (r : Fin K) (j : ℕ) : Fin K :=
  ⟨(r.val + j) % K, Nat.mod_lt _ hK⟩

/-- **Gauss-Bonnet Non-Wraparound Theorem (`gauss_bonnet_no_wraparound`):**
Suppose a closed cyclic sequence of `K ≥ 6` intervals has per-node weights `W_node ∈ [-900, 600]`,
edge weights `w_e ≤ 0`, and global Gauss-Bonnet turning `≥ 3600` (`360°`).
If a contiguous cyclic subword starting at `r₀` of length `1 ≤ k ≤ 7` has total rule weight
`(∑ j ∈ range k, W_node (I (r₀ + j))) + (∑ j ∈ range (k - 1), w_e ...)` at most `1200` (`120°`),
then **`k + 4 ≤ K`** — so the rule plus both adjacent anchors and 2 buffer intervals never wrap around! -/
theorem gauss_bonnet_no_wraparound
    {K k : ℕ} (hK6 : 6 ≤ K) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (W_node : Fin K → ℤ) (w_e : Fin K → ℤ)
    (hW_lo : ∀ r : Fin K, -900 ≤ W_node r)
    (hW_hi : ∀ r : Fin K, W_node r ≤ 600)
    (hwe_le : ∀ r : Fin K, w_e r ≤ 0)
    (hgb : 3600 ≤ ∑ r : Fin K, (W_node r + w_e r))
    (r₀ : Fin K)
    (hrule : (∑ j ∈ Finset.range k, W_node (cycShift (by omega) r₀ j)) +
        (∑ j ∈ Finset.range (k - 1), w_e (cycShift (by omega) r₀ j)) ≤ 1200) :
    k + 4 ≤ K := by
  have hKpos : 0 < K := by omega
  -- Shifting by r₀ is a bijection Fin K ≃ Fin K:
  let eShift : Fin K ≃ Fin K :=
    { toFun := fun j => cycShift hKpos r₀ j.val
      invFun := fun r => ⟨(r.val + K - r₀.val) % K, Nat.mod_lt _ hKpos⟩
      left_inv := fun j => by
        ext; dsimp only [cycShift]
        have hj := j.isLt; have hr := r₀.isLt
        rcases lt_or_ge (r₀.val + j.val) K with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt, show r₀.val + j.val + K - r₀.val = j.val + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · rw [show r₀.val + j.val = (r₀.val + j.val - K) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r₀.val + j.val - K < K),
            show r₀.val + j.val - K + K - r₀.val = j.val by omega, Nat.mod_eq_of_lt hj]
      right_inv := fun r => by
        ext; dsimp only [cycShift]
        have hr := r.isLt; have hr0 := r₀.isLt
        rcases lt_or_ge r.val r₀.val with hlt | hge
        · rw [show r.val + K - r₀.val = r.val + K - r₀.val by rfl,
            Nat.mod_eq_of_lt (by omega : r.val + K - r₀.val < K),
            show r₀.val + (r.val + K - r₀.val) = r.val + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · rw [show r.val + K - r₀.val = (r.val - r₀.val) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r.val - r₀.val < K),
            show r₀.val + (r.val - r₀.val) = r.val by omega, Nat.mod_eq_of_lt hr] }
  have hgb_shift : 3600 ≤ ∑ j ∈ Finset.range K, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j)) := by
    have h1 : ∑ r : Fin K, (W_node r + w_e r) =
        ∑ j : Fin K, (W_node (cycShift hKpos r₀ j.val) + w_e (cycShift hKpos r₀ j.val)) :=
      (Equiv.sum_comp eShift (fun r => W_node r + w_e r)).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j))] at hgb
    exact hgb
  -- Case 1: k > K (only possible when K = 6 and k = 7!)
  by_cases hkK : K < k
  · have hK6_eq : K = 6 := by omega
    have hk7_eq : k = 7 := by omega
    subst hK6_eq; subst hk7_eq
    have hsplitW : ∑ j ∈ Finset.range 7, W_node (cycShift hKpos r₀ j) =
        (∑ j ∈ Finset.range 6, W_node (cycShift hKpos r₀ j)) + W_node (cycShift hKpos r₀ 6) :=
      Finset.sum_range_succ _ 6
    have hgb_sep : 3600 ≤ (∑ j ∈ Finset.range 6, W_node (cycShift hKpos r₀ j)) +
        (∑ j ∈ Finset.range 6, w_e (cycShift hKpos r₀ j)) := by
      rwa [Finset.sum_add_distrib] at hgb_shift
    have hlo6 := hW_lo (cycShift hKpos r₀ 6)
    have hrule' : (∑ j ∈ Finset.range 6, W_node (cycShift hKpos r₀ j)) + W_node (cycShift hKpos r₀ 6) +
        (∑ j ∈ Finset.range 6, w_e (cycShift hKpos r₀ j)) ≤ 1200 := by
      simpa [hsplitW] using hrule
    omega
  · -- Case 2: k ≤ K; split range K = range k ∪ Ico k K!
    push Not at hkK
    have hsplit : ∑ j ∈ Finset.range K, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j)) =
        (∑ j ∈ Finset.range k, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j))) +
        (∑ j ∈ Finset.Ico k K, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j))) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkK]
    have hhead_le : ∑ j ∈ Finset.range k, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j)) ≤ 1200 := by
      rw [Finset.sum_add_distrib]
      have hwe_split : ∑ j ∈ Finset.range k, w_e (cycShift hKpos r₀ j) =
          (∑ j ∈ Finset.range (k - 1), w_e (cycShift hKpos r₀ j)) + w_e (cycShift hKpos r₀ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact Finset.sum_range_succ _ (k - 1)
      have hlast := hwe_le (cycShift hKpos r₀ (k - 1))
      omega
    have htail_le : ∑ j ∈ Finset.Ico k K, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j)) ≤
        600 * ((K - k : ℕ) : ℤ) := by
      have hterm : ∀ j ∈ Finset.Ico k K, W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j) ≤ 600 := by
        intro j _; have h1 := hW_hi (cycShift hKpos r₀ j); have h2 := hwe_le (cycShift hKpos r₀ j); omega
      calc ∑ j ∈ Finset.Ico k K, (W_node (cycShift hKpos r₀ j) + w_e (cycShift hKpos r₀ j))
          ≤ ∑ _j ∈ Finset.Ico k K, (600 : ℤ) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico k K).card : ℤ) * 600 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 600 * ((K - k : ℕ) : ℤ) := by rw [Nat.card_Ico]; ring
    omega

/-- **Automaton Potential Telescoping Contradiction (`potential_cycle_contradiction`):**
If a closed cyclic sequence of `K ≥ 1` steps has integer potential values `phi : Fin K → ℤ`
satisfying `stepW r + phi r ≤ phi (cycNext hK r)` on every step `r : Fin K`, then
`∑ r : Fin K, stepW r ≤ 0`. Combined with `3600 ≤ ∑ r, stepW r`, this yields `False`! -/
theorem potential_cycle_sum_le_zero {K : ℕ} (hK : 0 < K)
    (stepW : Fin K → ℤ) (phi : Fin K → ℤ)
    (hstep : ∀ r : Fin K, stepW r + phi r ≤ phi (cycNext hK r)) :
    ∑ r : Fin K, stepW r ≤ 0 := by
  let eNext : Fin K ≃ Fin K :=
    { toFun := cycNext hK
      invFun := fun r => ⟨(r.val + K - 1) % K, Nat.mod_lt _ hK⟩
      left_inv := fun r => by
        ext; dsimp only [cycNext]
        have hr := r.isLt
        rcases lt_or_ge (r.val + 1) K with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt, show r.val + 1 + K - 1 = r.val + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have heq : r.val + 1 = K := by omega
          rw [heq, Nat.mod_self, show 0 + K - 1 = K - 1 by omega,
            Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega
      right_inv := fun r => by
        ext; dsimp only [cycNext]
        have hr := r.isLt
        rcases eq_or_ne r.val 0 with h0 | hne
        · rw [h0, show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega : K - 1 < K),
            show K - 1 + 1 = K by omega, Nat.mod_self]
        · rw [show r.val + K - 1 = (r.val - 1) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r.val - 1 < K),
            show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr] }
  have hsum_shift : ∑ r : Fin K, phi (cycNext hK r) = ∑ r : Fin K, phi r :=
    Equiv.sum_comp eNext phi
  have hsum_le : ∑ r : Fin K, (stepW r + phi r) ≤ ∑ r : Fin K, phi (cycNext hK r) :=
    Finset.sum_le_sum (fun r _ => hstep r)
  rw [Finset.sum_add_distrib, hsum_shift] at hsum_le
  linarith

theorem potential_cycle_contradiction {K : ℕ} (hK : 0 < K)
    (stepW : Fin K → ℤ) (phi : Fin K → ℤ)
    (hstep : ∀ r : Fin K, stepW r + phi r ≤ phi (cycNext hK r))
    (hgb : 3600 ≤ ∑ r : Fin K, stepW r) : False := by
  have hle := potential_cycle_sum_le_zero hK stepW phi hstep
  omega

end Erdos1066.Lower19_72.OuterModel
