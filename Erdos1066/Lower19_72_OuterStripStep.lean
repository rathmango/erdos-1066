module

public import Erdos1066.Lower19_72_OuterStripGeo

@[expose] public section

/-!
# Pure-Hexagon External-Degree Bounds for Clean Apices, `mid5`, & `midnt` (`19 / 72`)

Zero-`sorry`, zero-`native_decide` metric consequences of `Lower19_72_GeomPentagon` Section 6
(`1 ≠ √3` Hexagon Rigidity) giving the EXACT external-neighbor cardinality bounds used by
`Lower19_72_DPRun` (`st_k ∈ {2, 1L, 1R, 1X, 0, 3}`) and `Lower19_72_DPCorner` (`bridgeMid5ToRun`,
`bridgeMidNtStepA`, `bridgeMidNtToRun`, `bridgeMidNtToR0`):

1. **`apex_upperNbs_card_le`:**
   For any equilateral triangle apex `q_k` above `(p_k, p_{k+1})` flanked by degree-4 boundary
   vertices `p_k, p_{k+1}` with neighbor apices `qL, qR`:
   - If `dist q_k qL = 1` or `dist q_k qR = 1`, then `(unitNbs X q_k \ {p_k, p_{k+1}, qL, qR}).card ≤ 2`.
   - In all cases (even when `dist q_k qL ≠ 1` and `dist q_k qR ≠ 1`), `(unitNbs X q_k \ {p_k, p_{k+1}, qL, qR}).card ≤ 3`
     (with `= 3` forcing column state `"3"` / `ch2B`!).
2. **`mid5_ext_card_le`:**
   Exact pure-Hexagon bound matching `bridge_mid5_hex`:
   `ext_u5 ≤ (if adj_L && adj_R then 5 else 4) - adj_L - adj_R - s_adj - r_adj`.
3. **`midnt_ext_card_le` & `midnt_only33_or_forbid33`:**
   Exact pure-Hexagon bound matching `bridge_midnt_hex`:
   `out_a.card ≤ 4 - aqL - aw`, `out_b.card ≤ 4 - aqR - aw`, and the exhaustive 2-way partition
   into `only_33` (`3 ≤ out_a.card ∧ 3 ≤ out_b.card`, forcing `aqL + aw ≤ 1 ∧ aqR + aw ≤ 1`) vs
   `forbid_33` (`out_a.card ≤ 2 ∨ out_b.card ≤ 2`).
-/

namespace Erdos1066.Lower19_72.OuterStripStep

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower19_72.GeomPentagon

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card = A.card - (A ∩ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  omega

/-! ## Section 1: Clean-Run Apex Upper-Neighbor Cardinality Bound -/

/-- Pure-Hexagon upper-neighbor bound on an equilateral triangle apex `q` above `(pL, pR)`
flanked by degree-4 boundary vertices `pL` (`unitNbs ⊆ {q, pLL, qL, pR}`) and `pR`
(`unitNbs ⊆ {q, pRR, qR, pL}`):
- Whenever `dist q qL = 1` or `dist q qR = 1`, `((unitNbs X q) \ {pL, pR, qL, qR}).card ≤ 2`.
- Unconditionally, `((unitNbs X q) \ {pL, pR, qL, qR}).card ≤ 3`. -/
theorem apex_upperNbs_card_le {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {q pL pR pLL pRR qL qR : Plane}
    (hpL : pL ∈ unitNbs X q) (hpR : pR ∈ unitNbs X q) (hpLR : pL ≠ pR)
    (hqL_X : qL ∈ X) (hqR_X : qR ∈ X)
    (hqL_ne : qL ≠ pL ∧ qL ≠ pR) (hqR_ne : qR ≠ pL ∧ qR ≠ pR) (hqLR : qL ≠ qR)
    (hsubL : unitNbs X pL ⊆ ({q, pLL, qL, pR} : Finset Plane))
    (hsubR : unitNbs X pR ⊆ ({q, pRR, qR, pL} : Finset Plane))
    (hq_pLL : dist q pLL ≠ 1) (hq_pRR : dist q pRR ≠ 1) :
    let upper := (unitNbs X q) \ ({pL, pR, qL, qR} : Finset Plane)
    upper.card ≤ 3 ∧
    ((dist q qL = 1 ∨ dist q qR = 1) → upper.card ≤ 2) := by
  classical
  set upper := (unitNbs X q) \ ({pL, pR, qL, qR} : Finset Plane)
  have hle6 : (unitNbs X q).card ≤ 6 := unitNbs_card_le_six hX q
  have h12 : ({pL, pR} : Finset Plane) ⊆ unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hpL, by simp⟩
    · exact Finset.mem_inter.mpr ⟨hpR, by simp⟩
  have hc12 : 2 ≤ (unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane)).card := by
    have h := Finset.card_le_card h12
    rw [Finset.card_pair hpLR] at h; exact h
  have hsdiff : upper.card = (unitNbs X q).card - (unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane)).card :=
    card_sdiff_sub (unitNbs X q) ({pL, pR, qL, qR} : Finset Plane)
  by_cases hdeg6 : (unitNbs X q).card = 6
  · have hdL : dist q qL = 1 := apex_deg6_forces_adj_q hX hpL hsubL hq_pLL hdeg6
    have hdR : dist q qR = 1 := apex_deg6_forces_adj_q hX hpR hsubR hq_pRR hdeg6
    have h4 : ({pL, pR, qL, qR} : Finset Plane) ⊆ unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane) := by
      intro x hx; refine Finset.mem_inter.mpr ⟨?_, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hpL
      · exact hpR
      · exact Finset.mem_filter.mpr ⟨hqL_X, hdL⟩
      · exact Finset.mem_filter.mpr ⟨hqR_X, hdR⟩
    have hc4 : 4 ≤ (unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane)).card := by
      have h := Finset.card_le_card h4
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] at h
      · exact h
      · simp [hqLR]
      · simp [hqL_ne.2.symm, hqR_ne.2.symm]
      · simp [hpLR, hqL_ne.1.symm, hqR_ne.1.symm]
    exact ⟨by omega, fun _ => by omega⟩
  · have hle5 : (unitNbs X q).card ≤ 5 := by omega
    refine ⟨by omega, fun hor => ?_⟩
    rcases hor with hdL | hdR
    · have h3 : ({pL, pR, qL} : Finset Plane) ⊆ unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hpL, by simp⟩
        · exact Finset.mem_inter.mpr ⟨hpR, by simp⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hqL_X, hdL⟩, by simp⟩
      have hc3 : 3 ≤ (unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane)).card := by
        have h := Finset.card_le_card h3
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h
        · exact h
        · simp [hqL_ne.2.symm]
        · simp [hpLR, hqL_ne.1.symm]
      omega
    · have h3 : ({pL, pR, qR} : Finset Plane) ⊆ unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hpL, by simp⟩
        · exact Finset.mem_inter.mpr ⟨hpR, by simp⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hqR_X, hdR⟩, by simp⟩
      have hc3 : 3 ≤ (unitNbs X q ∩ ({pL, pR, qL, qR} : Finset Plane)).card := by
        have h := Finset.card_le_card h3
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h
        · exact h
        · simp [hqR_ne.2.symm]
        · simp [hpLR, hqR_ne.1.symm]
      omega

/-! ## Section 2: Pure-Hexagon `mid5` External-Neighbor Bound (`bridge_mid5_hex`) -/

/-- Exact pure-Hexagon bound on external neighbors of `u_5` in a `mid5` corner:
`((unitNbs X u) \ K).card ≤ (if adjL && adjR then 5 else 4) - b(adjL) - b(adjR) - b(sAdj) - b(rAdj)`
where `K` contains `pC` plus any adjacent elements among the pairwise distinct local vertices
`{qL, qR}` and optional `{sM, r1}`! -/
theorem mid5_ext_card_le {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {u pC pL qL qR pR : Plane} {K : Finset Plane}
    (adjL adjR sAdj rAdj : Bool)
    (hpC : pC ∈ unitNbs X u)
    (hsubP : unitNbs X pC ⊆ ({u, pL, qL, qR, pR} : Finset Plane))
    (huL : dist u pL ≠ 1) (huR : dist u pR ≠ 1)
    (hK_pC : pC ∈ K)
    (hK_qL : adjL = true → qL ∈ unitNbs X u ∧ qL ∈ K)
    (hK_qR : adjR = true → qR ∈ unitNbs X u ∧ qR ∈ K)
    (hs : sAdj = true → ∃ s ∈ unitNbs X u ∩ K, s ≠ pC ∧ s ≠ qL ∧ s ≠ qR)
    (hr : rAdj = true → ∃ r ∈ unitNbs X u ∩ K, r ≠ pC ∧ r ≠ qL ∧ r ≠ qR ∧
      (∀ s, sAdj = true → s ∈ unitNbs X u ∩ K → s ≠ pC → s ≠ qL → s ≠ qR → r ≠ s → True))
    (h_sr_disj : sAdj = true → rAdj = true →
      ∃ s r, s ∈ unitNbs X u ∩ K ∧ r ∈ unitNbs X u ∩ K ∧
        s ≠ pC ∧ s ≠ qL ∧ s ≠ qR ∧ r ≠ pC ∧ r ≠ qL ∧ r ≠ qR ∧ s ≠ r)
    (hpqL : pC ≠ qL) (hpqR : pC ≠ qR) (hqLR : qL ≠ qR)
    (hadjL_iff : dist u qL = 1 → adjL = true)
    (hadjR_iff : dist u qR = 1 → adjR = true) :
    ((unitNbs X u) \ K).card ≤
      (if adjL && adjR then 5 else 4) -
        (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0) := by
  classical
  have hle6 : (unitNbs X u).card ≤ 6 := unitNbs_card_le_six hX u
  have hdeg_le : (unitNbs X u).card ≤ if adjL && adjR then 6 else 5 := by
    by_cases h6 : (unitNbs X u).card = 6
    · obtain ⟨hdL, hdR⟩ := mid5_deg6_forces_adjLR hX hpC hsubP huL huR h6
      rw [hadjL_iff hdL, hadjR_iff hdR]; simp [h6]
    · cases adjL <;> cases adjR <;> simp <;> omega
  -- Lower bound `|unitNbs X u ∩ K| ≥ 1 + b(adjL) + b(adjR) + b(sAdj) + b(rAdj)`:
  set I := unitNbs X u ∩ K
  have hpC_I : pC ∈ I := Finset.mem_inter.mpr ⟨hpC, hK_pC⟩
  -- Build an explicit subset `A ⊆ I` of cardinality `1 + b(adjL) + b(adjR)`:
  let A0 : Finset Plane := {pC}
  let A1 : Finset Plane := if adjL then insert qL A0 else A0
  let A2 : Finset Plane := if adjR then insert qR A1 else A1
  have hA2_sub : A2 ⊆ I := by
    intro x hx
    have hA1_sub : A1 ⊆ I := by
      intro y hy; dsimp only [A1] at hy
      split_ifs at hy with hL
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact Finset.mem_inter.mpr (hK_qL hL)
        · exact (Finset.mem_singleton.mp hy0) ▸ hpC_I
      · exact (Finset.mem_singleton.mp hy) ▸ hpC_I
    dsimp only [A2] at hx
    split_ifs at hx with hR
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_inter.mpr (hK_qR hR)
      · exact hA1_sub hx1
    · exact hA1_sub hx
  have hA2_mem : ∀ x ∈ A2, x = pC ∨ x = qL ∨ x = qR := by
    intro x hx; dsimp only [A2] at hx
    have hA1_m : ∀ y ∈ A1, y = pC ∨ y = qL := by
      intro y hy; dsimp only [A1] at hy
      split_ifs at hy with hL
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp hy0)
      · exact Or.inl (Finset.mem_singleton.mp hy)
    split_ifs at hx with hR
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inr rfl)
      · rcases hA1_m x hx1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rcases hA1_m x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hA2_card : A2.card = 1 + (if adjL then 1 else 0) + (if adjR then 1 else 0) := by
    dsimp only [A2, A1, A0]
    cases adjL <;> cases adjR <;> simp [hpqL.symm, hpqR.symm, hqLR.symm]
  have hI_card : 1 + (if adjL then 1 else 0) + (if adjR then 1 else 0) +
      (if sAdj then 1 else 0) + (if rAdj then 1 else 0) ≤ I.card := by
    cases hsB : sAdj <;> cases hrB : rAdj
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← hA2_card]; exact Finset.card_le_card hA2_sub
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      obtain ⟨r, hrI, hr1, hr2, hr3, _⟩ := hr hrB
      have hr_not : r ∉ A2 := fun h => by
        rcases hA2_mem r h with rfl | rfl | rfl <;> contradiction
      have hsub := Finset.insert_subset hrI hA2_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hr_not, hA2_card] at hc
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      obtain ⟨s, hsI, hs1, hs2, hs3⟩ := hs hsB
      have hs_not : s ∉ A2 := fun h => by
        rcases hA2_mem s h with rfl | rfl | rfl <;> contradiction
      have hsub := Finset.insert_subset hsI hA2_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hs_not, hA2_card] at hc
      omega
    · simp only [↓reduceIte]
      obtain ⟨s, r, hsI, hrI, hs1, hs2, hs3, hr1, hr2, hr3, hsr⟩ := h_sr_disj hsB hrB
      have hs_not : s ∉ A2 := fun h => by
        rcases hA2_mem s h with rfl | rfl | rfl <;> contradiction
      have hr_not : r ∉ insert s A2 := by
        rw [Finset.mem_insert]; push Not
        refine ⟨hsr.symm, fun h => ?_⟩
        rcases hA2_mem r h with rfl | rfl | rfl <;> contradiction
      have hsub := Finset.insert_subset hrI (Finset.insert_subset hsI hA2_sub)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hs_not, hA2_card] at hc
      omega
  have hsdiff : ((unitNbs X u) \ K).card = (unitNbs X u).card - I.card := card_sdiff_sub (unitNbs X u) K
  rw [hsdiff]
  cases adjL <;> cases adjR <;> cases sAdj <;> cases rAdj <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bool.and_false, Bool.false_and] at hdeg_le hI_card ⊢ <;>
    omega

/-! ## Section 3: Pure-Hexagon `midnt` External-Neighbor Bound & `only_33` / `forbid_33` Partition -/

/-- Exact pure-Hexagon bound on `out := (unitNbs X w) \ {p, qAdj, wOther}` in a `midnt` corner:
since `deg(w) ≤ 5` unconditionally (`midnt_deg_le_five`),
`out.card ≤ 4 - b(aq) - b(aw)` and removing an optional adjacent `s` vertex leaves
`(out \ S).card ≤ 4 - b(aq) - b(aw) - b(sa)`! -/
theorem midnt_out_card_le {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {w p a b c qAdj wOther : Plane}
    (aq aw : Bool)
    (hp : p ∈ unitNbs X w)
    (hsubP : unitNbs X p ⊆ ({w, a, b, c} : Finset Plane))
    (hab : dist a b = 1) (hwc : dist w c ≠ 1)
    (hqAdj : aq = true → qAdj ∈ unitNbs X w)
    (hwOther : aw = true → wOther ∈ unitNbs X w)
    (hpq : p ≠ qAdj) (hpw : p ≠ wOther) (hqw : qAdj ≠ wOther) :
    ((unitNbs X w) \ ({p, qAdj, wOther} : Finset Plane)).card ≤
      4 - (if aq then 1 else 0) - (if aw then 1 else 0) := by
  classical
  have hle5 : (unitNbs X w).card ≤ 5 := midnt_deg_le_five hX hp hsubP hab hwc
  set K : Finset Plane := {p, qAdj, wOther}
  set I := unitNbs X w ∩ K
  let A0 : Finset Plane := {p}
  let A1 : Finset Plane := if aq then insert qAdj A0 else A0
  let A2 : Finset Plane := if aw then insert wOther A1 else A1
  have hA2_sub : A2 ⊆ I := by
    intro x hx
    have hA1_sub : A1 ⊆ I := by
      intro y hy; dsimp only [A1] at hy
      split_ifs at hy with haq
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact Finset.mem_inter.mpr ⟨hqAdj haq, by simp [K]⟩
        · rw [Finset.mem_singleton.mp hy0]; exact Finset.mem_inter.mpr ⟨hp, by simp [K]⟩
      · rw [Finset.mem_singleton.mp hy]; exact Finset.mem_inter.mpr ⟨hp, by simp [K]⟩
    dsimp only [A2] at hx
    split_ifs at hx with haw
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_inter.mpr ⟨hwOther haw, by simp [K]⟩
      · exact hA1_sub hx1
    · exact hA1_sub hx
  have hA2_card : A2.card = 1 + (if aq then 1 else 0) + (if aw then 1 else 0) := by
    dsimp only [A2, A1, A0]
    cases aq <;> cases aw <;> simp [hpq.symm, hpw.symm, hqw.symm]
  have hI_ge : 1 + (if aq then 1 else 0) + (if aw then 1 else 0) ≤ I.card := by
    rw [← hA2_card]; exact Finset.card_le_card hA2_sub
  have hsdiff : ((unitNbs X w) \ K).card = (unitNbs X w).card - I.card := card_sdiff_sub (unitNbs X w) K
  rw [hsdiff]
  cases aq <;> cases aw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hI_ge ⊢ <;> omega

/-- Exhaustive 2-way partition of any `midnt` corner into `only_33` (`3 ≤ outA.card ∧ 3 ≤ outB.card`,
which forces `aqL + aw ≤ 1` and `aqR + aw ≤ 1`) vs `forbid_33` (`outA.card ≤ 2 ∨ outB.card ≤ 2`). -/
theorem midnt_only33_or_forbid33 {outA_card outB_card : ℕ} {aqL aqR aw : Bool}
    (hA : outA_card ≤ 4 - (if aqL then 1 else 0) - (if aw then 1 else 0))
    (hB : outB_card ≤ 4 - (if aqR then 1 else 0) - (if aw then 1 else 0)) :
    (3 ≤ outA_card ∧ 3 ≤ outB_card ∧
      (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 1 ∧
      (if aqR then 1 else 0) + (if aw then 1 else 0) ≤ 1) ∨
    (outA_card ≤ 2 ∨ outB_card ≤ 2) := by
  by_cases h : 3 ≤ outA_card ∧ 3 ≤ outB_card
  · left; exact ⟨h.1, h.2, by omega, by omega⟩
  · right; omega

end Erdos1066.Lower19_72.OuterStripStep
