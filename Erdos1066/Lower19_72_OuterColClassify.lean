module

public import Erdos1066.Lower19_72_OuterWindowBridge

@[expose] public section

/-!
# Clean-Strip Column Classification, Unit-Edge Neighbor Push Law, & `te ≤ 2` / `2!!` Bounds (`19 / 72`)

Zero-`sorry`, zero-`native_decide` Euclidean proofs completing the column-level geometry of
clean degree-4 triangular strips (`Lower19_72_DPRun`):

1. **`unit_circle_push_bound` & `unit_circle_push_bound_right`:**
   Elementary 5-line law: whenever `0 ≤ β ≤ 2π/3`, `β / 2 ≤ α ≤ π`, and
   `1 ≤ dist (uVec α) (uVec 0 + uVec β)`, we have **`β ≤ α`** (and symmetric right version).
2. **`shared_t_te3_two_two_ge_sixty` (`2!!` Law):**
   Across a merged rhombus apex `t_k = p_k + uVec (θ + 2π/3) + uVec (θ + π/3 - τ_k)` between
   two `"2"` columns (`r_k`, `s_{k+1}`), if `t_k` packs `3` external unit neighbors `w₁, w₂, w₃`
   in `[0, π - τ_k]` disjoint from `{r_k, s_{k+1}}`, then `2π/3 - τ_k ≤ a_L - a_R` and
   **`π/3 ≤ τ_{k-1} + τ_k + τ_{k+1}` (`≥ 60°`, i.e., `dd = 2`!)**.
3. **`shared_t_deg6_forces_te_le_two` & `shared_t_deg5_adj_forces_te_le_two`:**
   Pure-Hexagon (`1 ≠ √3`) bound on external neighbors of a merged rhombus apex `t_k`:
   - If `deg(t_k) = 6`, then `t_k` is adjacent to both `r_k` and `s_{k+1}`, leaving `te ≤ 2`.
   - If `deg(t_k) ≤ 5` and `t_k` is adjacent to `r_k` or `s_{k+1}`, then `te ≤ 2`.
4. **`deg_ge_three_apex_zero_adj`:**
   In `MinimalCounterexample19_72`, if an interior triangular apex `q_k` has `upper(q_k) = ∅`
   (`st_k = "0"`), then `M.deg_ge_three` forces `dist q_k q_{k-1} = 1 ∨ dist q_k q_{k+1} = 1`.
-/

namespace Erdos1066.Lower19_72.OuterColClassify

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterCornerGeo

/-! ## Section 1: Elementary Unit-Edge Neighbor Push Law -/

/-- Exact distance identity `dist (uVec α) (uVec 0 + uVec β) ^ 2 = 1 + 4 cos²(β/2) - 4 cos(β/2) cos(α - β/2)`. -/
lemma dist_uVec_one_add_uVec_sq (α β : ℝ) :
    dist (uVec α) (uVec 0 + uVec β) ^ 2 =
      1 + 4 * Real.cos (β / 2) ^ 2 - 4 * Real.cos (β / 2) * Real.cos (α - β / 2) := by
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, zero_add]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  have hcos_2 : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at h
  have hsin_2 : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    have h := Real.sin_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at h
  have hca : Real.cos (α - β / 2) = Real.cos α * Real.cos (β / 2) + Real.sin α * Real.sin (β / 2) :=
    Real.cos_sub α (β / 2)
  have h1b := Real.sin_sq_add_cos_sq (β / 2)
  have hcos_b_id : 1 + Real.cos β = 2 * Real.cos (β / 2) ^ 2 := by linarith
  have hlhs : (Real.cos α - (1 + Real.cos β)) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      1 + (1 + Real.cos β) ^ 2 + Real.sin β ^ 2 - 2 * (Real.cos α * (1 + Real.cos β) + Real.sin α * Real.sin β) := by
    linear_combination h1
  rw [hlhs, hcos_b_id, hsin_2, hca]
  linear_combination 4 * Real.cos (β / 2) ^ 2 * h1b

/-- **Unit-Edge Neighbor Push Law (`unit_circle_push_bound`):**
If `0 ≤ β < π`, `β / 2 ≤ α ≤ π + β / 2`, and `1 ≤ dist (uVec α) (uVec 0 + uVec β)`, then
**`β ≤ α`** (exact equality at `α = β`, where `uVec β` lies at distance 1 from `uVec 0 + uVec β`). -/
theorem unit_circle_push_bound {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβpi : β < Real.pi)
    (hα_lo : β / 2 ≤ α) (_hα_hi : α ≤ Real.pi + β / 2)
    (hd : 1 ≤ dist (uVec α) (uVec 0 + uVec β)) :
    β ≤ α := by
  have hsq : 1 ≤ dist (uVec α) (uVec 0 + uVec β) ^ 2 := by nlinarith
  rw [dist_uVec_one_add_uVec_sq] at hsq
  have hcos_pos : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos (α - β / 2) ≤ Real.cos (β / 2) := by nlinarith
  by_contra hlt; push Not at hlt
  have hstrict : Real.cos (β / 2) < Real.cos (α - β / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- Symmetric right-hand unit-edge neighbor push law:
if `0 ≤ γ < π`, `γ / 2 ≤ δ ≤ π + γ / 2`, and `1 ≤ dist (uVec (-δ)) (uVec 0 + uVec (-γ))`, then
**`γ ≤ δ`**. -/
theorem unit_circle_push_bound_right {δ γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγpi : γ < Real.pi)
    (hδ_lo : γ / 2 ≤ δ) (hδ_hi : δ ≤ Real.pi + γ / 2)
    (hd : 1 ≤ dist (uVec (-δ)) (uVec 0 + uVec (-γ))) :
    γ ≤ δ := by
  have heq : dist (uVec (-δ)) (uVec 0 + uVec (-γ)) = dist (uVec δ) (uVec 0 + uVec γ) := by
    have hsq : dist (uVec (-δ)) (uVec 0 + uVec (-γ)) ^ 2 = dist (uVec δ) (uVec 0 + uVec γ) ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero]
      ring
    nlinarith [dist_nonneg (x := uVec (-δ)) (y := uVec 0 + uVec (-γ)),
               dist_nonneg (x := uVec δ) (y := uVec 0 + uVec γ)]
  rw [heq] at hd
  exact unit_circle_push_bound hγ0 hγpi hδ_lo hδ_hi hd

/-! ## Section 2: Exact `te = 3` (`2!!`) `≥ 60°` Law Across a Merged Rhombus Apex `t_k` -/

/-- **Exact `2!!` (`te = 3` between two `"2"` columns) Curvature Law (`shared_t_te3_two_two_ge_sixty`):**
Across a merged rhombus apex `t_k = p_k + uVec (θ + 2π/3) + uVec (θ + π/3 - τ_k)` connecting
`q_k = p_k + uVec (θ + 2π/3)` and `q_{k+1} = p_k + uVec (θ + π/3 - τ_k)`:
if `r_k = q_k + uVec (θ + a_L)` (`a_L ≤ 2π/3 + τ_L`), `s_{k+1} = q_{k+1} + uVec (θ - τ_k + a_R)`
(`π/3 - τ_R ≤ a_R`), and `t_k` has 3 unit neighbors `w₁, w₂, w₃` at angles `θ + φ₁, θ + φ₂, θ + φ₃`
(`φ₁ < φ₂ < φ₃`, `0 ≤ φ₁`, `φ₃ ≤ π - τ_k`) separated from each other and from `r_k, s_{k+1}` by `≥ 1`,
then **`2π/3 - τ_k ≤ a_L - a_R`** AND **`π/3 ≤ τ_L + τ_k + τ_R`** (`≥ 60°`, `dd = 2`!)! -/
theorem shared_t_te3_two_two_ge_sixty {pK : Plane} {θ τ_L τ_k τ_R a_L a_R φ₁ φ₂ φ₃ : ℝ}
    (hτk_lo : 0 ≤ τ_k) (_hτk_hi : τ_k ≤ Real.pi / 3)
    (haL_lo : 2 * Real.pi / 3 - τ_k ≤ a_L) (haL_hi : a_L ≤ 2 * Real.pi / 3 + τ_L)
    (haR_lo : Real.pi / 3 - τ_R ≤ a_R) (haR_hi : a_R ≤ Real.pi / 3 + τ_k)
    (hφ1_lo : 0 ≤ φ₁) (h12 : φ₁ < φ₂) (h23 : φ₂ < φ₃) (hφ3_hi : φ₃ ≤ Real.pi - τ_k)
    (hL_bound : a_L ≤ 4 * Real.pi / 3 - τ_k)
    (hR_bound : -Real.pi / 3 + τ_k ≤ a_R)
    (hd12 : 1 ≤ dist (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₁))
                     (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₂)))
    (hd23 : 1 ≤ dist (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₂))
                     (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₃)))
    (hdL : 1 ≤ dist (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + a_L))
                    (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₃)))
    (hdR : 1 ≤ dist (pK + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ - τ_k + a_R))
                    (pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₁))) :
    2 * Real.pi / 3 - τ_k ≤ a_L - a_R ∧ Real.pi / 3 ≤ τ_L + τ_k + τ_R := by
  have hpi := Real.pi_pos
  -- Step 1: `2π/3 ≤ φ₃ - φ₁` by two applications of `upper_angle_sep_pi_div_three`:
  have hsep12 : Real.pi / 3 ≤ φ₂ - φ₁ := upper_angle_sep_pi_div_three h12 (by linarith) hd12
  have hsep23 : Real.pi / 3 ≤ φ₃ - φ₂ := upper_angle_sep_pi_div_three h23 (by linarith) hd23
  -- Step 2: `φ₃ ≤ a_L` via `unit_circle_push_bound` rotated by `-(θ + π/3 - τ_k)`:
  have hφ3_le_aL : φ₃ ≤ a_L := by
    by_cases hβ : Real.pi / 3 - τ_k ≤ φ₃
    · set ψ := θ + (Real.pi / 3 - τ_k)
      set α := a_L - (Real.pi / 3 - τ_k)
      set β := φ₃ - (Real.pi / 3 - τ_k)
      have hhd : 1 ≤ dist (uVec α) (uVec 0 + uVec β) := by
        have h1 : pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + a_L) =
            (pK + uVec (θ + 2 * Real.pi / 3)) + rotVec ψ (uVec α) := by
          rw [rotVec_uVec]; congr 2; dsimp only [ψ, α]; ring
        have h2 : pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₃) =
            (pK + uVec (θ + 2 * Real.pi / 3)) + rotVec ψ (uVec 0 + uVec β) := by
          rw [rotVec_add, rotVec_uVec, rotVec_uVec, add_zero, add_assoc]
          congr 1; congr 1
          · congr 1; dsimp only [ψ]; ring
          · congr 1; dsimp only [ψ, β]; ring
        rw [h1, h2, dist_translate_rotVec] at hdL
        exact hdL
      have hpush := unit_circle_push_bound (α := α) (β := β)
        (by dsimp only [β]; linarith) (by dsimp only [β]; linarith)
        (by dsimp only [α, β]; linarith) (by dsimp only [α, β]; linarith) hhd
      dsimp only [α, β] at hpush; linarith
    · linarith
  -- Step 3: `a_R - τ_k ≤ φ₁` via `unit_circle_push_bound_right` rotated by `-(θ + 2π/3)`:
  have haR_le_φ1 : a_R - τ_k ≤ φ₁ := by
    by_cases hγ : φ₁ ≤ 2 * Real.pi / 3
    · set ψ := θ + 2 * Real.pi / 3
      set δ := 2 * Real.pi / 3 - (a_R - τ_k)
      set γ := 2 * Real.pi / 3 - φ₁
      have hhd : 1 ≤ dist (uVec (-δ)) (uVec 0 + uVec (-γ)) := by
        have h1 : pK + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ - τ_k + a_R) =
            (pK + uVec (θ + Real.pi / 3 - τ_k)) + rotVec ψ (uVec (-δ)) := by
          rw [rotVec_uVec]; congr 2; dsimp only [ψ, δ]; ring
        have h2 : pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) + uVec (θ + φ₁) =
            (pK + uVec (θ + Real.pi / 3 - τ_k)) + rotVec ψ (uVec 0 + uVec (-γ)) := by
          rw [rotVec_add, rotVec_uVec, rotVec_uVec, add_zero]
          have hrew : pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ_k) =
              pK + uVec (θ + Real.pi / 3 - τ_k) + uVec ψ := by dsimp only [ψ]; abel
          rw [hrew, add_assoc]
          congr 2; congr 1; dsimp only [ψ, γ]; ring
        rw [h1, h2, dist_translate_rotVec] at hdR
        exact hdR
      have hpush := unit_circle_push_bound_right (δ := δ) (γ := γ)
        (by dsimp only [γ]; linarith) (by dsimp only [γ]; linarith)
        (by dsimp only [δ, γ]; linarith) (by dsimp only [δ, γ]; linarith) hhd
      dsimp only [δ, γ] at hpush; linarith
    · linarith
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3: Pure-Hexagon `te ≤ 2` Bounds for Shared Rhombus Vertex `t_k` -/

/-- **Pure-Hexagon `deg(t_k) = 6 ⇒ te ≤ 2` (`shared_t_deg6_forces_te_le_two`):**
If a merged rhombus apex `t` has degree `6` and neighbors `qL, qR ∈ unitNbs X t`, where
`unitNbs X qL ⊆ {t, qR, rL, pPrev, pMid, qLL}` (`t` non-adjacent to `pPrev, pMid, qLL`) and
`unitNbs X qR ⊆ {t, qL, sR, pMid, pNext, qRR}` (`t` non-adjacent to `pMid, pNext, qRR`),
then `t` is adjacent to BOTH `rL` and `sR`, forcing **`(unitNbs X t \ {qL, qR, rL, sR}).card ≤ 2`**! -/
theorem shared_t_deg6_forces_te_le_two {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {t qL qR rL sR pPrev pMid pNext qLL qRR : Plane}
    (hqL : qL ∈ unitNbs X t) (hqR : qR ∈ unitNbs X t)
    (hsubL : unitNbs X qL ⊆ ({t, qR, rL, pPrev, pMid, qLL} : Finset Plane))
    (hsubR : unitNbs X qR ⊆ ({t, qL, sR, pMid, pNext, qRR} : Finset Plane))
    (hnotL : dist t pPrev ≠ 1 ∧ dist t pMid ≠ 1 ∧ dist t qLL ≠ 1)
    (hnotR : dist t pMid ≠ 1 ∧ dist t pNext ≠ 1 ∧ dist t qRR ≠ 1)
    (hne : qL ≠ qR ∧ qL ≠ rL ∧ qL ≠ sR ∧ qR ≠ rL ∧ qR ≠ sR ∧ rL ≠ sR)
    (hdeg6 : (unitNbs X t).card = 6) :
    ((unitNbs X t) \ ({qL, qR, rL, sR} : Finset Plane)).card ≤ 2 := by
  classical
  -- On `qL`: the two common neighbors `x₁ ≠ x₂` of `t` and `qL` MUST be inside `{qR, rL}`, so `rL ∈ unitNbs X t`!
  obtain ⟨x₁, x₂, hx1t, hx2t, hx1L, hx2L, hne12, _⟩ := unit_deg6_hexagon_rigidity hX hqL hdeg6
  have hmemL : ∀ x, x ∈ unitNbs X t → x ∈ unitNbs X qL → x = qR ∨ x = rL := by
    intro x hxt hxL
    have hdt : dist t x = 1 := (Finset.mem_filter.mp hxt).2
    have h6 := hsubL hxL; simp only [Finset.mem_insert, Finset.mem_singleton] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dist_self] at hdt; norm_num at hdt
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hdt hnotL.1
    · exact absurd hdt hnotL.2.1
    · exact absurd hdt hnotL.2.2
  have hrL_nb : rL ∈ unitNbs X t := by
    rcases hmemL x₁ hx1t hx1L with rfl | rfl <;> rcases hmemL x₂ hx2t hx2L with rfl | rfl
    · exact absurd rfl hne12
    · exact hx2t
    · exact hx1t
    · exact hx1t
  -- Symmetrically on `qR`: `sR ∈ unitNbs X t`!
  obtain ⟨y₁, y₂, hy1t, hy2t, hy1R, hy2R, hneY, _⟩ := unit_deg6_hexagon_rigidity hX hqR hdeg6
  have hmemR : ∀ y, y ∈ unitNbs X t → y ∈ unitNbs X qR → y = qL ∨ y = sR := by
    intro y hyt hyR
    have hdt : dist t y = 1 := (Finset.mem_filter.mp hyt).2
    have h6 := hsubR hyR; simp only [Finset.mem_insert, Finset.mem_singleton] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dist_self] at hdt; norm_num at hdt
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hdt hnotR.1
    · exact absurd hdt hnotR.2.1
    · exact absurd hdt hnotR.2.2
  have hsR_nb : sR ∈ unitNbs X t := by
    rcases hmemR y₁ hy1t hy1R with rfl | rfl <;> rcases hmemR y₂ hy2t hy2R with rfl | rfl
    · exact absurd rfl hneY
    · exact hy2t
    · exact hy1t
    · exact hy1t
  -- Therefore `{qL, qR, rL, sR} ⊆ unitNbs X t` of card `4`, leaving `6 - 4 = 2`!
  have h4sub : ({qL, qR, rL, sR} : Finset Plane) ⊆ unitNbs X t ∩ ({qL, qR, rL, sR} : Finset Plane) := by
    intro x hx; refine Finset.mem_inter.mpr ⟨?_, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4c : 4 ≤ (unitNbs X t ∩ ({qL, qR, rL, sR} : Finset Plane)).card := by
    have h := Finset.card_le_card h4sub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] at h
    · exact h
    · simp [hne.2.2.2.2.2]
    · simp [hne.2.2.2.1, hne.2.2.2.2.1]
    · simp [hne.1, hne.2.1, hne.2.2.1]
  have hs := Finset.card_sdiff_add_card_inter (unitNbs X t) ({qL, qR, rL, sR} : Finset Plane)
  omega

/-- If `deg(t) ≤ 5`, `qL, qR ∈ unitNbs X t`, and `u ∈ unitNbs X t ∩ K` is any third distinct
neighbor of `t` inside `K` (e.g., `rL`, `sR`, `tPrev`, or `tNext`), then `((unitNbs X t) \ K).card ≤ 2`. -/
theorem shared_t_deg5_adj_forces_te_le_two {X : Finset Plane}
    {t qL qR u : Plane} {K : Finset Plane}
    (hdeg5 : (unitNbs X t).card ≤ 5)
    (hqL : qL ∈ unitNbs X t) (hqR : qR ∈ unitNbs X t) (hu : u ∈ unitNbs X t)
    (hqLK : qL ∈ K) (hqRK : qR ∈ K) (huK : u ∈ K)
    (hne : qL ≠ qR ∧ qL ≠ u ∧ qR ≠ u) :
    ((unitNbs X t) \ K).card ≤ 2 := by
  classical
  have h3sub : ({qL, qR, u} : Finset Plane) ⊆ unitNbs X t ∩ K := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
  have h3c : 3 ≤ (unitNbs X t ∩ K).card := by
    have h := Finset.card_le_card h3sub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h
    · exact h
    · simp [hne.2.2]
    · simp [hne.1, hne.2.1]
  have hs := Finset.card_sdiff_add_card_inter (unitNbs X t) K
  omega

/-- In `MinimalCounterexample19_72`, every interior equilateral apex `q ∈ M.X` with
`upper = (unitNbs M.X q) \ {pL, pR, qL, qR} = ∅` (`st_k = "0"`) MUST be adjacent to `qL` or `qR`
(because `3 ≤ deg(q)`). -/
theorem deg_ge_three_apex_zero_adj {M : MinimalCounterexample19_72}
    {q pL pR qL qR : Plane} (hqX : q ∈ M.X)
    (hemp : (unitNbs M.X q) \ ({pL, pR, qL, qR} : Finset Plane) = ∅) :
    dist q qL = 1 ∨ dist q qR = 1 := by
  classical
  have hdeg3 : 3 ≤ (unitNbs M.X q).card := M.deg_ge_three hqX
  by_contra hnone; push Not at hnone
  have hsub : unitNbs M.X q ⊆ ({pL, pR} : Finset Plane) := by
    intro x hx
    have hmem : x ∈ ({pL, pR, qL, qR} : Finset Plane) := by
      by_contra hnot
      have : x ∈ (unitNbs M.X q) \ ({pL, pR, qL, qR} : Finset Plane) := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Finset.mem_filter.mp hx).2 hnone.1
    · exact absurd (Finset.mem_filter.mp hx).2 hnone.2
  have hc := Finset.card_le_card hsub
  have hc2 : ({pL, pR} : Finset Plane).card ≤ 2 := Finset.card_le_two
  omega

end Erdos1066.Lower19_72.OuterColClassify
