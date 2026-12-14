module

public import Erdos1066.Lower19_72_OuterColGeo
public import Erdos1066.Lower19_72_ConeChord

@[expose] public section

/-!
# Outer-Boundary `M1`, `midnt`, & Cone-Projection Coordinate Bridges (`19 / 72`)

Zero-`sorry`, zero-`native_decide` bridge lifting the canonical-frame theorems of
`GeomPentagon` (`m1_w1_angle_ge`, `m1_q_ext2_ba_le_105_ge_420`, `midnt_pentagon_gt_259`,
`midnt_dist_wa_wb_lt_two`, `midnt_tpb_in_wb_disk`, `midnt_equil_in_wb_disk`) and
`ConeChord` (`cos_ge_min_of_mem_Icc`) directly into the arbitrary-orientation outer boundary
frame `p(k+1) - p(k) = uVec (walkAngle C i₀ k)`!
-/

namespace Erdos1066.Lower19_72.OuterCornerGeo

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterM1
open Erdos1066.Lower19_72.OuterColGeo

/-! ## Helper: General Rotation-Invariance of `dist` on `uVec` Linear Combinations -/

/-- Exact rotation invariance for any linear combination of `uVec`s:
`dist (uVec (θ + a)) (uVec (θ + b)) = dist (uVec a) (uVec b)` and more generally rotating
any vector `v` by `θ` preserves Euclidean norm. -/
noncomputable def rotVec (θ : ℝ) (v : Plane) : Plane :=
  !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

lemma rotVec_uVec (θ α : ℝ) : rotVec θ (uVec α) = uVec (θ + α) := by
  ext c; fin_cases c
  · simp [rotVec, uVec, Real.cos_add]
  · simp [rotVec, uVec, Real.sin_add]

lemma rotVec_add (θ : ℝ) (u v : Plane) : rotVec θ (u + v) = rotVec θ u + rotVec θ v := by
  ext c; fin_cases c <;> simp [rotVec] <;> ring

lemma rotVec_sub (θ : ℝ) (u v : Plane) : rotVec θ (u - v) = rotVec θ u - rotVec θ v := by
  ext c; fin_cases c <;> simp [rotVec] <;> ring

lemma rotVec_zero (θ : ℝ) : rotVec θ 0 = 0 := by
  ext c; fin_cases c <;> simp [rotVec]

lemma dist_rotVec (θ : ℝ) (u v : Plane) : dist (rotVec θ u) (rotVec θ v) = dist u v := by
  have hsq : dist (rotVec θ u) (rotVec θ v) ^ 2 = dist u v ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) * hsc
  nlinarith [dist_nonneg (x := rotVec θ u) (y := rotVec θ v), dist_nonneg (x := u) (y := v)]

lemma dist_translate_rotVec (p : Plane) (θ : ℝ) (u v : Plane) :
    dist (p + rotVec θ u) (p + rotVec θ v) = dist u v := by
  rw [dist_add_left, dist_rotVec]

lemma uVec_zero : uVec 0 = !₂[(1 : ℝ), 0] := by
  ext c; fin_cases c <;> simp [uVec]

/-! ## Section 1: Outer-Boundary `M1` Vector Identity & `w₁` Angle Bound -/

/-- Exact `M1` apex-offset vector identity in outer-boundary frame `θ`:
if `pA - pPrev = uVec θ`, `pB - pA = uVec (θ + 2π/3 - ba)`, and
`pNext - pB = uVec (θ + π/3 - dm1)`, then
`qInt pB pNext - qInt pPrev pA = rotVec θ (uVec (2π/3 - ba) + uVec (2π/3 - dm1) - uVec (2π/3))`! -/
theorem outer_m1_qb_sub_qa {pPrev pA pB pNext : Plane} {θ ba dm1 : ℝ}
    (h1 : pA - pPrev = uVec θ)
    (h2 : pB - pA = uVec (θ + 2 * Real.pi / 3 - ba))
    (h3 : pNext - pB = uVec (θ + Real.pi / 3 - dm1)) :
    qInt pB pNext - qInt pPrev pA =
      rotVec θ (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)) := by
  rw [qInt_eq_add_uVec_left h3, qInt_eq_add_uVec_right h1,
    rotVec_sub, rotVec_add, rotVec_uVec, rotVec_uVec, rotVec_uVec]
  have ha1 : θ + (2 * Real.pi / 3 - ba) = θ + 2 * Real.pi / 3 - ba := by ring
  have ha2 : θ + (2 * Real.pi / 3 - dm1) = (θ + Real.pi / 3 - dm1) + Real.pi / 3 := by ring
  rw [ha1, ha2, ← h2]
  abel

/-- **Lifted Outer-Boundary `M1` `w₁` Angle Bound (`outer_m1_w1_angle_ge`):**
For ANY unit neighbor `w₁ = qA + uVec (θ + α)` (`α ≥ 2π/3 - ba`) of `qA = qInt pPrev pA` with
`1 ≤ dist qA qB` and `1 ≤ dist w₁ qB`, proves **`π - ba - dm1 ≤ α`** directly from `m1_w1_angle_ge`! -/
theorem outer_m1_w1_angle_ge {pPrev pA pB pNext : Plane} {θ ba dm1 α : ℝ}
    (h1 : pA - pPrev = uVec θ)
    (h2 : pB - pA = uVec (θ + 2 * Real.pi / 3 - ba))
    (h3 : pNext - pB = uVec (θ + Real.pi / 3 - dm1))
    (hba_lo : Real.pi / 3 ≤ ba) (hba_hi : ba ≤ 2 * Real.pi / 3)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3)
    (hα_lo : 2 * Real.pi / 3 - ba ≤ α)
    (hq_ge : 1 ≤ dist (qInt pPrev pA) (qInt pB pNext))
    (hw_ge : 1 ≤ dist (qInt pPrev pA + uVec (θ + α)) (qInt pB pNext)) :
    Real.pi - ba - dm1 ≤ α := by
  set z := uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)
  have hqb : qInt pB pNext = qInt pPrev pA + rotVec θ z := by
    have hsub := outer_m1_qb_sub_qa h1 h2 h3
    have := congrArg (fun x => x + qInt pPrev pA) hsub
    simpa [sub_add_cancel, add_comm, z] using this
  have hz_ge : 1 ≤ dist (0 : Plane) z := by
    rw [hqb] at hq_ge
    have h0 : dist (qInt pPrev pA) (qInt pPrev pA + rotVec θ z) = dist (0 : Plane) z := by
      simpa [rotVec_zero] using dist_translate_rotVec (qInt pPrev pA) θ 0 z
    rwa [h0] at hq_ge
  have hd_ge : 1 ≤ dist (uVec α) z := by
    rw [hqb, ← rotVec_uVec θ α, dist_translate_rotVec] at hw_ge
    exact hw_ge
  exact m1_w1_angle_ge hba_lo hba_hi hdm_lo hdm_hi hα_lo hz_ge hd_ge

/-- **Lifted Outer-Boundary `M1` `ba ≤ 105°` `q_{a-1}` ext-2 Bound (`outer_m1_q_ext2_ge_420`):**
Directly lifts `GeomPentagon.m1_q_ext2_ba_le_105_ge_420` (`7π/30 = 42.0° ≤ dm1 + tL1 + tL2`) into
arbitrary outer-boundary frame `θ`! -/
theorem outer_m1_q_ext2_ge_420 {pPrev2 pPrev pA : Plane} {θ dm1 tL1 tL2 a b : ℝ}
    (heL : pPrev - pPrev2 = uVec θ) (heR : pA - pPrev = uVec (θ - tL1))
    (hdm : 0 ≤ dm1) (ht1 : 0 ≤ tL1) (ht2 : 0 ≤ tL2)
    (ha_lo : Real.pi / 3 - tL1 ≤ a) (ha_hi : a ≤ Real.pi / 3 + tL2)
    (hb_lo : 3 * Real.pi / 4 - tL1 - dm1 ≤ b) (hb_hi : b ≤ 2 * Real.pi / 3)
    (hd : 1 ≤ dist (qInt pPrev2 pPrev + uVec (θ + a)) (qInt pPrev pA + uVec (θ + b))) :
    7 * Real.pi / 30 ≤ dm1 + tL1 + tL2 := by
  rw [qInt_eq_add_uVec_right heL, qInt_eq_add_uVec_left heR] at hd
  have heq : (θ - tL1) + Real.pi / 3 = θ + (Real.pi / 3 - tL1) := by ring
  rw [heq, dist_rot_inv_two_uVec] at hd
  exact m1_q_ext2_ba_le_105_ge_420 hdm ht1 ht2 ha_lo ha_hi hb_lo hb_hi hd

/-! ## Section 2: Outer-Boundary `midnt` Rotation-Lifted Lemmas & Pentagon `> 25.9°` Law -/

/-- Exact rotated-edge `midnt` upper-intersection bound (`ba + bb < 4π/3 ⇒ dist w_a w_b < 2`). -/
theorem outer_midnt_dist_wa_wb_lt_two {pA pB : Plane} {θ ba bb : ℝ}
    (hedge : pB - pA = uVec θ)
    (hba_lo : Real.pi / 3 ≤ ba) (hbb_lo : Real.pi / 3 ≤ bb)
    (hsum : ba + bb < 4 * Real.pi / 3) :
    dist (pA + uVec (θ + ba)) (pB + uVec (θ + (Real.pi - bb))) < 2 := by
  have hpB : pB = pA + uVec θ := by
    have := congrArg (fun x => x + pA) hedge; simpa [sub_add_cancel, add_comm] using this
  have h1 : pA + uVec (θ + ba) = pA + rotVec θ (uVec ba) := by rw [rotVec_uVec]
  have h2 : pB + uVec (θ + (Real.pi - bb)) = pA + rotVec θ (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) := by
    rw [hpB, rotVec_add, ← uVec_zero, rotVec_uVec, rotVec_uVec, add_zero]; abel
  rw [h1, h2, dist_translate_rotVec]
  exact midnt_dist_wa_wb_lt_two hba_lo hbb_lo hsum

/-- Exact rotated-edge `midnt` disk-overlap lemma (`ba + bb ∈ (2π/3, 4π/3)`). -/
theorem outer_midnt_tpb_in_wb_disk {pA pB : Plane} {θ ba bb : ℝ}
    (hedge : pB - pA = uVec θ)
    (hlo : 2 * Real.pi / 3 < ba + bb) (hhi : ba + bb < 4 * Real.pi / 3) :
    dist (pA + uVec (θ + ba) + uVec θ) (pB + uVec (θ + (Real.pi - bb))) < 1 := by
  have hpB : pB = pA + uVec θ := by
    have := congrArg (fun x => x + pA) hedge; simpa [sub_add_cancel, add_comm] using this
  have h1 : pA + uVec (θ + ba) + uVec θ = pA + rotVec θ (uVec ba + !₂[(1 : ℝ), 0]) := by
    rw [rotVec_add, ← uVec_zero, rotVec_uVec, rotVec_uVec, add_zero]; abel
  have h2 : pB + uVec (θ + (Real.pi - bb)) = pA + rotVec θ (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) := by
    rw [hpB, rotVec_add, ← uVec_zero, rotVec_uVec, rotVec_uVec, add_zero]; abel
  rw [h1, h2, dist_translate_rotVec]
  exact midnt_tpb_in_wb_disk hlo hhi

/-- Exact rotated-edge `midnt` phantom-pentagon `γ_a > π/3` lemma. -/
theorem outer_midnt_equil_in_wb_disk {pA pB : Plane} {θ ba bb : ℝ}
    (hedge : pB - pA = uVec θ)
    (hba_lo : Real.pi / 3 < ba) (hba_hi : ba < Real.pi)
    (hbb_lo : Real.pi / 3 < bb) (hbb_hi : bb < Real.pi)
    (hsum : ba + bb < 4 * Real.pi / 3) :
    dist (pA + uVec (θ + (ba - Real.pi / 3))) (pB + uVec (θ + (Real.pi - bb))) < 1 := by
  have hpB : pB = pA + uVec θ := by
    have := congrArg (fun x => x + pA) hedge; simpa [sub_add_cancel, add_comm] using this
  have h1 : pA + uVec (θ + (ba - Real.pi / 3)) = pA + rotVec θ (uVec (ba - Real.pi / 3)) := by
    rw [rotVec_uVec]
  have h2 : pB + uVec (θ + (Real.pi - bb)) = pA + rotVec θ (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) := by
    rw [hpB, rotVec_add, ← uVec_zero, rotVec_uVec, rotVec_uVec, add_zero]; abel
  rw [h1, h2, dist_translate_rotVec]
  exact midnt_equil_in_wb_disk hba_lo hba_hi hbb_lo hbb_hi hsum

/-- **Isosceles Chord Length Identity:** If `dist p w = 1`, `dist w s = 1`, and
`p - w = uVec φ₁`, `s - w = uVec (φ₁ + γ)` (`γ ∈ [0, π]`), then `dist p s = 2 * sin (γ / 2)`. -/
theorem isosceles_chord_eq_two_sin {p w s : Plane} {φ₁ γ : ℝ}
    (hp : p - w = uVec φ₁) (hs : s - w = uVec (φ₁ + γ))
    (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi) :
    dist p s = 2 * Real.sin (γ / 2) := by
  have hsq : dist p s ^ 2 = (2 * Real.sin (γ / 2)) ^ 2 := by
    have hps : p - s = uVec φ₁ - uVec (φ₁ + γ) := by
      have : (p - w) - (s - w) = p - s := by abel
      rw [← this, hp, hs]
    have hdeq : dist p s = dist (uVec φ₁) (uVec (φ₁ + γ)) := by
      rw [dist_eq_norm, dist_eq_norm, hps]
    rw [hdeq, uVec_dist_sq]
    have hsub : φ₁ - (φ₁ + γ) = -γ := by ring
    rw [hsub, Real.cos_neg]
    have h2 := Real.cos_two_mul' (γ / 2)
    have hg : 2 * (γ / 2) = γ := by ring
    rw [hg] at h2
    have hsc := Real.sin_sq_add_cos_sq (γ / 2)
    linarith
  have hsin_nn : 0 ≤ 2 * Real.sin (γ / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  nlinarith [dist_nonneg (x := p) (y := s)]

/-- **Triangle Law-of-Cosines Identity for `midnt` Pentagon `(pA, pB, s₁)`:**
Given `pA = s₁ + r_a • uVec ψ_a`, `pB = s₁ + r_b • uVec (ψ_a + θ)`, and `dist pA pB = 1`,
proves `r_a ^ 2 + r_b ^ 2 - 2 * r_a * r_b * cos θ = 1`, immediately firing `midnt_pentagon_gt_259`! -/
theorem outer_midnt_pentagon_gt_259 {pA pB s₁ : Plane} {γa γb ψ θ : ℝ}
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ Real.pi)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ Real.pi)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hdAB : dist pA pB = 1)
    (hpA : pA = s₁ + (2 * Real.sin (γa / 2)) • uVec ψ)
    (hpB : pB = s₁ + (2 * Real.sin (γb / 2)) • uVec (ψ + θ)) :
    259 * Real.pi / 1800 <
      Real.pi - (γa + γb) / 2 - θ + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) := by
  apply midnt_pentagon_gt_259 hγa_lo hγa_hi hγb_lo hγb_hi hθ_lo hθ_hi
  have hsq : dist pA pB ^ 2 = 1 := by rw [hdAB]; norm_num
  rw [hpA, hpB, plane_dist_sq] at hsq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uVec,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  set ra := 2 * Real.sin (γa / 2)
  set rb := 2 * Real.sin (γb / 2)
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h2 := Real.sin_sq_add_cos_sq (ψ + θ)
  have hc := Real.cos_sub (ψ + θ) ψ
  rw [show ψ + θ - ψ = θ by ring] at hc
  linear_combination hsq - ra ^ 2 * h1 - rb ^ 2 * h2 - 2 * ra * rb * hc

/-! ## Section 3: Unified Outer-Boundary Cone-Projection Chord Exclusion -/

/-- **Unified Outer-Boundary Cone-Projection Ball-Separation Theorem:**
Directly links `OuterChord.walkAngle` along `m` consecutive outer-boundary edges starting at `i₀`
to `cone_projection_ball_dist_ne_one` and `ConeChord.cos_ge_min_of_mem_Icc`:
if each edge `k < m` has `walkAngle C i₀ k ∈ [lo k, hi k]` with
`lo k - φ ∈ [-π, π]` and `hi k - φ ∈ [-π, π]`, and
`1 + r_x + r_y < ∑ k ∈ range m, min (cos (lo k - φ)) (cos (hi k - φ))`,
then **`dist x y ≠ 1`** for ALL `x` within `r_x` of `shiftVert C i₀ 0` and ALL `y` within `r_y` of
`shiftVert C i₀ m`! -/
theorem outer_walk_cone_ball_dist_ne_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {m : ℕ} (lo hi : ℕ → ℝ) (φ r_x r_y : ℝ)
    {x y : Plane}
    (hlo : ∀ k < m, lo k ≤ walkAngle C i₀ k)
    (hhi : ∀ k < m, walkAngle C i₀ k ≤ hi k)
    (hdom_lo : ∀ k < m, -Real.pi ≤ lo k - φ)
    (hdom_hi : ∀ k < m, hi k - φ ≤ Real.pi)
    (hrx : dist x (C.poly.v (shiftVert C i₀ 0)) ≤ r_x)
    (hry : dist y (C.poly.v (shiftVert C i₀ m)) ≤ r_y)
    (hsum : 1 + r_x + r_y < ∑ k ∈ Finset.range m, min (Real.cos (lo k - φ)) (Real.cos (hi k - φ))) :
    dist x y ≠ 1 ∧ x ≠ y :=
  cone_projection_ball_dist_ne_one (fun k => C.poly.v (shiftVert C i₀ k)) (walkAngle C i₀)
    (fun k => min (Real.cos (lo k - φ)) (Real.cos (hi k - φ))) φ x y r_x r_y
    (fun k _ => walkAngle_edge_eq C i₀ k)
    (fun k hk => cos_ge_min_of_mem_Icc (hdom_lo k hk) (hdom_hi k hk)
      (by linarith [hlo k hk]) (by linarith [hhi k hk]))
    hrx hry hsum

end Erdos1066.Lower19_72.OuterCornerGeo
