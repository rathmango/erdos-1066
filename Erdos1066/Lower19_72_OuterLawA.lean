module

public import Erdos1066.Lower19_72_OuterGeomDischarge

@[expose] public section

/-!
# Law A: the degree-5 `mid5` corner next to a free flank (`19 / 72`)

Fully proved (no placeholders, no compiled-evaluation shortcuts, no new axioms); every headline
theorem is audited at the end of the file. No upstream file is modified.

## Part 1 — exact 3-way concavity split at a `mid5` corner

For a boundary vertex `p_c` of interval `r` with a fifth unit neighbor `u5` in direction
`γ = cornerAngle C (deg3Idx C r) (c - 1) u5`:

* `mid5GapL C r c u5 = (θ_{c-1} + π/3) - γ` — the angular gap between `u5` and the left apex
  `q_{c-1}` minus `π/3`;
* `mid5GapR C r c u5 = γ - (θ_c + 2π/3)` — the angular gap between the right apex `q_c` and `u5`
  minus `π/3`;
* `mid5GapL_nonneg`, `mid5GapR_nonneg`, `intConc_eq_pi_div_three_add_gaps`:
  `intConc C r (c - 1) = π/3 + mid5GapL + mid5GapR` with both gaps `≥ 0`.

## Part 2 — Law A

The apex `q` next to a `mid5` corner cannot have an upper neighbor inside the gap of `u5`:

* `lawAL_sector`, `lawAL_left_extreme`, `mid5LawAL_left_extreme`: the left-leaning upper neighbor
  of `q_1` has local angle `a₁ ≥ 2π/3 - mid5GapL C r 2 u5`;
* `lawAR_sector`, `lawAR_right_extreme`, `mid5LawAR_right_extreme`: the right-leaning upper
  neighbor of `q_{D-2}` has local angle `a₀ ≤ π/3 + mid5GapR C r (D-2) u5`;
* `crossJunc_ext_ge` (abstract flank extremes `RExtAt` / `LExtAt`) and its instances
  `crossJunc_lawAL_ge`, `crossJunc_lawAR_ge`, `crossJunc_lawAR_lawAL_ge`, the `> 335` forms and
  the `1τ` / `12τ` forms `crossJunc_r1tau_lawAL_ge`, `crossJunc_r2tau_lawAL_ge`,
  `crossJunc_lawAR_l1tau_ge`, `crossJunc_lawAR_l2tau_ge`;
* `M1` corners: `m1_left_ext_bounds`, `m1_right_ext_bounds`, `m1_lo_edge_credits_ext`,
  `m1_hi_edge_credits_ext`, `m1_right_lawAL_credits`, `m1_left_lawAR_credits`,
  `m1_lawAR_lawAL_credits`;
* zone certificates `mid5_zoneCert_one_one`, `mid5_zoneCert_one_many`, `mid5_zoneCert_many_one`,
  `mid5_zoneCert_many_many` (`W = 0`);
* `JuncEdgeExt` (all `JuncEdge` certificates plus the Law A edges), `JuncEdgeExt.hedge0`, and the
  assignment bridge `exists_outerAssignment_of_lawA`.

## Part 3 — degree-6 fifth neighbor

`m5i_deg_u5_six_hex_forcing`: if `u5` has degree `6` then it is adjacent to both apexes, both
gaps vanish, and its neighborhood is the regular hexagon `{p_c, q_{c-1}, q_c, wL, wR, wTop}`.
-/

namespace Erdos1066.Lower19_72.OuterLawA

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterGeomDischarge

/-! ## Section 0: Elementary helpers and frame transport -/

private lemma la_uVec_add_of_eq {x y : ℝ} (h : uVec x = uVec y) (d : ℝ) :
    uVec (x + d) = uVec (y + d) := by
  have hc : Real.cos x = Real.cos y := by
    have := congrArg (fun v : Plane => v 0) h
    simpa [uVec] using this
  have hs : Real.sin x = Real.sin y := by
    have := congrArg (fun v : Plane => v 1) h
    simpa [uVec] using this
  ext c; fin_cases c <;> simp [uVec, Real.cos_add, Real.sin_add, hc, hs]

/-- Two points of a unit circle at angles differing by `0 < d < 2π` are distinct. -/
private lemma la_add_uVec_ne (q : Plane) {x y : ℝ} (h0 : 0 < y - x) (h2 : y - x < 2 * Real.pi) :
    q + uVec x ≠ q + uVec y := by
  intro h
  have hsq := dist_add_uVec_sq q x y
  rw [h, dist_self] at hsq
  have hcos : Real.cos (y - x) = 1 := by linarith
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h2).mp hcos
  linarith

section Transport

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Heading differences do not depend on the base point of the walk. -/
private lemma la_walkAngle_shift_sub (C : OuterBoundary M.X) (i₀ : Fin C.poly.verts.length)
    (k j : ℕ) :
    walkAngle C i₀ (k + j) - walkAngle C i₀ k =
      walkAngle C (shiftVert C i₀ k) j - walkAngle C (shiftVert C i₀ k) 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : walkAngle C i₀ (k + (j + 1)) = walkAngle C i₀ (k + j) +
        (Real.pi - C.poly.polyAngle (shiftVert C i₀ (k + j + 1))) := walkAngle_succ C i₀ (k + j)
    have h2 := walkAngle_succ C (shiftVert C i₀ k) j
    have hv : shiftVert C (shiftVert C i₀ k) (j + 1) = shiftVert C i₀ (k + j + 1) :=
      shiftVert_add C i₀ k (j + 1)
    rw [hv] at h2
    linarith

/-- **Frame transport of directions.** The walk frame of `i₀` continued past `k` steps and the
walk frame of `shiftVert i₀ k` give the same directions. -/
lemma uVec_walkAngle_shift (C : OuterBoundary M.X) (i₀ : Fin C.poly.verts.length) (k j : ℕ)
    (a : ℝ) :
    uVec (walkAngle C i₀ (k + j) + a) = uVec (walkAngle C (shiftVert C i₀ k) j + a) := by
  have h0 : uVec (walkAngle C i₀ k) = uVec (walkAngle C (shiftVert C i₀ k) 0) := by
    have e1 := edge_uVec_eq C i₀ k
    have e2 := edge_uVec_eq C (shiftVert C i₀ k) 0
    have s1 : shiftVert C (shiftVert C i₀ k) (0 + 1) = shiftVert C i₀ (k + 1) :=
      shiftVert_add C i₀ k 1
    have s0 : shiftVert C (shiftVert C i₀ k) 0 = shiftVert C i₀ k := shiftVert_zero C _
    rw [s1, s0] at e2
    rw [← e1, ← e2]
  have hd := la_walkAngle_shift_sub C i₀ k j
  have hx : walkAngle C i₀ (k + j) + a = walkAngle C i₀ k +
      (walkAngle C (shiftVert C i₀ k) j - walkAngle C (shiftVert C i₀ k) 0 + a) := by linarith
  have hy : walkAngle C (shiftVert C i₀ k) j + a = walkAngle C (shiftVert C i₀ k) 0 +
      (walkAngle C (shiftVert C i₀ k) j - walkAngle C (shiftVert C i₀ k) 0 + a) := by ring
  rw [hx, hy]
  exact la_uVec_add_of_eq h0 _

/-- Directions in the frame of `r` continued past its last vertex are the directions of the frame
of the next interval. -/
lemma uVec_walkAngle_add_intLen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ)
    (a : ℝ) :
    uVec (walkAngle C (deg3Idx C r) (intLen C r + j) + a) =
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) j + a) := by
  rw [uVec_walkAngle_shift, shiftVert_intLen]

end Transport

/-! ## Section 1: The exact 3-way concavity split at a `mid5` corner (Part 1) -/

section Gaps

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Left gap of the fifth neighbor `u5` of `p_c`: `(θ_{c-1} + π/3) - γ`. -/
noncomputable def mid5GapL (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (c : ℕ)
    (u5 : Plane) : ℝ :=
  (walkAngle C (deg3Idx C r) (c - 1) + Real.pi / 3) - cornerAngle C (deg3Idx C r) (c - 1) u5

/-- Right gap of the fifth neighbor `u5` of `p_c`: `γ - (θ_c + 2π/3)`. -/
noncomputable def mid5GapR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (c : ℕ)
    (u5 : Plane) : ℝ :=
  cornerAngle C (deg3Idx C r) (c - 1) u5 - (walkAngle C (deg3Idx C r) c + 2 * Real.pi / 3)

lemma mid5GapL_succ (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) (u5 : Plane) :
    mid5GapL C r (m + 1) u5 =
      walkAngle C (deg3Idx C r) m + Real.pi / 3 - cornerAngle C (deg3Idx C r) m u5 := by
  simp only [mid5GapL, Nat.add_sub_cancel]

lemma mid5GapR_succ (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) (u5 : Plane) :
    mid5GapR C r (m + 1) u5 =
      cornerAngle C (deg3Idx C r) m u5 -
        (walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3) := by
  simp only [mid5GapR, Nat.add_sub_cancel]

/-- The 3-way split in successor form (pure algebra of the headings). -/
lemma intConc_eq_gaps_succ (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ)
    (u5 : Plane) :
    intConc C r m = Real.pi / 3 + mid5GapL C r (m + 1) u5 + mid5GapR C r (m + 1) u5 := by
  rw [mid5GapL_succ, mid5GapR_succ, intConc_eq_walkAngle_sub]; ring

/-- Sector of a corner neighbor in successor form: representation and non-negativity of both
gaps. -/
theorem mid5_corner_sector_succ {m : ℕ} {u5 : Plane}
    (hu5 : u5 ∈ unitNbs M.X (ivP C r (m + 1)))
    (hneL : u5 ≠ ivP C r m) (hneR : u5 ≠ ivP C r (m + 2)) :
    u5 = ivP C r (m + 1) + uVec (cornerAngle C (deg3Idx C r) m u5) ∧
    (isTriEdge M.X C (intVert C r m) → u5 ≠ ivQ C r m → 0 ≤ mid5GapL C r (m + 1) u5) ∧
    (isTriEdge M.X C (intVert C r (m + 1)) → u5 ≠ ivQ C r (m + 1) →
      0 ≤ mid5GapR C r (m + 1) u5) := by
  have h := corner_nb_sector C (deg3Idx C r) m hu5 hneL hneR
  refine ⟨h.1, fun ht hq => ?_, fun ht hq => ?_⟩
  · have := h.2.2.2.2 ht hq
    rw [mid5GapL_succ]; linarith
  · have := h.2.2.2.1 ht hq
    rw [mid5GapR_succ]; linarith

/-- **Left gap is non-negative** (triangular left edge, `u5` is not the left apex). -/
theorem mid5GapL_nonneg {c : ℕ} {u5 : Plane} (hc : 1 ≤ c)
    (htriL : isTriEdge M.X C (intVert C r (c - 1)))
    (hu5 : u5 ∈ unitNbs M.X (ivP C r c))
    (hneL : u5 ≠ ivP C r (c - 1)) (hneR : u5 ≠ ivP C r (c + 1))
    (hneqL : u5 ≠ ivQ C r (c - 1)) : 0 ≤ mid5GapL C r c u5 := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htriL hneL hneqL
  exact (mid5_corner_sector_succ hu5 hneL hneR).2.1 htriL hneqL

/-- **Right gap is non-negative** (triangular right edge, `u5` is not the right apex). -/
theorem mid5GapR_nonneg {c : ℕ} {u5 : Plane} (hc : 1 ≤ c)
    (htriR : isTriEdge M.X C (intVert C r c))
    (hu5 : u5 ∈ unitNbs M.X (ivP C r c))
    (hneL : u5 ≠ ivP C r (c - 1)) (hneR : u5 ≠ ivP C r (c + 1))
    (hneqR : u5 ≠ ivQ C r c) : 0 ≤ mid5GapR C r c u5 := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hneL
  exact (mid5_corner_sector_succ hu5 hneL hneR).2.2 htriR hneqR

/-- **Exact 3-way concavity split:** `intConc C r (c - 1) = π/3 + mid5GapL + mid5GapR`. -/
theorem intConc_eq_pi_div_three_add_gaps {c : ℕ} (hc : 1 ≤ c) (u5 : Plane) :
    intConc C r (c - 1) = Real.pi / 3 + mid5GapL C r c u5 + mid5GapR C r c u5 := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact intConc_eq_gaps_succ C r m u5

/-- **Local shape of a `mid5` corner** at `p_c` of interval `r`: both incident edges are
triangular and `u5` is a unit neighbor of `p_c` other than its two boundary neighbors and its two
apexes. -/
structure Mid5Corner (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (c : ℕ) (u5 : Plane) :
    Prop where
  hc1 : 1 ≤ c
  htriL : isTriEdge M.X C (intVert C r (c - 1))
  htriR : isTriEdge M.X C (intVert C r c)
  hu5 : u5 ∈ unitNbs M.X (ivP C r c)
  hneL : u5 ≠ ivP C r (c - 1)
  hneR : u5 ≠ ivP C r (c + 1)
  hneqL : u5 ≠ ivQ C r (c - 1)
  hneqR : u5 ≠ ivQ C r c

theorem Mid5Corner.gapL_nonneg {c : ℕ} {u5 : Plane} (h : Mid5Corner C r c u5) :
    0 ≤ mid5GapL C r c u5 :=
  mid5GapL_nonneg h.hc1 h.htriL h.hu5 h.hneL h.hneR h.hneqL

theorem Mid5Corner.gapR_nonneg {c : ℕ} {u5 : Plane} (h : Mid5Corner C r c u5) :
    0 ≤ mid5GapR C r c u5 :=
  mid5GapR_nonneg h.hc1 h.htriR h.hu5 h.hneL h.hneR h.hneqR

theorem Mid5Corner.conc_eq {c : ℕ} {u5 : Plane} (h : Mid5Corner C r c u5) :
    intConc C r (c - 1) = Real.pi / 3 + mid5GapL C r c u5 + mid5GapR C r c u5 :=
  intConc_eq_pi_div_three_add_gaps h.hc1 u5

end Gaps

/-! ## Section 2: Law A — the apex next to a `mid5` corner (Part 2) -/

section LawA

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- **Law A sector, left form.** The apex `q_{m+1}` over the edge `p_{m+1} p_{m+2}` whose left
base `p_{m+1}` is clean and whose right base `p_{m+2}` has a further unit neighbor `u5` (not a
boundary neighbor, not `q_{m+1}`): EVERY upper unit neighbor `w ≠ u5` of `q_{m+1}` is
`q_{m+1} + uVec (θ_{m+1} + α)` with `0 ≤ α ≤ π` and
**`π/3 - mid5GapL C r (m + 2) u5 ≤ α ≤ 2π/3 + intConc C r m`**. -/
theorem lawAL_sector {m : ℕ} {u5 : Plane} (hA : CleanAt C r m)
    (hu5 : u5 ∈ unitNbs M.X (ivP C r (m + 2)))
    (hneL : u5 ≠ ivP C r (m + 1)) (hneR : u5 ≠ ivP C r (m + 3))
    (hneq : u5 ≠ ivQ C r (m + 1)) :
    ∀ w ∈ (apexUpper C r m).erase u5, ∃ α : ℝ,
      w = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + α) ∧
      0 ≤ α ∧ α ≤ Real.pi ∧
      Real.pi / 3 - mid5GapL C r (m + 2) u5 ≤ α ∧ α ≤ 2 * Real.pi / 3 + intConc C r m := by
  intro w hw
  have hpi := Real.pi_pos
  obtain ⟨hw_ne, hw_up⟩ := Finset.mem_erase.mp hw
  obtain ⟨hwnb, hwnot⟩ := Finset.mem_sdiff.mp hw_up
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
  obtain ⟨hw_pL, hw_pR, hw_qL, -⟩ := hwnot
  obtain ⟨hwX, hdw⟩ := Finset.mem_filter.mp hwnb
  have hu5X : u5 ∈ M.X := (Finset.mem_filter.mp hu5).1
  -- the corner neighbor
  have hsec := corner_nb_sector C (deg3Idx C r) (m + 1) hu5 hneL hneR
  have hu5rep : u5 = C.poly.v (intVert C r (m + 2)) +
      uVec (cornerAngle C (deg3Idx C r) (m + 1) u5) := hsec.1
  have hγlo : walkAngle C (deg3Idx C r) (m + 2) + Real.pi / 3 ≤
      cornerAngle C (deg3Idx C r) (m + 1) u5 := hsec.2.1
  have hγhi : cornerAngle C (deg3Idx C r) (m + 1) u5 ≤
      walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3 := hsec.2.2.2.2 hA.2.1 hneq
  have hG : mid5GapL C r (m + 2) u5 = walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3 -
      cornerAngle C (deg3Idx C r) (m + 1) u5 := mid5GapL_succ C r (m + 1) u5
  rw [hG]
  -- headings
  have hτL := cleanAt_conc_nonneg hA
  have hτL' := intConc_le_two_pi_div_three C r m
  have hτR' := intConc_le_two_pi_div_three C r (m + 1)
  have hcL := intConc_eq_walkAngle_sub C r m
  have hcR : intConc C r (m + 1) =
      walkAngle C (deg3Idx C r) (m + 1) - walkAngle C (deg3Idx C r) (m + 2) :=
    intConc_eq_walkAngle_sub C r (m + 1)
  have he : C.poly.v (intVert C r (m + 2)) - C.poly.v (intVert C r (m + 1)) =
      uVec (walkAngle C (deg3Idx C r) (m + 1)) := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have heL : C.poly.v (intVert C r (m + 1)) - C.poly.v (intVert C r m) =
      uVec (walkAngle C (deg3Idx C r) m) := edge_uVec_eq C (deg3Idx C r) m
  have hq_R : intApex C r (m + 1) = C.poly.v (intVert C r (m + 2)) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3) := qInt_eq_add_uVec_right he
  have hq_L : intApex C r (m + 1) = C.poly.v (intVert C r (m + 1)) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) := qInt_eq_add_uVec_left he
  have hqLL : intApex C r m = C.poly.v (intVert C r (m + 1)) +
      uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) := qInt_eq_add_uVec_right heL
  obtain ⟨hpLrep0, hpRrep0⟩ := base_eq_apex_add_uVec he
  have hpLrep : C.poly.v (intVert C r (m + 1)) = intApex C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + 4 * Real.pi / 3) := hpLrep0
  have hpRrep : C.poly.v (intVert C r (m + 2)) = intApex C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + -(Real.pi / 3)) := by
    rw [← sub_eq_add_neg]; exact hpRrep0
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ :=
    exists_local_uVec_angle (walkAngle C (deg3Idx C r) (m + 1)) hdw
  have hsepR : 1 ≤ dist (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a))
      (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + -(Real.pi / 3))) := by
    rw [← hrep, ← hpRrep]; exact M.hX hwX (C.mem_X _) hw_pR
  have hsepL : 1 ≤ dist (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a))
      (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpLrep]; exact M.hX hwX (C.mem_X _) hw_pL
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hlt (by linarith) hsepR
      linarith
    · exact absurd (by rw [hrep, hpRrep, heq]) hw_pR
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hgt (by linarith)
        (by rw [dist_comm]; exact hsepR)
      linarith
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hlt (by linarith) hsepL
      linarith
    · exact absurd (by rw [hrep, hpLrep, heq]) hw_pL
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hgt (by linarith)
        (by rw [dist_comm]; exact hsepL)
      linarith
  refine ⟨a, hrep, ha0, hapi, ?_, ?_⟩
  · -- Law A: separation from the corner neighbor `u5`
    have hsepU : 1 ≤ dist w (C.poly.v (intVert C r (m + 2)) +
        uVec (cornerAngle C (deg3Idx C r) (m + 1) u5)) := by
      rw [← hu5rep]; exact M.hX hwX hu5X hw_ne
    rw [hrep, hq_R] at hsepU
    have h := apex_neighbor_ge_alphaR (p := C.poly.v (intVert C r (m + 2)))
      (α_L := walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3)
      (α_R := cornerAngle C (deg3Idx C r) (m + 1) u5)
      (a := walkAngle C (deg3Idx C r) (m + 1) + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepU
    linarith
  · have hsepQ : 1 ≤ dist w (intApex C r m) := M.hX hwX (intApex_mem hA.2.2) hw_qL
    rw [hrep, hq_L, hqLL] at hsepQ
    have h := apex_neighbor_le_alphaL (p := C.poly.v (intVert C r (m + 1)))
      (α_L := walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3)
      (α_R := walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3)
      (b := walkAngle C (deg3Idx C r) (m + 1) + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepQ
    linarith

/-- **Law A sector, right form (mirror).** The apex `q_{m+1}` whose right base `p_{m+2}` is clean
and whose left base `p_{m+1}` has a further unit neighbor `u5`: EVERY upper unit neighbor
`w ≠ u5` of `q_{m+1}` has local angle
**`π/3 - intConc C r (m + 1) ≤ α ≤ 2π/3 + mid5GapR C r (m + 1) u5`**. -/
theorem lawAR_sector {m : ℕ} {u5 : Plane} (hB : CleanAt C r (m + 1))
    (hu5 : u5 ∈ unitNbs M.X (ivP C r (m + 1)))
    (hneL : u5 ≠ ivP C r m) (hneR : u5 ≠ ivP C r (m + 2))
    (hneq : u5 ≠ ivQ C r (m + 1)) :
    ∀ w ∈ (apexUpper C r m).erase u5, ∃ α : ℝ,
      w = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + α) ∧
      0 ≤ α ∧ α ≤ Real.pi ∧
      Real.pi / 3 - intConc C r (m + 1) ≤ α ∧
      α ≤ 2 * Real.pi / 3 + mid5GapR C r (m + 1) u5 := by
  intro w hw
  have hpi := Real.pi_pos
  obtain ⟨hw_ne, hw_up⟩ := Finset.mem_erase.mp hw
  obtain ⟨hwnb, hwnot⟩ := Finset.mem_sdiff.mp hw_up
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
  obtain ⟨hw_pL, hw_pR, -, hw_qR⟩ := hwnot
  obtain ⟨hwX, hdw⟩ := Finset.mem_filter.mp hwnb
  have hu5X : u5 ∈ M.X := (Finset.mem_filter.mp hu5).1
  -- the corner neighbor
  have hsec := corner_nb_sector C (deg3Idx C r) m hu5 hneL hneR
  have hu5rep : u5 = C.poly.v (intVert C r (m + 1)) +
      uVec (cornerAngle C (deg3Idx C r) m u5) := hsec.1
  have hγhi : cornerAngle C (deg3Idx C r) m u5 ≤
      walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 := hsec.2.2.1
  have hγlo : walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 ≤
      cornerAngle C (deg3Idx C r) m u5 := hsec.2.2.2.1 hB.2.2 hneq
  rw [mid5GapR_succ]
  -- headings
  have hτR := cleanAt_conc_nonneg hB
  have hτL' := intConc_le_two_pi_div_three C r m
  have hτR' := intConc_le_two_pi_div_three C r (m + 1)
  have hcL := intConc_eq_walkAngle_sub C r m
  have hcR : intConc C r (m + 1) =
      walkAngle C (deg3Idx C r) (m + 1) - walkAngle C (deg3Idx C r) (m + 2) :=
    intConc_eq_walkAngle_sub C r (m + 1)
  have he : C.poly.v (intVert C r (m + 2)) - C.poly.v (intVert C r (m + 1)) =
      uVec (walkAngle C (deg3Idx C r) (m + 1)) := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have heR : C.poly.v (intVert C r (m + 3)) - C.poly.v (intVert C r (m + 2)) =
      uVec (walkAngle C (deg3Idx C r) (m + 2)) := edge_uVec_eq C (deg3Idx C r) (m + 2)
  have hq_R : intApex C r (m + 1) = C.poly.v (intVert C r (m + 2)) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3) := qInt_eq_add_uVec_right he
  have hq_L : intApex C r (m + 1) = C.poly.v (intVert C r (m + 1)) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) := qInt_eq_add_uVec_left he
  have hqRR : intApex C r (m + 2) = C.poly.v (intVert C r (m + 2)) +
      uVec (walkAngle C (deg3Idx C r) (m + 2) + Real.pi / 3) := qInt_eq_add_uVec_left heR
  obtain ⟨hpLrep0, hpRrep0⟩ := base_eq_apex_add_uVec he
  have hpLrep : C.poly.v (intVert C r (m + 1)) = intApex C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + 4 * Real.pi / 3) := hpLrep0
  have hpRrep : C.poly.v (intVert C r (m + 2)) = intApex C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + -(Real.pi / 3)) := by
    rw [← sub_eq_add_neg]; exact hpRrep0
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ :=
    exists_local_uVec_angle (walkAngle C (deg3Idx C r) (m + 1)) hdw
  have hsepR : 1 ≤ dist (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a))
      (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + -(Real.pi / 3))) := by
    rw [← hrep, ← hpRrep]; exact M.hX hwX (C.mem_X _) hw_pR
  have hsepL : 1 ≤ dist (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a))
      (intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpLrep]; exact M.hX hwX (C.mem_X _) hw_pL
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hlt (by linarith) hsepR
      linarith
    · exact absurd (by rw [hrep, hpRrep, heq]) hw_pR
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hgt (by linarith)
        (by rw [dist_comm]; exact hsepR)
      linarith
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hlt (by linarith) hsepL
      linarith
    · exact absurd (by rw [hrep, hpLrep, heq]) hw_pL
    · have hsep := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
        (θ := walkAngle C (deg3Idx C r) (m + 1)) hgt (by linarith)
        (by rw [dist_comm]; exact hsepL)
      linarith
  refine ⟨a, hrep, ha0, hapi, ?_, ?_⟩
  · have hsepQ : 1 ≤ dist w (intApex C r (m + 2)) := M.hX hwX (intApex_mem hB.2.1) hw_qR
    rw [hrep, hq_R, hqRR] at hsepQ
    have h := apex_neighbor_ge_alphaR (p := C.poly.v (intVert C r (m + 2)))
      (α_L := walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3)
      (α_R := walkAngle C (deg3Idx C r) (m + 2) + Real.pi / 3)
      (a := walkAngle C (deg3Idx C r) (m + 1) + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepQ
    linarith
  · -- Law A: separation from the corner neighbor `u5`
    have hsepU : 1 ≤ dist w (C.poly.v (intVert C r (m + 1)) +
        uVec (cornerAngle C (deg3Idx C r) m u5)) := by
      rw [← hu5rep]; exact M.hX hwX hu5X hw_ne
    rw [hrep, hq_L] at hsepU
    have h := apex_neighbor_le_alphaL (p := C.poly.v (intVert C r (m + 1)))
      (α_L := cornerAngle C (deg3Idx C r) m u5)
      (α_R := walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3)
      (b := walkAngle C (deg3Idx C r) (m + 1) + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepU
    linarith

/-- **Law A left extreme (generic offset).** With two upper neighbors other than `u5`, the apex
`q_{m+1}` has a left-leaning upper neighbor `t ≠ u5` of local angle
`2π/3 - mid5GapL C r (m + 2) u5 ≤ a₁ ≤ 2π/3 + intConc C r m`. -/
theorem lawAL_left_extreme {m : ℕ} {u5 : Plane} (hA : CleanAt C r m)
    (hu5 : u5 ∈ unitNbs M.X (ivP C r (m + 2)))
    (hneL : u5 ≠ ivP C r (m + 1)) (hneR : u5 ≠ ivP C r (m + 3))
    (hneq : u5 ≠ ivQ C r (m + 1))
    (h2 : 2 ≤ ((apexUpper C r m).erase u5).card) :
    ∃ t ∈ (apexUpper C r m).erase u5, ∃ a₁ : ℝ,
      t = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a₁) ∧
      2 * Real.pi / 3 - mid5GapL C r (m + 2) u5 ≤ a₁ ∧
      a₁ ≤ 2 * Real.pi / 3 + intConc C r m := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi⟩ := lawAL_sector hA hu5 hneL hneR hneq x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi⟩ := lawAL_sector hA hu5 hneL hneR hneq y hy
  have hd : 1 ≤ dist x y :=
    M.hX (apexUpper_mem_X (Finset.mem_erase.mp hx).2) (apexUpper_mem_X (Finset.mem_erase.mp hy).2)
      hxy
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
      (θ := walkAngle C (deg3Idx C r) (m + 1)) hlt (by linarith)
      (by rw [← hxr, ← hyr]; exact hd)
    exact ⟨y, hy, b, hyr, by linarith, hb_hi⟩
  · exact absurd (by rw [hxr, hyr, heq]) hxy
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
      (θ := walkAngle C (deg3Idx C r) (m + 1)) hgt (by linarith)
      (by rw [← hxr, ← hyr, dist_comm]; exact hd)
    exact ⟨x, hx, a, hxr, by linarith, ha_hi⟩

/-- **Law A right extreme (generic offset, mirror).** With two upper neighbors other than `u5`,
the apex `q_{m+1}` has a right-leaning upper neighbor `s ≠ u5` of local angle
`π/3 - intConc C r (m + 1) ≤ a₀ ≤ π/3 + mid5GapR C r (m + 1) u5`. -/
theorem lawAR_right_extreme {m : ℕ} {u5 : Plane} (hB : CleanAt C r (m + 1))
    (hu5 : u5 ∈ unitNbs M.X (ivP C r (m + 1)))
    (hneL : u5 ≠ ivP C r m) (hneR : u5 ≠ ivP C r (m + 2))
    (hneq : u5 ≠ ivQ C r (m + 1))
    (h2 : 2 ≤ ((apexUpper C r m).erase u5).card) :
    ∃ s ∈ (apexUpper C r m).erase u5, ∃ a₀ : ℝ,
      s = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a₀) ∧
      Real.pi / 3 - intConc C r (m + 1) ≤ a₀ ∧
      a₀ ≤ Real.pi / 3 + mid5GapR C r (m + 1) u5 := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi⟩ := lawAR_sector hB hu5 hneL hneR hneq x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi⟩ := lawAR_sector hB hu5 hneL hneR hneq y hy
  have hd : 1 ≤ dist x y :=
    M.hX (apexUpper_mem_X (Finset.mem_erase.mp hx).2) (apexUpper_mem_X (Finset.mem_erase.mp hy).2)
      hxy
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
      (θ := walkAngle C (deg3Idx C r) (m + 1)) hlt (by linarith)
      (by rw [← hxr, ← hyr]; exact hd)
    exact ⟨x, hx, a, hxr, ha_lo, by linarith⟩
  · exact absurd (by rw [hxr, hyr, heq]) hxy
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r (m + 1))
      (θ := walkAngle C (deg3Idx C r) (m + 1)) hgt (by linarith)
      (by rw [← hxr, ← hyr, dist_comm]; exact hd)
    exact ⟨y, hy, b, hyr, hb_lo, by linarith⟩

/-! ### 2.1 The Law A flank predicates -/

/-- **Left Law A flank** of interval `r` (`D ≥ 4`): `p_1` is clean, `p_2` is a `mid5` corner
(degree `5`, triangular edge `2`, fifth neighbor `u5`), and the first inner apex `q_1` has two
upper unit neighbors other than `u5`. -/
structure Mid5LawAL (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (u5 : Plane) : Prop where
  hlen : 4 ≤ intLen C r
  hclean : CleanAt C r 0
  hdeg5 : (unitNbs M.X (ivP C r 2)).card = 5
  htri : isTriEdge M.X C (intVert C r 2)
  hu5 : u5 ∈ unitNbs M.X (ivP C r 2)
  hu5_ne : u5 ≠ ivP C r 1 ∧ u5 ≠ ivP C r 3 ∧ u5 ≠ ivQ C r 1 ∧ u5 ≠ ivQ C r 2
  h2 : 2 ≤ ((apexUpper C r 0).erase u5).card

/-- **Right Law A flank** of interval `r` (`D = n + 3 ≥ 4`, corner `c = n + 1 = D - 2`):
`p_{D-1}` is clean, `p_{D-2}` is a `mid5` corner (degree `5`, triangular edge `D - 3`, fifth
neighbor `u5`), and the last inner apex `q_{D-2}` has two upper unit neighbors other than `u5`. -/
structure Mid5LawAR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) (u5 : Plane) :
    Prop where
  hlen : intLen C r = n + 3
  hn : 1 ≤ n
  hclean : CleanAt C r (n + 1)
  hdeg5 : (unitNbs M.X (ivP C r (n + 1))).card = 5
  htri : isTriEdge M.X C (intVert C r n)
  hu5 : u5 ∈ unitNbs M.X (ivP C r (n + 1))
  hu5_ne : u5 ≠ ivP C r n ∧ u5 ≠ ivP C r (n + 2) ∧ u5 ≠ ivQ C r n ∧ u5 ≠ ivQ C r (n + 1)
  h2 : 2 ≤ ((apexUpper C r n).erase u5).card

/-- The `mid5` corner of a left Law A flank (`c = 2`). -/
theorem Mid5LawAL.corner {u5 : Plane} (h : Mid5LawAL C r u5) : Mid5Corner C r 2 u5 :=
  ⟨by norm_num, h.hclean.2.1, h.htri, h.hu5, h.hu5_ne.1, h.hu5_ne.2.1, h.hu5_ne.2.2.1,
    h.hu5_ne.2.2.2⟩

/-- The `mid5` corner of a right Law A flank (`c = n + 1`). -/
theorem Mid5LawAR.corner {n : ℕ} {u5 : Plane} (h : Mid5LawAR C r n u5) :
    Mid5Corner C r (n + 1) u5 :=
  ⟨by omega, h.htri, h.hclean.2.2, h.hu5, h.hu5_ne.1, h.hu5_ne.2.1, h.hu5_ne.2.2.1,
    h.hu5_ne.2.2.2⟩

/-- **Law A, left flank (`mid5LawAL_left_extreme`).** The first inner apex `q_1 = intApex C r 1`
(the apex whose upper-neighbor set is `apexUpper C r 0`) has a left-leaning upper neighbor
`t ≠ u5` with local angle `2π/3 - mid5GapL C r 2 u5 ≤ a₁ ≤ 2π/3 + intConc C r 0`; equivalently
`y' := 2π/3 - a₁ + intConc C r 0` satisfies `0 ≤ y' ≤ intConc C r 0 + mid5GapL C r 2 u5`. -/
theorem mid5LawAL_left_extreme {u5 : Plane} (h : Mid5LawAL C r u5) :
    ∃ t ∈ (apexUpper C r 0).erase u5, ∃ a₁ : ℝ,
      t = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + a₁) ∧
      (2 * Real.pi / 3 - mid5GapL C r 2 u5 ≤ a₁ ∧ a₁ ≤ 2 * Real.pi / 3 + intConc C r 0) ∧
      (0 ≤ 2 * Real.pi / 3 - a₁ + intConc C r 0 ∧
        2 * Real.pi / 3 - a₁ + intConc C r 0 ≤ intConc C r 0 + mid5GapL C r 2 u5) := by
  obtain ⟨t, ht, a₁, htr, hlo, hhi⟩ := lawAL_left_extreme (m := 0) h.hclean h.hu5 h.hu5_ne.1
    h.hu5_ne.2.1 h.hu5_ne.2.2.1 h.h2
  exact ⟨t, ht, a₁, htr, ⟨hlo, hhi⟩, by linarith, by linarith⟩

/-- **Law A, right flank (`mid5LawAR_right_extreme`).** The last inner apex
`q_{D-2} = intApex C r (n + 1)` has a right-leaning upper neighbor `s ≠ u5` with local angle
`π/3 - intConc C r (n + 1) ≤ a₀ ≤ π/3 + mid5GapR C r (n + 1) u5`; equivalently
`x' := intConc C r (n + 1) + a₀ - π/3` satisfies
`0 ≤ x' ≤ intConc C r (n + 1) + mid5GapR C r (n + 1) u5`. -/
theorem mid5LawAR_right_extreme {n : ℕ} {u5 : Plane} (h : Mid5LawAR C r n u5) :
    ∃ s ∈ (apexUpper C r n).erase u5, ∃ a₀ : ℝ,
      s = intApex C r (n + 1) + uVec (walkAngle C (deg3Idx C r) (n + 1) + a₀) ∧
      (Real.pi / 3 - intConc C r (n + 1) ≤ a₀ ∧
        a₀ ≤ Real.pi / 3 + mid5GapR C r (n + 1) u5) ∧
      (0 ≤ intConc C r (n + 1) + a₀ - Real.pi / 3 ∧
        intConc C r (n + 1) + a₀ - Real.pi / 3 ≤
          intConc C r (n + 1) + mid5GapR C r (n + 1) u5) := by
  obtain ⟨s, hs, a₀, hsr, hlo, hhi⟩ := lawAR_right_extreme (m := n) h.hclean h.hu5 h.hu5_ne.1
    h.hu5_ne.2.1 h.hu5_ne.2.2.2 h.h2
  exact ⟨s, hs, a₀, hsr, ⟨hlo, hhi⟩, by linarith, by linarith⟩

/-! ### 2.2 Abstract flank extremes and the cross-junction law -/

/-- **Right flank extreme** of interval `r` (`D = n + 3`): `p_{D-1}` is clean and the last inner
apex `q_{D-2}` has an upper neighbor `s ∈ U ⊆ M.X` of local angle
`π/3 - intConc C r (n + 1) ≤ a₀ ≤ π/3 + A` with far slack `A ≥ 0`. -/
def RExtAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) (A : ℝ)
    (U : Finset Plane) : Prop :=
  intLen C r = n + 3 ∧ CleanAt C r (n + 1) ∧ 0 ≤ A ∧ (∀ s ∈ U, s ∈ M.X) ∧
    ∃ s ∈ U, ∃ a₀ : ℝ,
      s = intApex C r (n + 1) + uVec (walkAngle C (deg3Idx C r) (n + 1) + a₀) ∧
      Real.pi / 3 - intConc C r (n + 1) ≤ a₀ ∧ a₀ ≤ Real.pi / 3 + A

/-- **Left flank extreme** of interval `r`: `p_1` is clean and the first inner apex `q_1` has an
upper neighbor `t ∈ U ⊆ M.X` of local angle `2π/3 - B ≤ a₁ ≤ 2π/3 + intConc C r 0` with far
slack `B ≥ 0`. -/
def LExtAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (B : ℝ) (U : Finset Plane) :
    Prop :=
  CleanAt C r 0 ∧ 0 ≤ B ∧ (∀ t ∈ U, t ∈ M.X) ∧
    ∃ t ∈ U, ∃ a₁ : ℝ,
      t = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + a₁) ∧
      2 * Real.pi / 3 - B ≤ a₁ ∧ a₁ ≤ 2 * Real.pi / 3 + intConc C r 0

/-- A right free flank is a right flank extreme with far slack `intConc C r n`. -/
theorem rFreeAt_rExt {n : ℕ} (h : RFreeAt C r n) :
    RExtAt C r n (intConc C r n) (apexUpper C r n) := by
  obtain ⟨hlen, hA, hB, h2⟩ := h
  obtain ⟨s, hs, -, -, a₀, -, hsr, -, ⟨h1, h2'⟩, -⟩ := apexUpper_two_extremes hA hB h2
  exact ⟨hlen, hB, cleanAt_conc_nonneg hA, fun _ hx => apexUpper_mem_X hx, s, hs, a₀, hsr, h1,
    h2'⟩

/-- A left free flank is a left flank extreme with far slack `intConc C r 1`. -/
theorem lFreeAt_lExt (h : LFreeAt C r) : LExtAt C r (intConc C r 1) (apexUpper C r 0) := by
  obtain ⟨hA, hB, h2⟩ := h
  obtain ⟨-, -, t, ht, -, a₁, -, htr, -, ⟨h1, h2'⟩⟩ := apexUpper_two_extremes hA hB h2
  exact ⟨hA, cleanAt_conc_nonneg hB, fun _ hx => apexUpper_mem_X hx, t, ht, a₁, htr, h1, h2'⟩

/-- A right Law A flank is a right flank extreme with far slack `mid5GapR C r (n + 1) u5`. -/
theorem Mid5LawAR.rExt {n : ℕ} {u5 : Plane} (h : Mid5LawAR C r n u5) :
    RExtAt C r n (mid5GapR C r (n + 1) u5) ((apexUpper C r n).erase u5) := by
  obtain ⟨s, hs, a₀, hsr, ⟨h1, h2'⟩, -⟩ := mid5LawAR_right_extreme h
  exact ⟨h.hlen, h.hclean, h.corner.gapR_nonneg,
    fun _ hx => apexUpper_mem_X (Finset.mem_erase.mp hx).2, s, hs, a₀, hsr, h1, h2'⟩

/-- A left Law A flank is a left flank extreme with far slack `mid5GapL C r 2 u5`. -/
theorem Mid5LawAL.lExt {u5 : Plane} (h : Mid5LawAL C r u5) :
    LExtAt C r (mid5GapL C r 2 u5) ((apexUpper C r 0).erase u5) := by
  obtain ⟨t, ht, a₁, htr, ⟨h1, h2'⟩, -⟩ := mid5LawAL_left_extreme h
  exact ⟨h.hclean, h.corner.gapL_nonneg,
    fun _ hx => apexUpper_mem_X (Finset.mem_erase.mp hx).2, t, ht, a₁, htr, h1, h2'⟩

/-- Two flank extremes sit on a `tri4`–`tri4` junction. -/
theorem triJunction_of_ext {n : ℕ} {A B : ℝ} {U V : Finset Plane} (hR : RExtAt C r n A U)
    (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V) : TriJunction C r := by
  have hu : intVert C r (n + 3) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [← hR.1]; exact intVert_last C r
  refine ⟨?_, ?_⟩
  · rw [← hu, intVert_prev_succ]; exact hR.2.1.2.1
  · have := hL.1.2.2
    rwa [intVert_zero] at this

/-- **Cross-junction law for abstract flank extremes (`crossJunc_ext_ge`).** With the exact sign
convention of `OuterCrossJunc.crossJunc_freePair_ge` (`x = intConc C r (n + 1)`, `a₂ = A`,
`y = intConc C r' 0`, `b₂ = B`): the sharp `arccos (5/6)` bound and the two half-weighted `π/6`
bounds. -/
theorem crossJunc_ext_ge {n : ℕ} {A B : ℝ} {U V : Finset Plane} (hR : RExtAt C r n A U)
    (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V) (hdisj : Disjoint U V) :
    Real.arccos (5 / 6) ≤ A + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 + B ∧
    Real.pi / 6 ≤ A + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 + B / 2 ∧
    Real.pi / 6 ≤ A / 2 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 + B := by
  have htriJ := triJunction_of_ext hR hL
  obtain ⟨hlen, hRB, hA0, hUX, s, hs, a₀, hsr, ha₀_lo, ha₀_hi⟩ := hR
  obtain ⟨hLA', hB0, hVX, t, ht, a₁, htr', ha₁_lo, ha₁_hi'⟩ := hL
  -- transport the right interval into the frame of `r`
  have hLA : CleanAt C r (n + 3) := by
    have := (cleanAt_add_intLen C r 0).mpr hLA'
    rw [hlen] at this; exact this
  have hc0 : intConc C r (n + 3) = intConc C (cycNext (numIntervals_pos C) r) 0 := by
    have := intConc_add_intLen C r 0
    rw [hlen] at this; exact this
  have hq1 : intApex C r (n + 4) = intApex C (cycNext (numIntervals_pos C) r) 1 := by
    have := intApex_add_intLen C r 1
    rw [hlen] at this; exact this
  have hu1 : uVec (walkAngle C (deg3Idx C r) (n + 4) + a₁) =
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) 1 + a₁) := by
    have := uVec_walkAngle_add_intLen C r 1 a₁
    rw [hlen] at this; exact this
  have htr : t = intApex C r (n + 4) + uVec (walkAngle C (deg3Idx C r) (n + 4) + a₁) := by
    rw [hq1, hu1]; exact htr'
  rw [← hc0] at ha₁_hi' ⊢
  -- concavities and headings
  have hx := cleanAt_conc_nonneg hRB
  have hy := cleanAt_conc_nonneg hLA
  obtain ⟨-, -, -, -, hjump, -⟩ := triJunction_frame (k := n + 2) hlen htriJ
  have hw1 := intConc_eq_walkAngle_sub C r (n + 1)
  have hw3 := intConc_eq_walkAngle_sub C r (n + 3)
  -- edges
  have e1 : C.poly.v (intVert C r (n + 2)) - C.poly.v (intVert C r (n + 1)) =
      uVec (walkAngle C (deg3Idx C r) (n + 1)) := edge_uVec_eq C (deg3Idx C r) (n + 1)
  have e2 : C.poly.v (intVert C r (n + 3)) - C.poly.v (intVert C r (n + 2)) =
      uVec (walkAngle C (deg3Idx C r) (n + 2)) := edge_uVec_eq C (deg3Idx C r) (n + 2)
  have e3 : C.poly.v (intVert C r (n + 4)) - C.poly.v (intVert C r (n + 3)) =
      uVec (walkAngle C (deg3Idx C r) (n + 3)) := edge_uVec_eq C (deg3Idx C r) (n + 3)
  have e4 : C.poly.v (intVert C r (n + 5)) - C.poly.v (intVert C r (n + 4)) =
      uVec (walkAngle C (deg3Idx C r) (n + 4)) := edge_uVec_eq C (deg3Idx C r) (n + 4)
  have hne : s ≠ t := fun hst => Finset.disjoint_left.mp hdisj hs (hst ▸ ht)
  have hdist : 1 ≤ dist s t := M.hX (hUX s hs) (hVX t ht) hne
  -- standard form
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = walkAngle C (deg3Idx C r) (n + 2) := ⟨_, rfl⟩
  have hW1 : walkAngle C (deg3Idx C r) (n + 1) = θ + intConc C r (n + 1) := by
    rw [hθ]; linarith
  have hW3 : walkAngle C (deg3Idx C r) (n + 3) = θ + Real.pi / 3 := by
    rw [hθ]; exact hjump
  have hW4 : walkAngle C (deg3Idx C r) (n + 4) = θ + Real.pi / 3 - intConc C r (n + 3) := by
    rw [← hW3]; linarith
  rw [← hθ] at e2
  rw [hW1] at e1 hsr
  rw [hW3] at e3
  rw [hW4] at e4 htr
  have hp2 : C.poly.v (intVert C r (n + 2)) = C.poly.v (intVert C r (n + 3)) - uVec θ := by
    rw [← e2, sub_sub_cancel]
  have hp4 : C.poly.v (intVert C r (n + 4)) =
      C.poly.v (intVert C r (n + 3)) + uVec (θ + Real.pi / 3) := by
    rw [← e3]; abel
  have hs_form : s = C.poly.v (intVert C r (n + 3)) - uVec θ +
      uVec (θ + intConc C r (n + 1) + 2 * Real.pi / 3) +
      uVec (θ + Real.pi / 3 + (intConc C r (n + 1) + a₀ - Real.pi / 3)) := by
    rw [hsr]
    unfold intApex
    rw [qInt_eq_add_uVec_right e1, hp2,
      show θ + intConc C r (n + 1) + a₀ =
        θ + Real.pi / 3 + (intConc C r (n + 1) + a₀ - Real.pi / 3) by ring]
  have ht_form : t = C.poly.v (intVert C r (n + 3)) + uVec (θ + Real.pi / 3) +
      uVec (θ + 2 * Real.pi / 3 - intConc C r (n + 3)) +
      uVec (θ + Real.pi - (2 * Real.pi / 3 - a₁ + intConc C r (n + 3))) := by
    rw [htr]
    unfold intApex
    rw [qInt_eq_add_uVec_left e4, hp4,
      show θ + Real.pi / 3 - intConc C r (n + 3) + Real.pi / 3 =
        θ + 2 * Real.pi / 3 - intConc C r (n + 3) by ring,
      show θ + Real.pi / 3 - intConc C r (n + 3) + a₁ =
        θ + Real.pi - (2 * Real.pi / 3 - a₁ + intConc C r (n + 3)) by ring]
  rw [hs_form, ht_form] at hdist
  have hx'0 : 0 ≤ intConc C r (n + 1) + a₀ - Real.pi / 3 := by linarith
  have hx'1 : intConc C r (n + 1) + a₀ - Real.pi / 3 ≤ intConc C r (n + 1) + A := by
    linarith
  have hy'0 : 0 ≤ 2 * Real.pi / 3 - a₁ + intConc C r (n + 3) := by linarith
  have hy'1 : 2 * Real.pi / 3 - a₁ + intConc C r (n + 3) ≤ intConc C r (n + 3) + B := by
    linarith
  have k1 := crossJunc_plane_arccos hx hA0 hy hB0 hx'0 hx'1 hy'0 hy'1 hdist
  have k2 := crossJunc_plane_half_right hx hA0 hy hB0 hx'0 hx'1 hy'0 hy'1 hdist
  have k3 := crossJunc_plane_half_left hx hA0 hy hB0 hx'0 hx'1 hy'0 hy'1 hdist
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### 2.3 Law A cross-junction laws -/

/-- **`(R_free, LawA_L)` cross-junction law (`crossJunc_lawAL_ge`).** The left interval `r` ends
in a free flank, the right interval `r'` starts with a left Law A flank: the three bounds of
`crossJunc_freePair_ge` hold with `b₂ := mid5GapL C r' 2 u5` in place of `intConc C r' 1`. -/
theorem crossJunc_lawAL_ge {n : ℕ} {u5 : Plane} (hR : RFreeAt C r n)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r n)
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5)) :
    Real.arccos (5 / 6) ≤ intConc C r n + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ∧
    Real.pi / 6 ≤ intConc C r n + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 / 2 ∧
    Real.pi / 6 ≤ intConc C r n / 2 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 :=
  crossJunc_ext_ge (rFreeAt_rExt hR) hL.lExt hd

/-- `(R_free, LawA_L)` is worth strictly more than `335` tenth-degrees. -/
theorem crossJunc_lawAL_gt_335 {n : ℕ} {u5 : Plane} (hR : RFreeAt C r n)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r n)
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5)) :
    (335 : ℝ) * ddeg < intConc C r n + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 :=
  lt_of_lt_of_le arccos_five_sixths_gt_335_ddeg (crossJunc_lawAL_ge hR hL hd).1

/-- **`(R_1tau, LawA_L)`:** `π/3 = 600` tenth-degrees on the last four interior vertices of `r`
and the Law A flank of `r'` (edge credit `-265` / `-264` at reserve `335` / `336`). -/
theorem crossJunc_r1tau_lawAL_ge {k : ℕ} {u5 : Plane} (hτ : R1TauAt C r k)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r (k + 2))
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5)) :
    Real.pi / 3 ≤ intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) +
      intConc C r (k + 3) +
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5) := by
  have h1 : Real.pi / 6 ≤ intConc C r (k + 2) / 2 + intConc C r (k + 3) +
      intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 := (crossJunc_lawAL_ge hτ.2 hL hd).2.2
  have h2 := hτ.bounds.2
  linarith

/-- **`(R_2tau, LawA_L)`:** `π/3` on the last four interior vertices of `r` and the Law A flank
of `r'` (edge credit `-277` at reserve `323`). -/
theorem crossJunc_r2tau_lawAL_ge {k : ℕ} {u5 : Plane} (hτ : H3OneTwoTauR C r k)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r (k + 2))
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5)) :
    Real.pi / 3 ≤ intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) +
      intConc C r (k + 3) +
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5) := by
  have h1 : Real.pi / 6 ≤ intConc C r (k + 2) / 2 + intConc C r (k + 3) +
      intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 := (crossJunc_lawAL_ge hτ.1 hL hd).2.2
  have h2 := hτ.inner_half
  linarith

/-- **`(LawA_R, L_free)` cross-junction law (`crossJunc_lawAR_ge`, mirror).** The three bounds of
`crossJunc_freePair_ge` hold with `a₂ := mid5GapR C r (n + 1) u5` in place of `intConc C r n`. -/
theorem crossJunc_lawAR_ge {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hL : LFreeAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0)) :
    Real.arccos (5 / 6) ≤ mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 ∧
    Real.pi / 6 ≤ mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 / 2 ∧
    Real.pi / 6 ≤ mid5GapR C r (n + 1) u5 / 2 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 :=
  crossJunc_ext_ge hR.rExt (lFreeAt_lExt hL) hd

/-- `(LawA_R, L_free)` is worth strictly more than `335` tenth-degrees. -/
theorem crossJunc_lawAR_gt_335 {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hL : LFreeAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0)) :
    (335 : ℝ) * ddeg < mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 :=
  lt_of_lt_of_le arccos_five_sixths_gt_335_ddeg (crossJunc_lawAR_ge hR hL hd).1

/-- **`(LawA_R, L_1tau)`:** `π/3` on the Law A flank of `r` and the first four interior vertices
of `r'` (edge credit `-265` / `-264`). -/
theorem crossJunc_lawAR_l1tau_ge {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0)) :
    Real.pi / 3 ≤ mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 +
        intConc C (cycNext (numIntervals_pos C) r) 2 +
        intConc C (cycNext (numIntervals_pos C) r) 3) := by
  have h1 := (crossJunc_lawAR_ge hR hτ.1 hd).2.1
  have h2 := hτ.bounds.2
  linarith

/-- **`(LawA_R, L_2tau)`:** `π/3` on the Law A flank of `r` and the first four interior vertices
of `r'` (edge credit `-277`). -/
theorem crossJunc_lawAR_l2tau_ge {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hτ : H3OneTwoTauL C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0)) :
    Real.pi / 3 ≤ mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 +
        intConc C (cycNext (numIntervals_pos C) r) 2 +
        intConc C (cycNext (numIntervals_pos C) r) 3) := by
  have h1 := (crossJunc_lawAR_ge hR hτ.1 hd).2.1
  have h2 := hτ.inner_half
  linarith

/-- **`(LawA_R, LawA_L)`:** both flanks at the junction are Law A flanks. -/
theorem crossJunc_lawAR_lawAL_ge {n : ℕ} {u5 v5 : Plane} (hR : Mid5LawAR C r n u5)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) v5)
    (hd : Disjoint ((apexUpper C r n).erase u5)
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase v5)) :
    Real.arccos (5 / 6) ≤ mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 v5 ∧
    Real.pi / 6 ≤ mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 v5 / 2 ∧
    Real.pi / 6 ≤ mid5GapR C r (n + 1) u5 / 2 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 v5 :=
  crossJunc_ext_ge hR.rExt hL.lExt hd

/-- `(LawA_R, LawA_L)` is worth strictly more than `335` tenth-degrees. -/
theorem crossJunc_lawAR_lawAL_gt_335 {n : ℕ} {u5 v5 : Plane} (hR : Mid5LawAR C r n u5)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) v5)
    (hd : Disjoint ((apexUpper C r n).erase u5)
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase v5)) :
    (335 : ℝ) * ddeg < mid5GapR C r (n + 1) u5 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 v5 :=
  lt_of_lt_of_le arccos_five_sixths_gt_335_ddeg (crossJunc_lawAR_lawAL_ge hR hL hd).1

/-! ### 2.4 `M1` corners next to a Law A flank -/

/-- **Left `M1` free-corner laws for an abstract right flank extreme** (generalizes
`m1_left_free_bounds`): with far slack `A` in place of `intConc C rL n`,
`arccos (5/6) ≤ dm1 + (A + intConc C rL (n + 1))`, and `7π/30 ≤ dm1 + (A + intConc C rL (n + 1))`
if `ba ≤ 7π/12`. -/
theorem m1_left_ext_bounds {rL : Fin (numIntervals C)} {n : ℕ} {A : ℝ} {U : Finset Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hR : RExtAt C rL n A U)
    (h2 : 2 ≤ (cornerUpperL C rL n).card) (hdisj : Disjoint U (cornerUpperL C rL n)) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (A + intConc C rL (n + 1)) ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (A + intConc C rL (n + 1))) := by
  obtain ⟨hlenL, hB, hA0, hUX, s, hs, a₀, hsr, ha₀_lo, ha₀_hi⟩ := hR
  have hpi := Real.pi_pos
  have hdm0 := h.delta_nonneg
  obtain ⟨t, ht, a₁, htr, ha₁_lo, ha₁_hi, ha₁_n⟩ :=
    cornerUpperL_left_extreme hr h hlenL hB hdm h2
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hB
  have hcM := intConc_eq_walkAngle_sub C rL (n + 1)
  have heL := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have heR := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have hθ : walkAngle C (deg3Idx C rL) (n + 2) =
      walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (hUX s hs) (cornerUpperL_mem_X ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hA0 hτ1 hdm0 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd
  refine ⟨by linarith, fun h105 => ?_⟩
  have ha₁_n' := ha₁_n (by linarith)
  have hd' := hd
  rw [show walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) + a₁ =
    walkAngle C (deg3Idx C rL) (n + 1) + (a₁ - intConc C rL (n + 1)) by ring] at hd'
  have h420 := outer_m1_q_ext2_ge_420 (b := a₁ - intConc C rL (n + 1)) heL heR hdm0 hτ1 hA0
    ha₀_lo ha₀_hi (by linarith) (by linarith) hd'
  linarith

/-- **Right `M1` free-corner laws for an abstract left flank extreme** (generalizes
`m1_right_free_bounds`): with far slack `B` in place of the second concavity of the right flank
`r' = cycNext r`, `arccos (5/6) ≤ dm1 + (intConc C r' 0 + B)`, and
`7π/30 ≤ dm1 + (intConc C r' 0 + B)` if `bb ≤ 7π/12`. -/
theorem m1_right_ext_bounds {B : ℝ} {V : Finset Plane} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
    (h2 : 2 ≤ (cornerUpperR C r).card) (hdisj : Disjoint (cornerUpperR C r) V) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C (cycNext (numIntervals_pos C) r) 0 + B) ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C (cycNext (numIntervals_pos C) r) 0 + B)) := by
  obtain ⟨hA', hB0, hVX, t, ht, a₁, htr', ha₁_lo, ha₁_hi'⟩ := hL
  have hpi := Real.pi_pos
  have hdm0 := h.delta_nonneg
  -- transport the right flank into the frame of the `M1` interval
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.hlen 0).mpr hA'
  have hc : intConc C r 1 = intConc C (cycNext (numIntervals_pos C) r) 0 :=
    intConc_succ_of_len_one h.hlen 0
  have hq : intApex C r 2 = intApex C (cycNext (numIntervals_pos C) r) 1 := by
    show qInt (C.poly.v (intVert C r (1 + 1))) (C.poly.v (intVert C r (2 + 1))) =
      qInt (C.poly.v (intVert C (cycNext (numIntervals_pos C) r) 1))
        (C.poly.v (intVert C (cycNext (numIntervals_pos C) r) (1 + 1)))
    rw [intVert_succ_of_len_one h.hlen 1, intVert_succ_of_len_one h.hlen 2]
  have hu : uVec (walkAngle C (deg3Idx C r) 2 + a₁) =
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) 1 + a₁) := by
    have h1 := uVec_walkAngle_add_intLen C r 1 a₁
    rw [h.hlen] at h1; exact h1
  have htr : t = intApex C r 2 + uVec (walkAngle C (deg3Idx C r) 2 + a₁) := by
    rw [hq, hu]; exact htr'
  rw [← hc] at ha₁_hi' ⊢
  obtain ⟨s, hs, γ₀, hsr, hγ_lo, hγ_hi, hγ_n⟩ := cornerUpperR_right_extreme h hA hdm h2
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hA
  have hcM := intConc_eq_walkAngle_sub C r 1
  have heL := edge_uVec_eq C (deg3Idx C r) 1
  have heR := edge_uVec_eq C (deg3Idx C r) 2
  have hθ : walkAngle C (deg3Idx C r) 2 = walkAngle C (deg3Idx C r) 1 - intConc C r 1 := by
    rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (cornerUpperR_mem_X hs) (hVX t ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hdm0 hτ1 hB0 hγ_lo hγ_hi ha₁_lo ha₁_hi' hd
  refine ⟨by linarith, fun h105 => ?_⟩
  have hγ_n' := hγ_n (by linarith)
  have h420 := outer_m1_q_ext2_ge_420_mirror heL heR hdm0 hτ1 hB0 hγ_lo (by linarith)
    ha₁_lo ha₁_hi' hd
  linarith

/-- **One-sided `M1` bound package** of side kind `k` with consumed concavity `e`: `0 ≤ e`, the
all-shapes bound `allD` and the `≤ 105°` bound `d105` on `dm1 + e`. -/
def M1SideBound (dm1 ang : ℝ) (k : M1Side) (e : ℝ) : Prop :=
  0 ≤ e ∧ (k.allD : ℝ) * ddeg ≤ dm1 + e ∧
    (ang ≤ 7 * Real.pi / 12 → (k.d105 : ℝ) * ddeg ≤ dm1 + e)

/-- A realized classical left side satisfies its bound package. -/
theorem m1LeftSide_sideBound {rL : Fin (numIntervals C)} {k : M1Side} {e : ℝ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hs : M1LeftSide C rL k e) :
    M1SideBound (m1Delta C r) (m1AlphaOut C r) k e := by
  obtain ⟨h0, -, ha, h5⟩ := hs.bounds hr h hdm
  exact ⟨h0, ha, h5⟩

/-- A realized classical right side satisfies its bound package. -/
theorem m1RightSide_sideBound {k : M1Side} {e : ℝ} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hs : M1RightSide C r k e) :
    M1SideBound (m1Delta C r) (m1BetaIn C r) k e := by
  obtain ⟨h0, -, ha, h5⟩ := hs.bounds h hdm
  exact ⟨h0, ha, h5⟩

/-- An abstract right flank extreme on the left of an `M1` corner has the bound package of a
`free` side. -/
theorem m1_left_ext_sideBound {rL : Fin (numIntervals C)} {n : ℕ} {A : ℝ} {U : Finset Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hR : RExtAt C rL n A U)
    (h2 : 2 ≤ (cornerUpperL C rL n).card) (hdisj : Disjoint U (cornerUpperL C rL n)) :
    M1SideBound (m1Delta C r) (m1AlphaOut C r) .free (A + intConc C rL (n + 1)) := by
  obtain ⟨h1, h105⟩ := m1_left_ext_bounds hr h hdm hR h2 hdisj
  have h335 := arccos_five_sixths_gt_335_ddeg
  have h420 : 7 * Real.pi / 30 = (420 : ℝ) * ddeg := by unfold ddeg; ring
  refine ⟨add_nonneg hR.2.2.1 (cleanAt_conc_nonneg hR.2.1), ?_, fun hb => ?_⟩
  · simp only [M1Side.allD]; push_cast; linarith
  · have := h105 hb
    simp only [M1Side.d105]; push_cast; linarith

/-- An abstract left flank extreme on the right of an `M1` corner has the bound package of a
`free` side. -/
theorem m1_right_ext_sideBound {B : ℝ} {V : Finset Plane} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
    (h2 : 2 ≤ (cornerUpperR C r).card) (hdisj : Disjoint (cornerUpperR C r) V) :
    M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C (cycNext (numIntervals_pos C) r) 0 + B) := by
  obtain ⟨h1, h105⟩ := m1_right_ext_bounds h hdm hL h2 hdisj
  have h335 := arccos_five_sixths_gt_335_ddeg
  have h420 : 7 * Real.pi / 30 = (420 : ℝ) * ddeg := by unfold ddeg; ring
  refine ⟨add_nonneg (cleanAt_conc_nonneg hL.1) hL.2.1, ?_, fun hb => ?_⟩
  · simp only [M1Side.allD]; push_cast; linarith
  · have := h105 hb
    simp only [M1Side.d105]; push_cast; linarith

/-- **`M1_lo` edge credits from bound packages** (`m1_lo_edge_credits` with the side witnesses
replaced by their one-sided bounds). -/
theorem m1_lo_edge_credits_of_bounds (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg) {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1SideBound (m1Delta C r) (m1AlphaOut C r) kL eL)
    (hR : M1SideBound (m1Delta C r) (m1BetaIn C r) kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hL
  obtain ⟨hR0, hRa, hR5⟩ := hR
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 0) (dmax := 170)
    (cL := kL.creditLo + kL.reserve) (cR := kR.creditLo + kR.reserve)
    (by push_cast; linarith [h.delta_nonneg]) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> simp [M1Side.creditLo, M1Side.reserve, M1Side.allD])
    (by cases kR <;> simp [M1Side.creditLo, M1Side.reserve, M1Side.allD])
    (by cases kL <;> cases kR <;>
      simp [M1Side.creditLo, M1Side.reserve, M1Side.allD, M1Side.d105])
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- **`M1_hi` edge credits from bound packages.** -/
theorem m1_hi_edge_credits_of_bounds (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1SideBound (m1Delta C r) (m1AlphaOut C r) kL eL)
    (hR : M1SideBound (m1Delta C r) (m1BetaIn C r) kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hL
  obtain ⟨hR0, hRa, hR5⟩ := hR
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 170) (dmax := 300)
    (cL := kL.creditHi + kL.reserve) (cR := kR.creditHi + kR.reserve)
    (by push_cast; linarith) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> simp [M1Side.creditHi, M1Side.reserve, M1Side.allD])
    (by cases kR <;> simp [M1Side.creditHi, M1Side.reserve, M1Side.allD])
    (by cases kL <;> cases kR <;>
      simp [M1Side.creditHi, M1Side.reserve, M1Side.allD, M1Side.d105])
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- **Right Law A flank on the left of an `M1` corner.** The flank `rL` (`D = n + 3`) ends in a
right Law A flank; the left corner apex of the `M1` corner `cycNext rL` has two upper neighbors,
disjoint from the upper neighbors (other than `u5`) of the last inner apex of `rL`. -/
structure M1LeftLawAR (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) (n : ℕ) (u5 : Plane) :
    Prop where
  hlaw : Mid5LawAR C rL n u5
  h2 : 2 ≤ (cornerUpperL C rL n).card
  hdisj : Disjoint ((apexUpper C rL n).erase u5) (cornerUpperL C rL n)

/-- **Left Law A flank on the right of an `M1` corner `r`.** The flank `cycNext r` starts with a
left Law A flank; the right corner apex of `r` has two upper neighbors, disjoint from the upper
neighbors (other than `u5`) of the first inner apex of `cycNext r`. -/
structure M1RightLawAL (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (u5 : Plane) :
    Prop where
  hlaw : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5
  h2 : 2 ≤ (cornerUpperR C r).card
  hdisj : Disjoint (cornerUpperR C r)
    ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5)

/-- Left side of an `M1` corner: a classical `M1LeftSide`, or a right Law A flank (kind `free`
with consumed concavity `mid5GapR + intConc (D - 2)`). -/
inductive M1LeftSideExt (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) : M1Side → ℝ → Prop
  | base {k : M1Side} {e : ℝ} (h : M1LeftSide C rL k e) : M1LeftSideExt C rL k e
  | lawAR {n : ℕ} {u5 : Plane} (h : M1LeftLawAR C rL n u5) :
      M1LeftSideExt C rL .free (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1))

/-- Right side of an `M1` corner `r`: a classical `M1RightSide`, or a left Law A flank of
`cycNext r` (kind `free` with consumed concavity `intConc 0 + mid5GapL`, in the frame of
`cycNext r`). -/
inductive M1RightSideExt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : M1Side → ℝ → Prop
  | base {k : M1Side} {e : ℝ} (h : M1RightSide C r k e) : M1RightSideExt C r k e
  | lawAL {u5 : Plane} (h : M1RightLawAL C r u5) :
      M1RightSideExt C r .free (intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5)

theorem M1LeftSideExt.sideBound {rL : Fin (numIntervals C)} {k : M1Side} {e : ℝ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hs : M1LeftSideExt C rL k e) :
    M1SideBound (m1Delta C r) (m1AlphaOut C r) k e := by
  cases hs with
  | base hb => exact m1LeftSide_sideBound hr h hdm hb
  | lawAR hl => exact m1_left_ext_sideBound hr h hdm hl.hlaw.rExt hl.h2 hl.hdisj

theorem M1RightSideExt.sideBound {k : M1Side} {e : ℝ} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hs : M1RightSideExt C r k e) :
    M1SideBound (m1Delta C r) (m1BetaIn C r) k e := by
  cases hs with
  | base hb => exact m1RightSide_sideBound h hdm hb
  | lawAL hl => exact m1_right_ext_sideBound h hdm hl.hlaw.lExt hl.h2 hl.hdisj

/-- **`M1_lo` (`dm1 ≤ 17.0°`, `W = 0`) with classical or Law A sides:** all side pairs. -/
theorem m1_lo_edge_credits_ext {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by
    rw [pi_div_three_eq_ddeg]; linarith [ddeg_pos]
  exact m1_lo_edge_credits_of_bounds h hdm (hsL.sideBound hr h hdm3) (hsR.sideBound h hdm3)

/-- **`M1_hi` (`17.0° ≤ dm1 ≤ 30.0°`, `W = -170`) with classical or Law A sides.** -/
theorem m1_hi_edge_credits_ext {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by
    rw [pi_div_three_eq_ddeg]; linarith [ddeg_pos]
  exact m1_hi_edge_credits_of_bounds h hdm_lo hdm_hi (hsL.sideBound hr h hdm3)
    (hsR.sideBound h hdm3)

/-- **`m1_right_lawAL_credits`: an `M1` corner whose right flank is a left Law A flank** receives
the `free`-side edge credits `290` (`M1_lo`, `W = 0`) and `140` (`M1_hi`, `W = -170`) against the
Law A concavity `intConc C r' 0 + mid5GapL C r' 2 u5`, for ANY left side. -/
theorem m1_right_lawAL_credits {rL : Fin (numIntervals C)} {u5 : Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hside : M1RightLawAL C r u5) {kL : M1Side} {eL : ℝ} (hsL : M1LeftSideExt C rL kL eL) :
    (m1Delta C r ≤ (170 : ℝ) * ddeg →
      ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
        ((kL.creditLo + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
        (290 : ℝ) * ddeg ≤ slR + (intConc C (cycNext (numIntervals_pos C) r) 0 +
          mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5)) ∧
    ((170 : ℝ) * ddeg ≤ m1Delta C r → m1Delta C r ≤ (300 : ℝ) * ddeg →
      ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
        ((kL.creditHi + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
        (140 : ℝ) * ddeg ≤ slR + (intConc C (cycNext (numIntervals_pos C) r) 0 +
          mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5)) := by
  refine ⟨fun hdm => ?_, fun hlo hhi => ?_⟩
  · obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ :=
      m1_lo_edge_credits_ext hr h hdm hsL (M1RightSideExt.lawAL hside)
    refine ⟨slL, slR, ⟨h1, h2, h3⟩, h4, ?_⟩
    simp only [M1Side.creditLo, M1Side.reserve] at h5
    push_cast at h5
    linarith
  · obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ :=
      m1_hi_edge_credits_ext hr h hlo hhi hsL (M1RightSideExt.lawAL hside)
    refine ⟨slL, slR, ⟨h1, h2, h3⟩, h4, ?_⟩
    simp only [M1Side.creditHi, M1Side.reserve] at h5
    push_cast at h5
    linarith

/-- **`m1_left_lawAR_credits`: an `M1` corner whose left flank is a right Law A flank** receives
the `free`-side edge credits `290` (`M1_lo`) and `140` (`M1_hi`) against the Law A concavity
`mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)`, for ANY right side. -/
theorem m1_left_lawAR_credits {rL : Fin (numIntervals C)} {n : ℕ} {u5 : Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hside : M1LeftLawAR C rL n u5) {kR : M1Side} {eR : ℝ} (hsR : M1RightSideExt C r kR eR) :
    (m1Delta C r ≤ (170 : ℝ) * ddeg →
      ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
        (290 : ℝ) * ddeg ≤ (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)) + slL ∧
        ((kR.creditLo + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR) ∧
    ((170 : ℝ) * ddeg ≤ m1Delta C r → m1Delta C r ≤ (300 : ℝ) * ddeg →
      ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
        (140 : ℝ) * ddeg ≤ (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)) + slL ∧
        ((kR.creditHi + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR) := by
  refine ⟨fun hdm => ?_, fun hlo hhi => ?_⟩
  · obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ :=
      m1_lo_edge_credits_ext hr h hdm (M1LeftSideExt.lawAR hside) hsR
    refine ⟨slL, slR, ⟨h1, h2, h3⟩, ?_, h5⟩
    simp only [M1Side.creditLo, M1Side.reserve] at h4
    push_cast at h4
    linarith
  · obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ :=
      m1_hi_edge_credits_ext hr h hlo hhi (M1LeftSideExt.lawAR hside) hsR
    refine ⟨slL, slR, ⟨h1, h2, h3⟩, ?_, h5⟩
    simp only [M1Side.creditHi, M1Side.reserve] at h4
    push_cast at h4
    linarith

/-- **`m1_lawAR_lawAL_credits`: an `M1` corner with Law A flanks on both sides** receives the
`free`-side edge credits `290` (`M1_lo`, `W = 0`) and `140` (`M1_hi`, `W = -170`) on both sides. -/
theorem m1_lawAR_lawAL_credits {rL : Fin (numIntervals C)} {n : ℕ} {u5 u5' : Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hsideL : M1LeftLawAR C rL n u5) (hsideR : M1RightLawAL C r u5') :
    (m1Delta C r ≤ (170 : ℝ) * ddeg →
      ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
        (290 : ℝ) * ddeg ≤ (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)) + slL ∧
        (290 : ℝ) * ddeg ≤ slR + (intConc C (cycNext (numIntervals_pos C) r) 0 +
          mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5')) ∧
    ((170 : ℝ) * ddeg ≤ m1Delta C r → m1Delta C r ≤ (300 : ℝ) * ddeg →
      ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
        (140 : ℝ) * ddeg ≤ (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)) + slL ∧
        (140 : ℝ) * ddeg ≤ slR + (intConc C (cycNext (numIntervals_pos C) r) 0 +
          mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5')) := by
  have hc := m1_left_lawAR_credits hr h hsideL (M1RightSideExt.lawAL hsideR)
  refine ⟨fun hdm => ?_, fun hlo hhi => ?_⟩
  · obtain ⟨slL, slR, hz, h4, h5⟩ := hc.1 hdm
    refine ⟨slL, slR, hz, h4, ?_⟩
    simp only [M1Side.creditLo, M1Side.reserve] at h5
    push_cast at h5
    linarith
  · obtain ⟨slL, slR, hz, h4, h5⟩ := hc.2 hlo hhi
    refine ⟨slL, slR, hz, h4, ?_⟩
    simp only [M1Side.creditHi, M1Side.reserve] at h5
    push_cast at h5
    linarith

/-! ### 2.5 Zone certificates of a `mid5` interval (`W = 0`) -/

/-- **Master turn bound of a `mid5` interval.** For an interval whose first and last edges are
triangular and a corner index `m + 1`: the interval turn, two windows of concavities on either
side of the corner, and the two gaps of the corner sum to at most `0`. The corner concavity is
split as `π/3 + mid5GapL + mid5GapR`; its `π/3` cancels the turn of the two degree-3 ends. -/
theorem mid5_turn_add_windows_le {m aL lL aR lR : ℕ} (u5 : Plane)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hL : aL + lL ≤ m) (hR : m + 1 ≤ aR) (hRD : aR + lR ≤ intLen C r - 1) (hlR : 1 ≤ lR) :
    intervalTurn C r + ∑ i ∈ Finset.range lL, intConc C r (aL + i) +
      ∑ i ∈ Finset.range lR, intConc C r (aR + i) +
      (mid5GapL C r (m + 1) u5 + mid5GapR C r (m + 1) u5) ≤ 0 := by
  have hT : intervalTurn C r =
      Real.pi / 3 - ∑ j : Fin (intLen C r - 1), intConc C r j.val :=
    intervalTurn_both_tri_eq C r htriF htriLast
  have hall : ∀ j : Fin (intLen C r - 1), 0 ≤ intConc C r j.val := fun j =>
    intConc_nonneg (by have := j.isLt; omega)
  have hmD : m < intLen C r - 1 := by omega
  have hnot : (⟨m, hmD⟩ : Fin (intLen C r - 1)) ∉ win C r aL lL ∪ win C r aR lR := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h1
    · have h2 : m < aL + lL := (mem_win.mp h1).2
      omega
    · have h2 : aR ≤ m := (mem_win.mp h1).1
      omega
  have hsub : ∑ j ∈ insert (⟨m, hmD⟩ : Fin (intLen C r - 1)) (win C r aL lL ∪ win C r aR lR),
      intConc C r j.val ≤ ∑ j : Fin (intLen C r - 1), intConc C r j.val :=
    Finset.sum_le_univ_sum_of_nonneg hall
  have e1 : ∑ j ∈ win C r aL lL, intConc C r j.val =
      ∑ i ∈ Finset.range lL, intConc C r (aL + i) :=
    sum_win aL lL (by omega) (fun i => intConc C r i)
  have e2 : ∑ j ∈ win C r aR lR, intConc C r j.val =
      ∑ i ∈ Finset.range lR, intConc C r (aR + i) :=
    sum_win aR lR hRD (fun i => intConc C r i)
  rw [Finset.sum_insert hnot, Finset.sum_union (win_disjoint (by omega)), e1, e2] at hsub
  have hsub' : intConc C r m + (∑ i ∈ Finset.range lL, intConc C r (aL + i) +
      ∑ i ∈ Finset.range lR, intConc C r (aR + i)) ≤
      ∑ j : Fin (intLen C r - 1), intConc C r j.val := hsub
  have hid := intConc_eq_gaps_succ C r m u5
  linarith

/-- **`mid5` zone certificate, `L4 = 1`, `R4 = 1`** (`D = 4`, corner `c = 2`): left slack
`intConc 0 + mid5GapL`, right slack `mid5GapR + intConc 2`. -/
theorem mid5_zoneCert_one_one {u5 : Plane} (hlen : intLen C r = 4) (hc : Mid5Corner C r 2 u5)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    ZoneCert C r 0 (intConc C r 0 + mid5GapL C r 2 u5) (mid5GapR C r 2 u5 + intConc C r 2) := by
  have h : intervalTurn C r + ∑ i ∈ Finset.range 1, intConc C r (0 + i) +
      ∑ i ∈ Finset.range 1, intConc C r (2 + i) +
      (mid5GapL C r 2 u5 + mid5GapR C r 2 u5) ≤ 0 :=
    mid5_turn_add_windows_le (m := 1) u5 htriF htriLast (by omega) (by omega) (by omega)
      (by omega)
  simp only [Finset.sum_range_one, Nat.add_zero] at h
  refine ⟨add_nonneg (intConc_nonneg (by omega)) hc.gapL_nonneg,
    add_nonneg hc.gapR_nonneg (intConc_nonneg (by omega)), ?_⟩
  push_cast
  linarith

/-- **`mid5` zone certificate, `L4 = 1`, `R4 ≥ 2`** (`D = n + 3`, `n ≥ 2`, corner `c = 2`): left
slack `intConc 0 + mid5GapL`, right slack `intConc (D - 3) + intConc (D - 2)`. -/
theorem mid5_zoneCert_one_many {n : ℕ} {u5 : Plane} (hlen : intLen C r = n + 3) (hn : 2 ≤ n)
    (hc : Mid5Corner C r 2 u5)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    ZoneCert C r 0 (intConc C r 0 + mid5GapL C r 2 u5)
      (intConc C r n + intConc C r (n + 1)) := by
  have h : intervalTurn C r + ∑ i ∈ Finset.range 1, intConc C r (0 + i) +
      ∑ i ∈ Finset.range 2, intConc C r (n + i) +
      (mid5GapL C r 2 u5 + mid5GapR C r 2 u5) ≤ 0 :=
    mid5_turn_add_windows_le (m := 1) u5 htriF htriLast (by omega) (by omega) (by omega)
      (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, zero_add] at h
  have hgR := hc.gapR_nonneg
  refine ⟨add_nonneg (intConc_nonneg (by omega)) hc.gapL_nonneg,
    add_nonneg (intConc_nonneg (by omega)) (intConc_nonneg (by omega)), ?_⟩
  push_cast
  linarith

/-- **`mid5` zone certificate, `L4 ≥ 2`, `R4 = 1`** (`D = n + 3`, `n ≥ 2`, corner
`c = n + 1 = D - 2`): left slack `intConc 0 + intConc 1`, right slack
`mid5GapR + intConc (D - 2)`. -/
theorem mid5_zoneCert_many_one {n : ℕ} {u5 : Plane} (hlen : intLen C r = n + 3) (hn : 2 ≤ n)
    (hc : Mid5Corner C r (n + 1) u5)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    ZoneCert C r 0 (intConc C r 0 + intConc C r 1)
      (mid5GapR C r (n + 1) u5 + intConc C r (n + 1)) := by
  have h : intervalTurn C r + ∑ i ∈ Finset.range 2, intConc C r (0 + i) +
      ∑ i ∈ Finset.range 1, intConc C r (n + 1 + i) +
      (mid5GapL C r (n + 1) u5 + mid5GapR C r (n + 1) u5) ≤ 0 :=
    mid5_turn_add_windows_le (m := n) u5 htriF htriLast (by omega) (by omega) (by omega)
      (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, zero_add] at h
  have hgL := hc.gapL_nonneg
  refine ⟨add_nonneg (intConc_nonneg (by omega)) (intConc_nonneg (by omega)),
    add_nonneg hc.gapR_nonneg (intConc_nonneg (by omega)), ?_⟩
  push_cast
  linarith

/-- **`mid5` zone certificate, `L4 ≥ 2`, `R4 ≥ 2`** (`D = n + 3`, corner `c = m + 1` with
`3 ≤ c ≤ D - 3`): left slack `intConc 0 + intConc 1`, right slack
`intConc (D - 3) + intConc (D - 2)`. -/
theorem mid5_zoneCert_many_many {n m : ℕ} {u5 : Plane} (hlen : intLen C r = n + 3)
    (hm2 : 2 ≤ m) (hmn : m + 1 ≤ n) (hc : Mid5Corner C r (m + 1) u5)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    ZoneCert C r 0 (intConc C r 0 + intConc C r 1) (intConc C r n + intConc C r (n + 1)) := by
  have h : intervalTurn C r + ∑ i ∈ Finset.range 2, intConc C r (0 + i) +
      ∑ i ∈ Finset.range 2, intConc C r (n + i) +
      (mid5GapL C r (m + 1) u5 + mid5GapR C r (m + 1) u5) ≤ 0 :=
    mid5_turn_add_windows_le (m := m) u5 htriF htriLast (by omega) (by omega) (by omega)
      (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, zero_add] at h
  have hgL := hc.gapL_nonneg
  have hgR := hc.gapR_nonneg
  refine ⟨add_nonneg (intConc_nonneg (by omega)) (intConc_nonneg (by omega)),
    add_nonneg (intConc_nonneg (by omega)) (intConc_nonneg (by omega)), ?_⟩
  push_cast
  linarith

/-- The first edge of an interval with a left Law A flank is triangular. -/
theorem Mid5LawAL.triFirst {u5 : Plane} (h : Mid5LawAL C r u5) :
    isTriEdge M.X C (deg3Idx C r) := by
  have := h.hclean.2.2
  rwa [intVert_zero] at this

/-- The last edge of an interval with a right Law A flank is triangular. -/
theorem Mid5LawAR.triLast {n : ℕ} {u5 : Plane} (h : Mid5LawAR C r n u5) :
    isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
  have hu : intVert C r (n + 3) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [← h.hlen]; exact intVert_last C r
  rw [← hu, intVert_prev_succ]
  exact h.hclean.2.1

/-! ### 2.6 The extended cross-junction edge certificate and the `hedge0` bridge -/

/-- **`JuncEdgeExt C r w sR sL`: `JuncEdge` extended by the Law A edges.** Every `JuncEdge`
certificate (`base`), plus the junction laws for abstract flank extremes (`RExtAt` / `LExtAt`,
covering free and Law A flanks on either side, with or without a `1τ` / `12τ` inner half-credit),
plus the `M1` edges whose flank is a classical side or a Law A flank. `OuterCrossJunc` is not
modified. -/
inductive JuncEdgeExt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℤ → ℝ → ℝ → Prop
  /-- Every `OuterCrossJunc.JuncEdge` certificate. -/
  | base {w : ℤ} {sR sL : ℝ} (h : JuncEdge C r w sR sL) : JuncEdgeExt C r w sR sL
  /-- Two flank extremes, unmerged: `w = -335`. -/
  | extExt {n : ℕ} {A B sR sL : ℝ} {U V : Finset Plane}
      (hR : RExtAt C r n A U) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
      (hd : Disjoint U V)
      (hsR : A + intConc C r (n + 1) ≤ sR)
      (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 + B ≤ sL) :
      JuncEdgeExt C r (-335) sR sL
  /-- Left flank of `r'` with an inner half-credit `π/6 ≤ B / 2 + inner` and reserve `ρ`. -/
  | extTau {n : ℕ} {w : ℤ} {A B sR sL inner ρ : ℝ} {U V : Finset Plane}
      (hR : RExtAt C r n A U) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
      (hd : Disjoint U V)
      (hin : Real.pi / 6 ≤ B / 2 + inner)
      (hsR : A + intConc C r (n + 1) ≤ sR)
      (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 + B + inner - ρ ≤ sL)
      (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdgeExt C r w sR sL
  /-- Right flank of `r` with an inner half-credit `π/6 ≤ inner + A / 2` and reserve `ρ`. -/
  | tauExt {n : ℕ} {w : ℤ} {A B sR sL inner ρ : ℝ} {U V : Finset Plane}
      (hR : RExtAt C r n A U) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
      (hd : Disjoint U V)
      (hin : Real.pi / 6 ≤ inner + A / 2)
      (hsR : inner + A + intConc C r (n + 1) - ρ ≤ sR)
      (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 + B ≤ sL)
      (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdgeExt C r w sR sL
  /-- The successor `r'` is an `M1` corner whose left side (classical or Law A) consumes `e`. -/
  | sideM1 {k : M1Side} {cost : ℤ} {e sR sL : ℝ}
      (hcorner : M1Corner C (cycNext (numIntervals_pos C) r)) (hside : M1LeftSideExt C r k e)
      (hcred : ((cost + k.reserve : ℤ) : ℝ) * ddeg ≤ e + sL)
      (hR : e - (k.reserve : ℝ) * ddeg ≤ sR) : JuncEdgeExt C r (-cost) sR sL
  /-- `r` is an `M1` corner whose right side (classical or Law A) consumes `e`. -/
  | m1Side {k : M1Side} {cost : ℤ} {e sR sL : ℝ}
      (hcorner : M1Corner C r) (hside : M1RightSideExt C r k e)
      (hcred : ((cost + k.reserve : ℤ) : ℝ) * ddeg ≤ sR + e)
      (hL : e - (k.reserve : ℝ) * ddeg ≤ sL) : JuncEdgeExt C r (-cost) sR sL

namespace JuncEdgeExt

variable {w : ℤ} {sR sL : ℝ}

/-- **Soundness of every extended edge credit:** `-(w) * ddeg ≤ sR + sL`. -/
theorem hedge0 (h : JuncEdgeExt C r w sR sL) : -(w : ℝ) * ddeg ≤ sR + sL := by
  have hdd := ddeg_pos
  cases h with
  | base h => exact h.hedge0
  | extExt hR hL hd hsR hsL =>
    have h1 := lt_of_lt_of_le arccos_five_sixths_gt_335_ddeg (crossJunc_ext_ge hR hL hd).1
    push_cast
    linarith
  | extTau hR hL hd hin hsR hsL hw =>
    have h1 := (crossJunc_ext_ge hR hL hd).2.1
    linarith
  | tauExt hR hL hd hin hsR hsL hw =>
    have h1 := (crossJunc_ext_ge hR hL hd).2.2
    linarith
  | sideM1 hcorner hside hcred hR =>
    push_cast at hcred ⊢
    linarith
  | m1Side hcorner hside hcred hL =>
    push_cast at hcred ⊢
    linarith

/-- Larger exposed slacks keep the certificate. -/
theorem mono (h : JuncEdgeExt C r w sR sL) {sR' sL' : ℝ} (hR' : sR ≤ sR') (hL' : sL ≤ sL') :
    JuncEdgeExt C r w sR' sL' := by
  cases h with
  | base h => exact base (h.mono hR' hL')
  | extExt hR hL hd hsR hsL => exact extExt hR hL hd (le_trans hsR hR') (le_trans hsL hL')
  | extTau hR hL hd hin hsR hsL hw =>
    exact extTau hR hL hd hin (le_trans hsR hR') (le_trans hsL hL') hw
  | tauExt hR hL hd hin hsR hsL hw =>
    exact tauExt hR hL hd hin (le_trans hsR hR') (le_trans hsL hL') hw
  | sideM1 hcorner hside hcred hR =>
    exact sideM1 hcorner hside (by linarith) (le_trans hR hR')
  | m1Side hcorner hside hcred hL =>
    exact m1Side hcorner hside (by linarith) (le_trans hL hL')

/-- **`(R_free, LawA_L, em = 0)`:** `w = -335`. -/
theorem free_lawAL {n : ℕ} {u5 : Plane} (hR : RFreeAt C r n)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r n)
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5))
    (hsR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ≤ sL) :
    JuncEdgeExt C r (-335) sR sL :=
  extExt (rFreeAt_rExt hR) hL.lExt hd hsR hsL

/-- **`(LawA_R, L_free, em = 0)`:** `w = -335`. -/
theorem lawAR_free {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hL : LFreeAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hsR : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) :
    JuncEdgeExt C r (-335) sR sL :=
  extExt hR.rExt (lFreeAt_lExt hL) hd hsR hsL

/-- **`(LawA_R, LawA_L, em = 0)`:** `w = -335`. -/
theorem lawAR_lawAL {n : ℕ} {u5 v5 : Plane} (hR : Mid5LawAR C r n u5)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) v5)
    (hd : Disjoint ((apexUpper C r n).erase u5)
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase v5))
    (hsR : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 v5 ≤ sL) :
    JuncEdgeExt C r (-335) sR sL :=
  extExt hR.rExt hL.lExt hd hsR hsL

/-- **`(R_1tau, LawA_L, 0)`** at any admissible reserve `ρ` of the node `r`. -/
theorem r1tau_lawAL_of {k : ℕ} {u5 : Plane} {ρ : ℝ} (hτ : R1TauAt C r k)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r (k + 2))
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5))
    (hsR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) - ρ ≤
      sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ≤ sL)
    (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdgeExt C r w sR sL :=
  tauExt (inner := intConc C r k + intConc C r (k + 1)) (rFreeAt_rExt hτ.2) hL.lExt hd
    hτ.bounds.2 (by linarith) hsL hw

/-- **`(R_1tau, LawA_L, 0)` at `r1tau_cost = -265`:** reserve `335`. -/
theorem r1tau_lawAL {k : ℕ} {u5 : Plane} (hτ : R1TauAt C r k)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r (k + 2))
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5))
    (hsR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (335 : ℝ) * ddeg ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ≤ sL) :
    JuncEdgeExt C r (-265) sR sL :=
  r1tau_lawAL_of hτ hL hd hsR hsL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_1tau, LawA_L, 0)` at `r1tau_cost = -264`:** reserve `336`. -/
theorem r1tau_lawAL_264 {k : ℕ} {u5 : Plane} (hτ : R1TauAt C r k)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r (k + 2))
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5))
    (hsR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (336 : ℝ) * ddeg ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ≤ sL) :
    JuncEdgeExt C r (-264) sR sL :=
  r1tau_lawAL_of hτ hL hd hsR hsL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_2tau, LawA_L, 0)` at `r2tau_tri_cost = -277`:** reserve `323`. -/
theorem r2tau_lawAL {k : ℕ} {u5 : Plane} (hτ : H3OneTwoTauR C r k)
    (hL : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hd : Disjoint (apexUpper C r (k + 2))
      ((apexUpper C (cycNext (numIntervals_pos C) r) 0).erase u5))
    (hsR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (323 : ℝ) * ddeg ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ≤ sL) :
    JuncEdgeExt C r (-277) sR sL :=
  tauExt (inner := intConc C r k + intConc C r (k + 1)) (ρ := (323 : ℝ) * ddeg)
    (rFreeAt_rExt hτ.1) hL.lExt hd hτ.inner_half (by linarith) hsL
    (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(LawA_R, L_1tau, 0)`** at any admissible reserve `ρ` of the node `r'`. -/
theorem lawAR_l1tau_of {n : ℕ} {u5 : Plane} {ρ : ℝ} (hR : Mid5LawAR C r n u5)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hsR : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - ρ ≤ sL)
    (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdgeExt C r w sR sL :=
  extTau (inner := intConc C (cycNext (numIntervals_pos C) r) 2 +
    intConc C (cycNext (numIntervals_pos C) r) 3) hR.rExt (lFreeAt_lExt hτ.1) hd hτ.bounds.2
    hsR (by linarith) hw

/-- **`(LawA_R, L_1tau, 0)` at `l1tau_cost = -265`:** reserve `335`. -/
theorem lawAR_l1tau {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hsR : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (335 : ℝ) * ddeg ≤ sL) :
    JuncEdgeExt C r (-265) sR sL :=
  lawAR_l1tau_of hR hτ hd hsR hsL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(LawA_R, L_1tau, 0)` at `l1tau_cost = -264`:** reserve `336`. -/
theorem lawAR_l1tau_264 {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hsR : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (336 : ℝ) * ddeg ≤ sL) :
    JuncEdgeExt C r (-264) sR sL :=
  lawAR_l1tau_of hR hτ hd hsR hsL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(LawA_R, L_2tau, 0)` at `l2tau_tri_cost = -277`:** reserve `323`. -/
theorem lawAR_l2tau {n : ℕ} {u5 : Plane} (hR : Mid5LawAR C r n u5)
    (hτ : H3OneTwoTauL C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint ((apexUpper C r n).erase u5)
      (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hsR : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ sR)
    (hsL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (323 : ℝ) * ddeg ≤ sL) :
    JuncEdgeExt C r (-277) sR sL :=
  extTau (inner := intConc C (cycNext (numIntervals_pos C) r) 2 +
    intConc C (cycNext (numIntervals_pos C) r) 3) (ρ := (323 : ℝ) * ddeg) hR.rExt
    (lFreeAt_lExt hτ.1) hd hτ.inner_half hsR (by linarith)
    (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

end JuncEdgeExt

/-- **`M1_lo` (`W = 0`) with BOTH adjacent extended edge certificates**, sides classical or Law A
(`m1_brk_cost = -290` for a `free` / Law A side, `m1_1tau_cost = -210`). -/
theorem m1_lo_juncEdges_ext {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
      (∀ sR : ℝ, eL - (kL.reserve : ℝ) * ddeg ≤ sR →
        JuncEdgeExt C rL (-kL.creditLo) sR slL) ∧
      (∀ sL : ℝ, eR - (kR.reserve : ℝ) * ddeg ≤ sL →
        JuncEdgeExt C r (-kR.creditLo) slR sL) := by
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_lo_edge_credits_ext hr h hdm hsL hsR
  subst hr
  exact ⟨slL, slR, ⟨h1, h2, h3⟩, fun sR hsR' => JuncEdgeExt.sideM1 h hsL h4 hsR',
    fun sL hsL' => JuncEdgeExt.m1Side h hsR h5 hsL'⟩

/-- **`M1_hi` (`W = -170`) with BOTH adjacent extended edge certificates**
(`m1_brk_cost = -140` for a `free` / Law A side, `m1_1tau_cost = -60`). -/
theorem m1_hi_juncEdges_ext {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
      (∀ sR : ℝ, eL - (kL.reserve : ℝ) * ddeg ≤ sR →
        JuncEdgeExt C rL (-kL.creditHi) sR slL) ∧
      (∀ sL : ℝ, eR - (kR.reserve : ℝ) * ddeg ≤ sL →
        JuncEdgeExt C r (-kR.creditHi) slR sL) := by
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_hi_edge_credits_ext hr h hdm_lo hdm_hi hsL hsR
  subst hr
  exact ⟨slL, slR, ⟨h1, h2, h3⟩, fun sR hsR' => JuncEdgeExt.sideM1 h hsL h4 hsR',
    fun sL hsL' => JuncEdgeExt.m1Side h hsR h5 hsL'⟩

end LawA

/-- **Law A `hedge0` bridge (`hedge0_of_outerBoundary_lawA`).** If every junction of `C` carries a
`JuncEdgeExt` certificate (a `JuncEdge` certificate or a Law A edge), the edge hypothesis
`hedge0` of `OuterV6Classes.exists_outerAssignment_of_flankBins` holds. -/
theorem hedge0_of_outerBoundary_lawA {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (w_e_orig : Fin (numIntervals C) → ℤ) (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hedge : ∀ r, JuncEdgeExt C r (w_e_orig r) (slR₀ r)
      (slL₀ (cycNext (numIntervals_pos C) r))) :
    ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r) :=
  fun r => (hedge r).hedge0

/-- **`exists_outerAssignment_of_lawA`:** `OuterCrossJunc.exists_outerAssignment_of_v6FlankBins`
with `JuncEdgeExt` junction certificates — zone certificates (e.g. `mid5_zoneCert_*`), `hiT`
excesses, bin covers and extended junction certificates give an `OuterAssignment` with the given
nodes and the flank-bin deducted edge credits; no `hedge0` hypothesis remains. -/
theorem exists_outerAssignment_of_lawA {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig Δ : Fin (numIntervals C) → ℤ)
    (bins : Fin (numIntervals C) → List (ℤ × ℤ))
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hW_eq : ∀ r, W_node (I r) = W_lo r - Δ r)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hcov : ∀ r, RealBinsCover (Δ r) (bins r))
    (hzone : ∀ r, ZoneCert C r (W_lo r) (slL₀ r) (slR₀ r))
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hedge : ∀ r, JuncEdgeExt C r (w_e_orig r) (slR₀ r)
      (slL₀ (cycNext (numIntervals_pos C) r))) :
    ∃ (bLo bHi : Fin (numIntervals C) → ℤ) (A : OuterAssignment M C),
      (∀ r, (bLo r, bHi r) ∈ bins r) ∧
      (∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r)) ∧
      A.I = I ∧ A.emSeq = emSeq ∧ A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧
      A.W_node = W_node ∧
      ∀ r, A.w_e r =
        min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext (numIntervals_pos C) r)) :=
  exists_outerAssignment_of_flankBins C I emSeq rightAnc leftAnc W_node W_lo w_e_orig Δ bins
    slL₀ slR₀ hI_lt hE_lt hR_lt hW_lo hW_hi hW_eq (fun r => (hzone r).hL0)
    (fun r => (hzone r).hR0) hΔ hcov (fun r => (hzone r).hzone) hhiT
    (hedge0_of_outerBoundary_lawA C w_e_orig slL₀ slR₀ hedge)

/-! ## Section 3: Degree-6 fifth neighbor — hexagon forcing (Part 3) -/

/-- `k`-th site of the unit hexagon around `v` starting in direction `β`. -/
private noncomputable def laSite (v : Plane) (β : ℝ) (k : ℕ) : Plane :=
  v + uVec (β + (k : ℝ) * (Real.pi / 3))

private lemma laSite_ne (v : Plane) (β : ℝ) {i j : ℕ} (hij : i < j) (hj : j < 6) :
    laSite v β i ≠ laSite v β j := by
  have hpi := Real.pi_pos
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h2 : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  refine la_add_uVec_ne v ?_ ?_
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) hpi.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 - ((j : ℝ) - i)) hpi.le]

private lemma laSite_adj (v : Plane) (β : ℝ) (i : ℕ) :
    dist (laSite v β i) (laSite v β (i + 1)) = 1 :=
  dist_add_uVec_eq_one v (by push_cast; ring)

private lemma la_hexSite_uVec (v : Plane) (β : ℝ) (k : Fin 6) :
    hexSite v (uVec β) k = laSite v β k.1 := by
  ext i; fin_cases i
  · simp [hexSite, laSite, rotFromX, uVec, Real.cos_add]
  · simp [hexSite, laSite, rotFromX, uVec, Real.sin_add]

/-- Unit rhombus: `uVec (y - π/3) + uVec (y + π/3) = uVec y`. -/
private lemma la_uVec_rhombus (y : ℝ) :
    uVec (y - Real.pi / 3) + uVec (y + Real.pi / 3) = uVec y := by
  ext i; fin_cases i
  · simp [uVec, Real.cos_add, Real.cos_sub]; ring
  · simp [uVec, Real.sin_add, Real.sin_sub]; ring

private lemma la_uVec_sub_two_pi (x : ℝ) : uVec (x - 2 * Real.pi) = uVec x := by
  have h := uVec_add_two_pi (x - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

section Hex

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Hexagon forcing in successor form (corner `c = m + 1`). -/
theorem m5i_hex_forcing_succ {m : ℕ} {u5 : Plane}
    (htriL : isTriEdge M.X C (intVert C r m)) (htriR : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbs : unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1), u5})
    (hne : u5 ≠ ivP C r m ∧ u5 ≠ ivP C r (m + 2) ∧ u5 ≠ ivQ C r m ∧ u5 ≠ ivQ C r (m + 1))
    (hdeg6 : (unitNbs M.X u5).card = 6) :
    (dist u5 (ivQ C r m) = 1 ∧ dist u5 (ivQ C r (m + 1)) = 1) ∧
    (mid5GapL C r (m + 1) u5 = 0 ∧ mid5GapR C r (m + 1) u5 = 0 ∧
      intConc C r m = Real.pi / 3) ∧
    ∃ wL wR wTop : Plane,
      (wL ≠ wR ∧ wL ≠ wTop ∧ wR ≠ wTop) ∧
      (wL ≠ ivP C r (m + 1) ∧ wL ≠ ivQ C r m ∧ wL ≠ ivQ C r (m + 1)) ∧
      (wR ≠ ivP C r (m + 1) ∧ wR ≠ ivQ C r m ∧ wR ≠ ivQ C r (m + 1)) ∧
      (wTop ≠ ivP C r (m + 1) ∧ wTop ≠ ivQ C r m ∧ wTop ≠ ivQ C r (m + 1)) ∧
      unitNbs M.X u5 = {ivP C r (m + 1), ivQ C r m, ivQ C r (m + 1), wL, wR, wTop} ∧
      dist wL (ivQ C r m) = 1 ∧ dist wR (ivQ C r (m + 1)) = 1 ∧
      dist wTop wL = 1 ∧ dist wTop wR = 1 := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨hneL, hneR, hneqL, hneqR⟩ := hne
  have hu5nb : u5 ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [hnbs]; simp
  have hdpu : dist (ivP C r (m + 1)) u5 = 1 := (Finset.mem_filter.mp hu5nb).2
  have hsec := corner_nb_sector C (deg3Idx C r) m hu5nb hneL hneR
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = cornerAngle C (deg3Idx C r) m u5 := ⟨_, rfl⟩
  have hu5rep : u5 = ivP C r (m + 1) + uVec γ := by rw [hγ]; exact hsec.1
  have hγlo : walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 ≤ γ := by
    rw [hγ]; exact hsec.2.2.2.1 htriR hneqR
  have hγhi : γ ≤ walkAngle C (deg3Idx C r) m + Real.pi / 3 := by
    rw [hγ]; exact hsec.2.2.2.2 htriL hneqL
  have hcc := intConc_eq_walkAngle_sub C r m
  have hc_le := intConc_le_two_pi_div_three C r m
  have heL : ivP C r (m + 1) - ivP C r m = uVec (walkAngle C (deg3Idx C r) m) :=
    edge_uVec_eq C (deg3Idx C r) m
  have heR : ivP C r (m + 2) - ivP C r (m + 1) = uVec (walkAngle C (deg3Idx C r) (m + 1)) :=
    edge_uVec_eq C (deg3Idx C r) (m + 1)
  have hqL : ivQ C r m = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) := qInt_eq_add_uVec_right heL
  have hqR : ivQ C r (m + 1) = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) := qInt_eq_add_uVec_left heR
  have hpR : ivP C r (m + 2) = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1)) :=
    sub_eq_iff_eq_add'.mp heR
  have hpL : ivP C r m = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) m + Real.pi) := by
    rw [uVec_shift_pi, ← heL]; abel
  -- (1) `u5` is adjacent to both apexes
  have hupL : 1 < dist u5 (ivP C r m) := by
    have h := (one_lt_dist_add_uVec (ivP C r (m + 1)) (x := γ)
      (y := walkAngle C (deg3Idx C r) m + Real.pi) (by linarith) (by linarith)).1
    rw [← hu5rep, ← hpL] at h
    exact h
  have hupR : 1 < dist u5 (ivP C r (m + 2)) := by
    have h := (one_lt_dist_add_uVec (ivP C r (m + 1)) (x := walkAngle C (deg3Idx C r) (m + 1))
      (y := γ) (by linarith) (by linarith)).1
    rw [← hu5rep, ← hpR, dist_comm] at h
    exact h
  have hp_nb : ivP C r (m + 1) ∈ unitNbs M.X u5 :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hdpu⟩
  have hsub : unitNbs M.X (ivP C r (m + 1)) ⊆
      ({u5, ivP C r m, ivQ C r m, ivQ C r (m + 1), ivP C r (m + 2)} : Finset Plane) := by
    rw [hnbs]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto
  obtain ⟨hadjL, hadjR⟩ :=
    mid5_deg6_forces_adjLR M.hX hp_nb hsub (ne_of_gt hupL) (ne_of_gt hupR) hdeg6
  -- (2) both gaps vanish
  have hγL : γ = walkAngle C (deg3Idx C r) m + Real.pi / 3 := by
    by_contra hne'
    have hlt : γ < walkAngle C (deg3Idx C r) m + Real.pi / 3 := lt_of_le_of_ne hγhi hne'
    have h := (one_lt_dist_add_uVec (ivP C r (m + 1)) (x := γ)
      (y := walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) (by linarith) (by linarith)).1
    rw [← hu5rep, ← hqL] at h
    linarith
  have hγR : γ = walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 := by
    by_contra hne'
    have hlt : walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 < γ :=
      lt_of_le_of_ne hγlo (Ne.symm hne')
    have h := (one_lt_dist_add_uVec (ivP C r (m + 1))
      (x := walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) (y := γ) (by linarith)
      (by linarith)).1
    rw [← hu5rep, ← hqR, dist_comm] at h
    linarith
  -- (3) the hexagon around `u5`
  have hp_rep : ivP C r (m + 1) = u5 + uVec (γ + Real.pi) := by
    have h1 : u5 + -uVec γ = ivP C r (m + 1) := by
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add]; exact hu5rep
    rw [uVec_shift_pi]; exact h1.symm
  have he0 : ivP C r (m + 1) - u5 = uVec (γ + Real.pi) := by rw [hp_rep]; abel
  have hhex := deg_six_forces_hexagon (v := u5) hdeg6 hp_nb
    (fun w hw => by rw [dist_comm]; exact (Finset.mem_filter.mp hw).2)
    (fun x hx y hy hxy => M.hX (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
  have hsite : ∀ k, k < 6 → laSite u5 (γ + Real.pi) k ∈ unitNbs M.X u5 := fun k hk => by
    have h := hhex ⟨k, hk⟩
    rw [he0, la_hexSite_uVec] at h
    exact h
  have hs0 : ivP C r (m + 1) = laSite u5 (γ + Real.pi) 0 := by
    rw [hp_rep]
    show u5 + uVec (γ + Real.pi) = u5 + uVec (γ + Real.pi + ((0 : ℕ) : ℝ) * (Real.pi / 3))
    rw [Nat.cast_zero, zero_mul, add_zero]
  have hs1 : ivQ C r (m + 1) = laSite u5 (γ + Real.pi) 1 := by
    have hr := la_uVec_rhombus (γ + Real.pi + ((1 : ℕ) : ℝ) * (Real.pi / 3))
    have ha : γ + Real.pi + ((1 : ℕ) : ℝ) * (Real.pi / 3) - Real.pi / 3 = γ + Real.pi := by
      push_cast; ring
    have hb : γ + Real.pi + ((1 : ℕ) : ℝ) * (Real.pi / 3) + Real.pi / 3 =
        (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) + 2 * Real.pi := by
      push_cast; linarith
    rw [ha, hb, uVec_add_two_pi] at hr
    rw [hqR, hp_rep, add_assoc u5, hr]
    rfl
  have hs5 : ivQ C r m = laSite u5 (γ + Real.pi) 5 := by
    have hr := la_uVec_rhombus (γ + 2 * Real.pi / 3)
    have ha : γ + 2 * Real.pi / 3 - Real.pi / 3 =
        walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 := by linarith
    have hb : γ + 2 * Real.pi / 3 + Real.pi / 3 = γ + Real.pi := by ring
    have hc' : γ + 2 * Real.pi / 3 =
        (γ + Real.pi + ((5 : ℕ) : ℝ) * (Real.pi / 3)) - 2 * Real.pi := by push_cast; ring
    rw [ha, hb] at hr
    rw [hqL, hp_rep, add_assoc u5, add_comm (uVec (γ + Real.pi)), hr, hc', la_uVec_sub_two_pi]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Plane, s = laSite u5 (γ + Real.pi) := ⟨_, rfl⟩
  have hmem : ∀ k, k < 6 → s k ∈ unitNbs M.X u5 := by rw [hs]; exact hsite
  have hsne : ∀ i j, i < j → j < 6 → s i ≠ s j := by
    rw [hs]; exact fun i j hij hj => laSite_ne u5 _ hij hj
  have hadj : ∀ i, dist (s i) (s (i + 1)) = 1 := by
    rw [hs]; exact fun i => laSite_adj u5 _ i
  rw [← hs] at hs0 hs1 hs5
  refine ⟨⟨hadjL, hadjR⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mid5GapL_succ, ← hγ]; linarith
  · rw [mid5GapR_succ, ← hγ]; linarith
  · linarith
  rw [hs5, hs1, hs0]
  refine ⟨s 4, s 2, s 3,
    ⟨(hsne 2 4 (by omega) (by omega)).symm, (hsne 3 4 (by omega) (by omega)).symm,
      hsne 2 3 (by omega) (by omega)⟩,
    ⟨(hsne 0 4 (by omega) (by omega)).symm, hsne 4 5 (by omega) (by omega),
      (hsne 1 4 (by omega) (by omega)).symm⟩,
    ⟨(hsne 0 2 (by omega) (by omega)).symm, hsne 2 5 (by omega) (by omega),
      (hsne 1 2 (by omega) (by omega)).symm⟩,
    ⟨(hsne 0 3 (by omega) (by omega)).symm, hsne 3 5 (by omega) (by omega),
      (hsne 1 3 (by omega) (by omega)).symm⟩,
    ?_, hadj 4, ?_, hadj 3, ?_⟩
  · have himg : (Finset.range 6).image s = {s 0, s 5, s 1, s 4, s 2, s 3} := by
      ext w
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨5, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
    have hinj : Set.InjOn s (Finset.range 6 : Set ℕ) := by
      intro i hi j hj hij
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact hsne i j h (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij
      · exact hsne j i h (Finset.mem_range.mp (Finset.mem_coe.mp hi)) hij.symm
    have hcard : ((Finset.range 6).image s).card = 6 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsubI : (Finset.range 6).image s ⊆ unitNbs M.X u5 := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      exact hmem k (Finset.mem_range.mp hk)
    have heq : (Finset.range 6).image s = unitNbs M.X u5 :=
      Finset.eq_of_subset_of_card_le hsubI (by rw [hdeg6, hcard])
    rw [← heq, himg]
  · rw [dist_comm]; exact hadj 1
  · rw [dist_comm]; exact hadj 2

/-- **`m5i_deg_u5_six_hex_forcing`: a degree-6 fifth neighbor forces the hexagon.** At a `mid5`
corner `p_c` (`1 ≤ c < D`, both incident edges triangular) with neighbor set
`{p_{c-1}, p_{c+1}, q_{c-1}, q_c, u5}`: if `u5` has degree `6` then
1. `u5` is adjacent to both apexes `q_{c-1}` and `q_c`;
2. both gaps vanish, i.e. `intConc C r (c - 1) = π/3` exactly;
3. the neighborhood of `u5` is the regular hexagon `{p_c, q_{c-1}, q_c, wL, wR, wTop}` with
   three further pairwise distinct vertices `wL ~ q_{c-1}`, `wR ~ q_c`, `wTop ~ wL, wR`. -/
theorem m5i_deg_u5_six_hex_forcing {c : ℕ} {u5 : Plane} (hc1 : 1 ≤ c)
    (_hcD : c < intLen C r) (_hT : intTEff C r ≤ 5 * Real.pi / 6)
    (htriL : isTriEdge M.X C (intVert C r (c - 1))) (htriR : isTriEdge M.X C (intVert C r c))
    (hnbs : unitNbs M.X (ivP C r c) =
      {ivP C r (c - 1), ivP C r (c + 1), ivQ C r (c - 1), ivQ C r c, u5})
    (hne : u5 ≠ ivP C r (c - 1) ∧ u5 ≠ ivP C r (c + 1) ∧ u5 ≠ ivQ C r (c - 1) ∧
      u5 ≠ ivQ C r c)
    (hdeg6 : (unitNbs M.X u5).card = 6) :
    (dist u5 (ivQ C r (c - 1)) = 1 ∧ dist u5 (ivQ C r c) = 1) ∧
    (mid5GapL C r c u5 = 0 ∧ mid5GapR C r c u5 = 0 ∧ intConc C r (c - 1) = Real.pi / 3) ∧
    ∃ wL wR wTop : Plane,
      (wL ≠ wR ∧ wL ≠ wTop ∧ wR ≠ wTop) ∧
      (wL ≠ ivP C r c ∧ wL ≠ ivQ C r (c - 1) ∧ wL ≠ ivQ C r c) ∧
      (wR ≠ ivP C r c ∧ wR ≠ ivQ C r (c - 1) ∧ wR ≠ ivQ C r c) ∧
      (wTop ≠ ivP C r c ∧ wTop ≠ ivQ C r (c - 1) ∧ wTop ≠ ivQ C r c) ∧
      unitNbs M.X u5 = {ivP C r c, ivQ C r (c - 1), ivQ C r c, wL, wR, wTop} ∧
      dist wL (ivQ C r (c - 1)) = 1 ∧ dist wR (ivQ C r c) = 1 ∧
      dist wTop wL = 1 ∧ dist wTop wR = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htriL hnbs hne ⊢
  exact m5i_hex_forcing_succ htriL htriR hnbs hne hdeg6

end Hex

/-! ## Axiom audit -/

#print axioms uVec_walkAngle_shift
#print axioms uVec_walkAngle_add_intLen
#print axioms mid5GapL_succ
#print axioms mid5GapR_succ
#print axioms intConc_eq_gaps_succ
#print axioms mid5_corner_sector_succ
#print axioms mid5GapL_nonneg
#print axioms mid5GapR_nonneg
#print axioms intConc_eq_pi_div_three_add_gaps
#print axioms Mid5Corner.gapL_nonneg
#print axioms Mid5Corner.gapR_nonneg
#print axioms Mid5Corner.conc_eq
#print axioms lawAL_sector
#print axioms lawAR_sector
#print axioms lawAL_left_extreme
#print axioms lawAR_right_extreme
#print axioms Mid5LawAL.corner
#print axioms Mid5LawAR.corner
#print axioms mid5LawAL_left_extreme
#print axioms mid5LawAR_right_extreme
#print axioms rFreeAt_rExt
#print axioms lFreeAt_lExt
#print axioms Mid5LawAR.rExt
#print axioms Mid5LawAL.lExt
#print axioms triJunction_of_ext
#print axioms crossJunc_ext_ge
#print axioms crossJunc_lawAL_ge
#print axioms crossJunc_lawAL_gt_335
#print axioms crossJunc_r1tau_lawAL_ge
#print axioms crossJunc_r2tau_lawAL_ge
#print axioms crossJunc_lawAR_ge
#print axioms crossJunc_lawAR_gt_335
#print axioms crossJunc_lawAR_l1tau_ge
#print axioms crossJunc_lawAR_l2tau_ge
#print axioms crossJunc_lawAR_lawAL_ge
#print axioms crossJunc_lawAR_lawAL_gt_335
#print axioms m1_left_ext_bounds
#print axioms m1_right_ext_bounds
#print axioms m1LeftSide_sideBound
#print axioms m1RightSide_sideBound
#print axioms m1_left_ext_sideBound
#print axioms m1_right_ext_sideBound
#print axioms m1_lo_edge_credits_of_bounds
#print axioms m1_hi_edge_credits_of_bounds
#print axioms M1LeftSideExt.sideBound
#print axioms M1RightSideExt.sideBound
#print axioms m1_lo_edge_credits_ext
#print axioms m1_hi_edge_credits_ext
#print axioms m1_right_lawAL_credits
#print axioms m1_left_lawAR_credits
#print axioms m1_lawAR_lawAL_credits
#print axioms mid5_turn_add_windows_le
#print axioms mid5_zoneCert_one_one
#print axioms mid5_zoneCert_one_many
#print axioms mid5_zoneCert_many_one
#print axioms mid5_zoneCert_many_many
#print axioms Mid5LawAL.triFirst
#print axioms Mid5LawAR.triLast
#print axioms JuncEdgeExt.hedge0
#print axioms JuncEdgeExt.mono
#print axioms JuncEdgeExt.free_lawAL
#print axioms JuncEdgeExt.lawAR_free
#print axioms JuncEdgeExt.lawAR_lawAL
#print axioms JuncEdgeExt.r1tau_lawAL_of
#print axioms JuncEdgeExt.r1tau_lawAL
#print axioms JuncEdgeExt.r1tau_lawAL_264
#print axioms JuncEdgeExt.r2tau_lawAL
#print axioms JuncEdgeExt.lawAR_l1tau_of
#print axioms JuncEdgeExt.lawAR_l1tau
#print axioms JuncEdgeExt.lawAR_l1tau_264
#print axioms JuncEdgeExt.lawAR_l2tau
#print axioms m1_lo_juncEdges_ext
#print axioms m1_hi_juncEdges_ext
#print axioms hedge0_of_outerBoundary_lawA
#print axioms exists_outerAssignment_of_lawA
#print axioms m5i_hex_forcing_succ
#print axioms m5i_deg_u5_six_hex_forcing

end Erdos1066.Lower19_72.OuterLawA
