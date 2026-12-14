module

public import Erdos1066.Lower5_19_Intervals
public import Erdos1066.Lower5_19_PolygonalJordan

@[expose] public section

/-!
# Certified Fixed-Point Interval Arithmetic & Branch-and-Bound Engine for `g(n) ≥ ⌈19n / 72⌉`

Builds read-only on `Erdos1066.Lower5_19_Intervals` (`ivS = 10^6`, `Iv`, `IvPt`, `ivCosSin`,
`ptDistSq`, `ivPi`, `ivSq3`), adding the exact executable interval primitives and generic
pure-kernel branch-and-bound engine needed for the `19/72` positive-slack geometric bounds:

1. **Interval Square Root (`ivSqrt`)** via `Nat.sqrt` (`memIv_sqrt`, 1-ULP accurate).
2. **Interval Division by Positive Interval (`ivDivIvPos`)** (`memIv_divIvPos`).
3. **Shared Unit-Neighbor Intersection (`ivSharedT`)**: given two unit-circle centers `qa, qb`
   enclosing real points at distance `∈ (0, 2]`, encloses their unique left-hand common unit
   neighbor `t` (`dist t qa = 1`, `dist t qb = 1`, `0 ≤ cross2 (qb - qa) (t - qa)`).
4. **Certified Degree-to-Radian & `arccos(5/6)` Bounds**:
   - `arccos_five_sixths_gt_deg`: `33.55 * (π / 180) < Real.arccos (5 / 6)`
   - `arccos_five_sixths_lt_deg`: `Real.arccos (5 / 6) < 33.57 * (π / 180)`
   - Immediate corollaries for `free + free` (`33.0°`), `mnti_hi` (`25.9°`), `clean_h1_1tau`
     (`26.5°`), and `ch2A_d2b` (`7.1°`).
5. **Generic Pure-Kernel Branch-and-Bound Verifier (`BBTree`, `checkBBTree`, `bbTree_contradiction`)**:
   - Binary midpoint-bisection tree (`split dim left right`, `leaf reason`), verified in Lean 4's
     pure kernel (`by rfl`, zero `native_decide`, zero `sorry`, standard axioms only).
-/

namespace Erdos1066.Lower19_72.IntervalKernel

open Erdos1066
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.Intervals

/-! ## Section 1: Basic Constants, `ivSqrt`, and `ivDivIvPos` -/

/-- Exact integer scaled constant `k / ivS`. -/
abbrev ivConst (k : Int) : Iv := (k, k)

/-- Exact zero interval `[0, 0]`. -/
abbrev ivZero : Iv := (0, 0)

/-- Exact one interval `[1, 1]`. -/
abbrev ivOne : Iv := (ivS, ivS)

lemma memIv_zero : memIv ivZero 0 := by
  constructor <;> simp

lemma memIv_one : memIv ivOne 1 := by
  constructor <;> simp

lemma memIv_const_int (n : Int) : memIv (n * ivS, n * ivS) (n : ℝ) := by
  have hS := ivS_pos
  constructor <;>
    (simp only [Int.cast_mul]; rw [mul_div_cancel_right₀ _ (ne_of_gt hS)])

lemma memIv_const_rat (p q : Int) (hq : 0 < q) :
    memIv (divFloor (p * ivS) q, divCeil (p * ivS) q) ((p : ℝ) / (q : ℝ)) := by
  have hS := ivS_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · have h1 := divFloor_le (p * ivS) q hq
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h3 : ((p * ivS : Int) : ℝ) / (q : ℝ) / (ivS : ℝ) = (p : ℝ) / (q : ℝ) := by
      push_cast; field_simp [ne_of_gt hS, ne_of_gt hqR]
    linarith
  · have h1 := le_divCeil (p * ivS) q hq
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h3 : ((p * ivS : Int) : ℝ) / (q : ℝ) / (ivS : ℝ) = (p : ℝ) / (q : ℝ) := by
      push_cast; field_simp [ne_of_gt hS, ne_of_gt hqR]
    linarith

lemma ivS_toNat_eq : ivS.toNat = 1000000 := rfl

/-- Outward-rounded 1-ULP square root enclosure on `[0, ∞)` via `Nat.sqrt`. -/
def ivSqrt (a : Iv) : Iv :=
  let sNat : Nat := 1000000
  let loNat : Nat := if a.1 ≤ 0 then 0 else a.1.toNat
  let hiNat : Nat := if a.2 ≤ 0 then 0 else a.2.toNat
  let lo : Int := (Nat.sqrt (loNat * sNat) : Int)
  let m : Nat := hiNat * sNat
  let r : Nat := Nat.sqrt m
  let hi : Int := if r * r == m then (r : Int) else (r + 1 : Int)
  (lo, hi)

lemma memIv_sqrt {a : Iv} {x : ℝ} (hx0 : 0 ≤ x) (hx : memIv a x) :
    memIv (ivSqrt a) (Real.sqrt x) := by
  have hS := ivS_pos
  have hS_eq : (ivS : ℝ) = (1000000 : ℕ) := by norm_num [ivS]
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  constructor
  · dsimp only [ivSqrt]
    split_ifs with hle
    · simp only [Nat.zero_mul, Nat.sqrt_zero, Int.ofNat_zero, Int.cast_zero, zero_div]
      exact Real.sqrt_nonneg x
    · push Not at hle
      set r := Nat.sqrt (a.1.toNat * 1000000)
      have hr_sq : r * r ≤ a.1.toNat * 1000000 := Nat.sqrt_le (a.1.toNat * 1000000)
      have ha1_eq : (a.1.toNat : Int) = a.1 := Int.toNat_of_nonneg (le_of_lt hle)
      have hr_sqR : ((r : ℝ) / (ivS : ℝ)) ^ 2 ≤ (a.1 : ℝ) / (ivS : ℝ) := by
        have h1 : (r : ℝ) ^ 2 ≤ (a.1.toNat : ℝ) * (1000000 : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hr_sq
          push_cast at this
          linarith
        have ha1R : (a.1.toNat : ℝ) = (a.1 : ℝ) := by exact_mod_cast ha1_eq
        rw [ha1R] at h1
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
        have hS_num : (ivS : ℝ) = 1000000 := by norm_num [ivS]
        have h2 : (a.1 : ℝ) / (ivS : ℝ) * (ivS : ℝ) ^ 2 = (a.1 : ℝ) * 1000000 := by
          field_simp [ne_of_gt hS]; rw [hS_num]
        linarith
      have hle_sq : ((r : ℝ) / (ivS : ℝ)) ^ 2 ≤ Real.sqrt x ^ 2 := by
        rw [hsqx]; exact le_trans hr_sqR hx.1
      have hnn1 : 0 ≤ (r : ℝ) / (ivS : ℝ) := by positivity
      have hnn2 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hleR : (r : ℝ) / (ivS : ℝ) ≤ Real.sqrt x := by nlinarith
      simpa using hleR
  · dsimp only [ivSqrt]
    have ha2_nn : 0 ≤ a.2 := by
      have : (0 : ℝ) ≤ (a.2 : ℝ) / (ivS : ℝ) := le_trans hx0 hx.2
      have : (0 : ℝ) ≤ (a.2 : ℝ) := by
        by_contra hlt; push Not at hlt
        have := div_neg_of_neg_of_pos hlt hS
        linarith
      exact_mod_cast this
    have hhi_eq : (if a.2 ≤ 0 then 0 else a.2.toNat) = a.2.toNat := by
      split_ifs with h0
      · have ha20 : a.2 = 0 := le_antisymm h0 ha2_nn
        simp [ha20]
      · rfl
    simp only [hhi_eq]
    set m := a.2.toNat * 1000000
    set r := Nat.sqrt m
    have ha2_cast : (a.2.toNat : Int) = a.2 := Int.toNat_of_nonneg ha2_nn
    have ha2R : (a.2.toNat : ℝ) = (a.2 : ℝ) := by exact_mod_cast ha2_cast
    have hx_le_m : (Real.sqrt x * (ivS : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have hS_num : (ivS : ℝ) = 1000000 := by norm_num [ivS]
      have h1 : x * (ivS : ℝ) ≤ (a.2 : ℝ) := (le_div_iff₀ hS).mp hx.2
      have h2 : (Real.sqrt x * (ivS : ℝ)) ^ 2 = x * (ivS : ℝ) * 1000000 := by
        calc (Real.sqrt x * (ivS : ℝ)) ^ 2 = Real.sqrt x ^ 2 * ((ivS : ℝ) * (ivS : ℝ)) := by ring
          _ = x * (ivS : ℝ) * 1000000 := by rw [hsqx, hS_num]; ring
      have hmR : (m : ℝ) = (a.2 : ℝ) * 1000000 := by
        dsimp only [m]; push_cast; rw [ha2R]
      linarith
    have hnn_lhs : 0 ≤ Real.sqrt x * (ivS : ℝ) := mul_nonneg (Real.sqrt_nonneg x) (le_of_lt hS)
    split_ifs with heq
    · have hrm : r * r = m := beq_iff_eq.mp heq
      have hrmR : (m : ℝ) = (r : ℝ) ^ 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hrm.symm
        push_cast at this; linarith
      have hle : Real.sqrt x * (ivS : ℝ) ≤ (r : ℝ) := by
        have hnn_r : (0 : ℝ) ≤ (r : ℝ) := by positivity
        nlinarith
      exact (le_div_iff₀ hS).mpr (by exact_mod_cast hle)
    · have hlt : m < (r + 1) * (r + 1) := Nat.lt_succ_sqrt m
      have hltR : (m : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have := (Nat.cast_lt (α := ℝ)).mpr hlt
        push_cast at this ⊢; linarith
      have hle : Real.sqrt x * (ivS : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
        have hnn_r : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hcast : (((r + 1 : Nat) : Int) : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [le_div_iff₀ hS]
      simpa [hcast] using hle

/-- Outward-rounded interval division `a / b` valid whenever `0 < b.1`. -/
def ivDivIvPos (a b : Iv) : Iv :=
  let lo := min (divFloor (a.1 * ivS) b.1) (divFloor (a.1 * ivS) b.2)
  let hi := max (divCeil (a.2 * ivS) b.1) (divCeil (a.2 * ivS) b.2)
  (lo, hi)

lemma memIv_divIvPos {a b : Iv} {x y : ℝ}
    (hx : memIv a x) (hy : memIv b y) (hb : 0 < b.1) :
    memIv (ivDivIvPos a b) (x / y) := by
  have hS := ivS_pos
  have hb1R : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hb1R hS) hy.1
  have hb12 : b.1 ≤ b.2 := by
    have : (b.1 : ℝ) / (ivS : ℝ) ≤ (b.2 : ℝ) / (ivS : ℝ) := le_trans hy.1 hy.2
    have : (b.1 : ℝ) ≤ (b.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hb2 : 0 < b.2 := lt_of_lt_of_le hb hb12
  have hb2R : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb2
  have hy1 : (b.1 : ℝ) ≤ y * (ivS : ℝ) := (div_le_iff₀ hS).mp hy.1
  have hy2 : y * (ivS : ℝ) ≤ (b.2 : ℝ) := (le_div_iff₀ hS).mp hy.2
  have hx1 : (a.1 : ℝ) ≤ x * (ivS : ℝ) := (div_le_iff₀ hS).mp hx.1
  have hx2 : x * (ivS : ℝ) ≤ (a.2 : ℝ) := (le_div_iff₀ hS).mp hx.2
  constructor
  · dsimp only [ivDivIvPos]
    have hfl1 := divFloor_le (a.1 * ivS) b.1 hb
    have hfl2 := divFloor_le (a.1 * ivS) b.2 hb2
    have hmin_le : ((min (divFloor (a.1 * ivS) b.1) (divFloor (a.1 * ivS) b.2) : Int) : ℝ) / (ivS : ℝ) ≤
        min ((a.1 : ℝ) / (b.1 : ℝ)) ((a.1 : ℝ) / (b.2 : ℝ)) := by
      rw [Int.cast_min, ← min_div_div_right (le_of_lt hS)]
      refine min_le_min ?_ ?_
      · have h1 := div_le_div_of_nonneg_right hfl1 (le_of_lt hS)
        have h2 : ((a.1 * ivS : Int) : ℝ) / (b.1 : ℝ) / (ivS : ℝ) = (a.1 : ℝ) / (b.1 : ℝ) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hb1R]
        linarith
      · have h1 := div_le_div_of_nonneg_right hfl2 (le_of_lt hS)
        have h2 : ((a.1 * ivS : Int) : ℝ) / (b.2 : ℝ) / (ivS : ℝ) = (a.1 : ℝ) / (b.2 : ℝ) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hb2R]
        linarith
    have hxy : min ((a.1 : ℝ) / (b.1 : ℝ)) ((a.1 : ℝ) / (b.2 : ℝ)) ≤ x / y := by
      have hstep : (a.1 : ℝ) / (y * (ivS : ℝ)) ≤ x / y := by
        rw [div_le_div_iff₀ (mul_pos hy_pos hS) hy_pos]
        nlinarith
      by_cases ha1 : (0 : ℝ) ≤ (a.1 : ℝ)
      · have : (a.1 : ℝ) / (b.2 : ℝ) ≤ (a.1 : ℝ) / (y * (ivS : ℝ)) := by
          rw [div_le_div_iff₀ hb2R (mul_pos hy_pos hS)]
          nlinarith
        exact le_trans (min_le_right _ _) (le_trans this hstep)
      · have : (a.1 : ℝ) / (b.1 : ℝ) ≤ (a.1 : ℝ) / (y * (ivS : ℝ)) := by
          rw [div_le_div_iff₀ hb1R (mul_pos hy_pos hS)]
          nlinarith
        exact le_trans (min_le_left _ _) (le_trans this hstep)
    exact le_trans hmin_le hxy
  · dsimp only [ivDivIvPos]
    have hcl1 := le_divCeil (a.2 * ivS) b.1 hb
    have hcl2 := le_divCeil (a.2 * ivS) b.2 hb2
    have hle_max : max ((a.2 : ℝ) / (b.1 : ℝ)) ((a.2 : ℝ) / (b.2 : ℝ)) ≤
        ((max (divCeil (a.2 * ivS) b.1) (divCeil (a.2 * ivS) b.2) : Int) : ℝ) / (ivS : ℝ) := by
      rw [Int.cast_max, ← max_div_div_right (le_of_lt hS)]
      refine max_le_max ?_ ?_
      · have h1 := div_le_div_of_nonneg_right hcl1 (le_of_lt hS)
        have h2 : ((a.2 * ivS : Int) : ℝ) / (b.1 : ℝ) / (ivS : ℝ) = (a.2 : ℝ) / (b.1 : ℝ) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hb1R]
        linarith
      · have h1 := div_le_div_of_nonneg_right hcl2 (le_of_lt hS)
        have h2 : ((a.2 * ivS : Int) : ℝ) / (b.2 : ℝ) / (ivS : ℝ) = (a.2 : ℝ) / (b.2 : ℝ) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hb2R]
        linarith
    have hxy : x / y ≤ max ((a.2 : ℝ) / (b.1 : ℝ)) ((a.2 : ℝ) / (b.2 : ℝ)) := by
      have hstep : x / y ≤ (a.2 : ℝ) / (y * (ivS : ℝ)) := by
        rw [div_le_div_iff₀ hy_pos (mul_pos hy_pos hS)]
        nlinarith
      by_cases ha2 : (0 : ℝ) ≤ (a.2 : ℝ)
      · have : (a.2 : ℝ) / (y * (ivS : ℝ)) ≤ (a.2 : ℝ) / (b.1 : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hy_pos hS) hb1R]
          nlinarith
        exact le_trans (le_trans hstep this) (le_max_left _ _)
      · have : (a.2 : ℝ) / (y * (ivS : ℝ)) ≤ (a.2 : ℝ) / (b.2 : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hy_pos hS) hb2R]
          nlinarith
        exact le_trans (le_trans hstep this) (le_max_right _ _)
    exact le_trans hxy hle_max

/-! ## Section 2: Shared Unit-Neighbor Enclosure (`ivSharedT`) -/

/-- Left-hand common unit neighbor of two unit-circle centers `QA, QB` via
`t = (qa + qb)/2 + sqrt((4 - d²) / (4 d²)) • (-(qb.y - qa.y), qb.x - qa.x)`. -/
def ivSharedT (QA QB : IvPt) : IvPt :=
  let dx := ivSub QB.1 QA.1
  let dy := ivSub QB.2 QA.2
  let d2 := ivAdd (ivSq dx) (ivSq dy)
  let num := ivSub (4 * ivS, 4 * ivS) d2
  let den := (4 * d2.1, 4 * d2.2)
  let s := ivSqrt (ivDivIvPos num den)
  let mx := ivDivPos (ivAdd QA.1 QB.1) 2
  let my := ivDivPos (ivAdd QA.2 QB.2) 2
  (ivSub mx (ivMul s dy), ivAdd my (ivMul s dx))

/-- Exact Euclidean formula for the unique left-hand common unit neighbor of `qa, qb`. -/
lemma sharedT_coords {qa qb t : Plane}
    (hta : dist t qa = 1) (htb : dist t qb = 1)
    (hne : qa ≠ qb) (hleft : 0 ≤ cross2 (qb - qa) (t - qa)) :
    t 0 = (qa 0 + qb 0) / 2 - Real.sqrt ((4 - dist qa qb ^ 2) / (4 * dist qa qb ^ 2)) * (qb 1 - qa 1) ∧
    t 1 = (qa 1 + qb 1) / 2 + Real.sqrt ((4 - dist qa qb ^ 2) / (4 * dist qa qb ^ 2)) * (qb 0 - qa 0) := by
  set d2 : ℝ := dist qa qb ^ 2
  set s : ℝ := Real.sqrt ((4 - d2) / (4 * d2))
  have hd_pos : 0 < dist qa qb := dist_pos.mpr hne
  have hd2_pos : 0 < d2 := sq_pos_of_pos hd_pos
  have h1 : (t 0 - qa 0) ^ 2 + (t 1 - qa 1) ^ 2 = 1 := by
    have := plane_dist_sq t qa; rw [hta] at this; linarith
  have h2 : (t 0 - qb 0) ^ 2 + (t 1 - qb 1) ^ 2 = 1 := by
    have := plane_dist_sq t qb; rw [htb] at this; linarith
  set dx : ℝ := qb 0 - qa 0
  set dy : ℝ := qb 1 - qa 1
  have hd2_eq : d2 = dx ^ 2 + dy ^ 2 := by
    dsimp only [d2, dx, dy]; rw [plane_dist_sq]; ring
  set vx : ℝ := t 0 - (qa 0 + qb 0) / 2
  set vy : ℝ := t 1 - (qa 1 + qb 1) / 2
  have horth : dx * vx + dy * vy = 0 := by
    have hdiff : (t 0 - qa 0) ^ 2 - (t 0 - qb 0) ^ 2 + ((t 1 - qa 1) ^ 2 - (t 1 - qb 1) ^ 2) = 0 := by
      linarith
    have hident : (t 0 - qa 0) ^ 2 - (t 0 - qb 0) ^ 2 + ((t 1 - qa 1) ^ 2 - (t 1 - qb 1) ^ 2) =
        2 * (dx * vx + dy * vy) := by
      dsimp only [dx, dy, vx, vy]; ring
    linarith
  have hnorm : vx ^ 2 + vy ^ 2 = 1 - d2 / 4 := by
    have hident : 2 * (vx ^ 2 + vy ^ 2) + (dx ^ 2 + dy ^ 2) / 2 =
        ((t 0 - qa 0) ^ 2 + (t 1 - qa 1) ^ 2) + ((t 0 - qb 0) ^ 2 + (t 1 - qb 1) ^ 2) := by
      dsimp only [dx, dy, vx, vy]; ring
    linarith
  have hcross : dx * vy - dy * vx = cross2 (qb - qa) (t - qa) := by
    unfold cross2; simp only [PiLp.sub_apply]
    dsimp only [dx, dy, vx, vy]; ring
  have hlagrange : (dx * vy - dy * vx) ^ 2 + (dx * vx + dy * vy) ^ 2 =
      (dx ^ 2 + dy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
  have hcross_sq : (dx * vy - dy * vx) ^ 2 = d2 * (4 - d2) / 4 := by
    rw [horth, ← hd2_eq, hnorm] at hlagrange
    linarith
  have hd2_le4 : d2 ≤ 4 := by
    have hnn : 0 ≤ (dx * vy - dy * vx) ^ 2 := sq_nonneg _
    nlinarith
  have hfrac_nn : 0 ≤ (4 - d2) / (4 * d2) := div_nonneg (by linarith) (by positivity)
  have hs_sq : s ^ 2 = (4 - d2) / (4 * d2) := Real.sq_sqrt hfrac_nn
  have hcross_eq : dx * vy - dy * vx = s * d2 := by
    have hnn1 : 0 ≤ dx * vy - dy * vx := by rw [hcross]; exact hleft
    have hnn2 : 0 ≤ s * d2 := mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hd2_pos)
    have hsq_eq : (dx * vy - dy * vx) ^ 2 = (s * d2) ^ 2 := by
      rw [hcross_sq, mul_pow, hs_sq]; field_simp [ne_of_gt hd2_pos]
    exact (sq_eq_sq₀ hnn1 hnn2).mp hsq_eq
  have hvx : vx = -s * dy := by
    have hlin : d2 * (vx + s * dy) = 0 := by
      have hsub : (dx ^ 2 + dy ^ 2) * vx + s * dy * d2 = dx * (dx * vx + dy * vy) - dy * (dx * vy - dy * vx - s * d2) := by
        ring
      have h1 : d2 * (vx + s * dy) = (dx ^ 2 + dy ^ 2) * vx + s * dy * d2 := by
        rw [hd2_eq]; ring
      rw [h1, hsub, horth, hcross_eq]; ring
    have hzero : vx + s * dy = 0 := (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hd2_pos)
    linarith
  have hvy : vy = s * dx := by
    have hlin : d2 * (vy - s * dx) = 0 := by
      have hsub : (dx ^ 2 + dy ^ 2) * vy - s * dx * d2 = dy * (dx * vx + dy * vy) + dx * (dx * vy - dy * vx - s * d2) := by
        ring
      have h1 : d2 * (vy - s * dx) = (dx ^ 2 + dy ^ 2) * vy - s * dx * d2 := by
        rw [hd2_eq]; ring
      rw [h1, hsub, horth, hcross_eq]; ring
    have hzero : vy - s * dx = 0 := (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hd2_pos)
    linarith
  exact ⟨by dsimp only [vx, dy] at hvx; linarith, by dsimp only [vy, dx] at hvy; linarith⟩

/-- Soundness of `ivSharedT`: encloses the unique left-hand common unit neighbor `t` of `qa, qb`. -/
lemma memPt_ivSharedT {QA QB : IvPt} {qa qb t : Plane}
    (hqa : memPt QA qa) (hqb : memPt QB qb)
    (hta : dist t qa = 1) (htb : dist t qb = 1)
    (hleft : 0 ≤ cross2 (qb - qa) (t - qa))
    (hd2_pos : 0 < (ivAdd (ivSq (ivSub QB.1 QA.1)) (ivSq (ivSub QB.2 QA.2))).1) :
    memPt (ivSharedT QA QB) t := by
  have hS := ivS_pos
  set dxI := ivSub QB.1 QA.1
  set dyI := ivSub QB.2 QA.2
  set d2I := ivAdd (ivSq dxI) (ivSq dyI)
  have hdx : memIv dxI (qb 0 - qa 0) := memIv_sub hqb.1 hqa.1
  have hdy : memIv dyI (qb 1 - qa 1) := memIv_sub hqb.2 hqa.2
  have hd2_mem : memIv d2I (dist qa qb ^ 2) := by
    rw [plane_dist_sq]
    have hsq_eq : (qa 0 - qb 0) ^ 2 + (qa 1 - qb 1) ^ 2 =
        (qb 0 - qa 0) ^ 2 + (qb 1 - qa 1) ^ 2 := by ring
    rw [hsq_eq]
    exact memIv_add (memIv_sq hdx) (memIv_sq hdy)
  have hd2_real_pos : 0 < dist qa qb ^ 2 := by
    have : (0 : ℝ) < (d2I.1 : ℝ) / (ivS : ℝ) := div_pos (by exact_mod_cast hd2_pos) hS
    linarith [hd2_mem.1]
  have hne : qa ≠ qb := by
    intro heq; subst heq; simp at hd2_real_pos
  have hd_le2 : dist qa qb ≤ 2 := by
    have := dist_triangle qa t qb
    rw [dist_comm qa t, hta, htb] at this; linarith
  have hd2_le4 : dist qa qb ^ 2 ≤ 4 := by
    nlinarith [dist_nonneg (x := qa) (y := qb)]
  have hnum : memIv (ivSub (4 * ivS, 4 * ivS) d2I) (4 - dist qa qb ^ 2) := by
    have h4 : memIv (4 * ivS, 4 * ivS) (4 : ℝ) := by
      simpa using memIv_const_int 4
    exact memIv_sub h4 hd2_mem
  have hden : memIv (4 * d2I.1, 4 * d2I.2) (4 * dist qa qb ^ 2) := by
    constructor <;>
      (simp only [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]; linarith [hd2_mem.1, hd2_mem.2])
  have hdiv : memIv (ivDivIvPos (ivSub (4 * ivS, 4 * ivS) d2I) (4 * d2I.1, 4 * d2I.2))
      ((4 - dist qa qb ^ 2) / (4 * dist qa qb ^ 2)) :=
    memIv_divIvPos hnum hden (by omega)
  have hfrac_nn : 0 ≤ (4 - dist qa qb ^ 2) / (4 * dist qa qb ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have hs : memIv (ivSqrt (ivDivIvPos (ivSub (4 * ivS, 4 * ivS) d2I) (4 * d2I.1, 4 * d2I.2)))
      (Real.sqrt ((4 - dist qa qb ^ 2) / (4 * dist qa qb ^ 2))) :=
    memIv_sqrt hfrac_nn hdiv
  have hmx : memIv (ivDivPos (ivAdd QA.1 QB.1) 2) ((qa 0 + qb 0) / 2) := by
    simpa using memIv_divPos (d := 2) (by decide) (memIv_add hqa.1 hqb.1)
  have hmy : memIv (ivDivPos (ivAdd QA.2 QB.2) 2) ((qa 1 + qb 1) / 2) := by
    simpa using memIv_divPos (d := 2) (by decide) (memIv_add hqa.2 hqb.2)
  obtain ⟨ht0, ht1⟩ := sharedT_coords hta htb hne hleft
  constructor
  · rw [ht0]; exact memIv_sub hmx (memIv_mul hs hdy)
  · rw [ht1]; exact memIv_add hmy (memIv_mul hs hdx)

/-! ## Section 3: Fast Tight `(cos, sin)` on `[-8, 8]` & Certified `arccos(5/6)` Bounds -/

/-- Fast, tight point evaluator for `(cos (q / S), sin (q / S))` using `3` halvings (`q / 8`),
sound for every `|q| ≤ 8 * ivS` (`|θ| ≤ 8` radians, `~8×` tighter and `2×` faster than 6 halvings). -/
def ivCosSinPt3 (q : Int) : IvPt :=
  let t : Iv := (divFloor q 8, divCeil q 8)
  let cs0 := ivCosSinSmall t
  let cs1 := ivDoubleAngle cs0
  let cs2 := ivDoubleAngle cs1
  ivDoubleAngle cs2

lemma memPt_ivCosSinPt3 (q : Int) (hq : -8 * ivS ≤ q ∧ q ≤ 8 * ivS) :
    memPt (ivCosSinPt3 q) !₂[Real.cos ((q : ℝ) / (ivS : ℝ)), Real.sin ((q : ℝ) / (ivS : ℝ))] := by
  set x : ℝ := (q : ℝ) / (ivS : ℝ)
  set t0 : ℝ := x / 8
  have hq_mem : memIv (q, q) x := ⟨le_rfl, le_rfl⟩
  have ht0_mem : memIv (divFloor q 8, divCeil q 8) t0 :=
    memIv_divPos (d := 8) (by decide) hq_mem
  have ht0_abs : |t0| ≤ 1 := by
    rw [abs_le]
    have hS := ivS_pos
    have h1 : (-8 * (ivS : ℝ)) ≤ (q : ℝ) := by exact_mod_cast hq.1
    have h2 : (q : ℝ) ≤ 8 * (ivS : ℝ) := by exact_mod_cast hq.2
    have hx_lo : -8 ≤ x := by dsimp only [x]; rw [le_div_iff₀ hS]; linarith
    have hx_hi : x ≤ 8 := by dsimp only [x]; rw [div_le_iff₀ hS]; linarith
    constructor <;> dsimp only [t0] <;> linarith
  have h3 := memPt_ivDoubleAngle (memPt_ivDoubleAngle (memPt_ivDoubleAngle (memPt_ivCosSinSmall ht0_mem ht0_abs)))
  have heq : 2 * (2 * (2 * t0)) = x := by dsimp only [t0]; ring
  rw [heq] at h3
  exact h3

/-- Fast, tight interval `(cos, sin)` enclosure on `[-8, 8]` using `ivCosSinPt3` + `1`-Lipschitz. -/
def ivCosSin3 (I : Iv) : IvPt :=
  let mid := Int.ediv (I.1 + I.2) 2
  let rad := max (mid - I.1) (I.2 - mid)
  let cs := ivCosSinPt3 mid
  (ivClampUnit (cs.1.1 - rad, cs.1.2 + rad),
   ivClampUnit (cs.2.1 - rad, cs.2.2 + rad))

lemma memPt_ivCosSin3 {I : Iv} {θ : ℝ}
    (hθ : memIv I θ) (hbd : -8 * ivS ≤ I.1 ∧ I.2 ≤ 8 * ivS) :
    memPt (ivCosSin3 I) !₂[Real.cos θ, Real.sin θ] := by
  have hS := ivS_pos
  set mid : Int := Int.ediv (I.1 + I.2) 2
  set rad : Int := max (mid - I.1) (I.2 - mid)
  have hmid_bd : -8 * ivS ≤ mid ∧ mid ≤ 8 * ivS := by
    have hle : I.1 ≤ I.2 := by
      have : (I.1 : ℝ) / (ivS : ℝ) ≤ (I.2 : ℝ) / (ivS : ℝ) := le_trans hθ.1 hθ.2
      have : (I.1 : ℝ) ≤ (I.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
      exact_mod_cast this
    have hdiv : 2 * mid + Int.emod (I.1 + I.2) 2 = I.1 + I.2 := Int.mul_ediv_add_emod (I.1 + I.2) 2
    have hm0 : 0 ≤ Int.emod (I.1 + I.2) 2 := Int.emod_nonneg (I.1 + I.2) (by decide : (2 : Int) ≠ 0)
    have hm1 : Int.emod (I.1 + I.2) 2 < 2 := Int.emod_lt_of_pos (I.1 + I.2) (by decide : (0 : Int) < 2)
    dsimp only [ivS] at *
    omega
  have hcs := memPt_ivCosSinPt3 mid hmid_bd
  change memIv (ivCosSinPt3 mid).1 (Real.cos ((mid : ℝ) / (ivS : ℝ))) ∧
    memIv (ivCosSinPt3 mid).2 (Real.sin ((mid : ℝ) / (ivS : ℝ))) at hcs
  have hdist_mid : |θ - (mid : ℝ) / (ivS : ℝ)| ≤ (rad : ℝ) / (ivS : ℝ) := by
    rw [abs_le]
    have h1 : (mid - I.1 : Int) ≤ rad := le_max_left _ _
    have h2 : (I.2 - mid : Int) ≤ rad := le_max_right _ _
    have h1R : ((mid : ℝ) - (I.1 : ℝ)) / (ivS : ℝ) ≤ (rad : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hS)
    have h2R : ((I.2 : ℝ) - (mid : ℝ)) / (ivS : ℝ) ≤ (rad : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt hS)
    rw [sub_div] at h1R h2R
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_lip := le_trans (Real.abs_cos_sub_cos_le θ ((mid : ℝ) / (ivS : ℝ))) hdist_mid
  have hsin_lip := le_trans (Real.abs_sin_sub_sin_le θ ((mid : ℝ) / (ivS : ℝ))) hdist_mid
  rw [abs_le] at hcos_lip hsin_lip
  constructor
  · change memIv (ivClampUnit ((ivCosSinPt3 mid).1.1 - rad, (ivCosSinPt3 mid).1.2 + rad)) (Real.cos θ)
    refine memIv_clampUnit ⟨?_, ?_⟩ (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
    · simp only [Int.cast_sub, sub_div]; linarith [hcs.1.1, hcos_lip.1]
    · simp only [Int.cast_add, add_div]; linarith [hcs.1.2, hcos_lip.2]
  · change memIv (ivClampUnit ((ivCosSinPt3 mid).2.1 - rad, (ivCosSinPt3 mid).2.2 + rad)) (Real.sin θ)
    refine memIv_clampUnit ⟨?_, ?_⟩ (Real.neg_one_le_sin θ) (Real.sin_le_one θ)
    · simp only [Int.cast_sub, sub_div]; linarith [hcs.2.1, hsin_lip.1]
    · simp only [Int.cast_add, add_div]; linarith [hcs.2.2, hsin_lip.2]

private lemma cos_3355_gt : (5 : ℝ) / 6 < Real.cos (3355 * Real.pi / 18000) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hth : memIv (585557, 585559) (3355 * Real.pi / 18000) := by
    constructor <;> (dsimp only [ivS]; norm_num at hpi_lo hpi_hi ⊢; linarith)
  have hbd : -8 * ivS ≤ (585557 : Int) ∧ (585559 : Int) ≤ 8 * ivS := by decide
  have hcs := memPt_ivCosSin3 hth hbd
  have hlo : 833334 ≤ (ivCosSin3 (585557, 585559)).1.1 := by decide
  have h1 : (833334 : ℝ) / (ivS : ℝ) ≤ Real.cos (3355 * Real.pi / 18000) := by
    have hcast : (833334 : ℝ) / (ivS : ℝ) ≤ ((ivCosSin3 (585557, 585559)).1.1 : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt ivS_pos)
    exact le_trans hcast hcs.1.1
  have h2 : (5 : ℝ) / 6 < (833334 : ℝ) / (ivS : ℝ) := by norm_num [ivS]
  linarith

private lemma cos_3357_lt : Real.cos (3357 * Real.pi / 18000) < (5 : ℝ) / 6 := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hth : memIv (585906, 585909) (3357 * Real.pi / 18000) := by
    constructor <;> (dsimp only [ivS]; norm_num at hpi_lo hpi_hi ⊢; linarith)
  have hbd : -8 * ivS ≤ (585906 : Int) ∧ (585909 : Int) ≤ 8 * ivS := by decide
  have hcs := memPt_ivCosSin3 hth hbd
  have hhi : (ivCosSin3 (585906, 585909)).1.2 ≤ 833333 := by decide
  have h1 : Real.cos (3357 * Real.pi / 18000) ≤ (833333 : ℝ) / (ivS : ℝ) := by
    have hcast : ((ivCosSin3 (585906, 585909)).1.2 : ℝ) / (ivS : ℝ) ≤ (833333 : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt ivS_pos)
    exact le_trans hcs.1.2 hcast
  have h2 : (833333 : ℝ) / (ivS : ℝ) < (5 : ℝ) / 6 := by norm_num [ivS]
  linarith

/-- Certified lower bound `33.55° < arccos(5/6)`. -/
theorem arccos_five_sixths_gt_deg :
    3355 * Real.pi / 18000 < Real.arccos (5 / 6) := by
  have hpi := Real.pi_pos
  have hcos_eq : Real.cos (Real.arccos (5 / 6)) = 5 / 6 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  by_contra hle; push Not at hle
  have hanti : Real.cos (3355 * Real.pi / 18000) ≤ Real.cos (Real.arccos (5 / 6)) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨by positivity, by linarith⟩ hle
  linarith [cos_3355_gt, hcos_eq]

/-- Certified upper bound `arccos(5/6) < 33.57°`. -/
theorem arccos_five_sixths_lt_deg :
    Real.arccos (5 / 6) < 3357 * Real.pi / 18000 := by
  have hpi := Real.pi_pos
  have hcos_eq : Real.cos (Real.arccos (5 / 6)) = 5 / 6 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  by_contra hle; push Not at hle
  have hanti : Real.cos (Real.arccos (5 / 6)) ≤ Real.cos (3357 * Real.pi / 18000) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hle
  linarith [cos_3357_lt, hcos_eq]

/-- Immediate `19/72` positive-slack corollaries of `arccos(5/6) ∈ (33.55°, 33.57°)`. -/
theorem arccos_five_sixths_corollaries :
    33 * Real.pi / 180 < Real.arccos (5 / 6) ∧
    259 * Real.pi / 1800 < Real.pi / 3 - Real.arccos (5 / 6) ∧
    Real.pi / 3 - Real.arccos (5 / 6) < 265 * Real.pi / 1800 ∧
    71 * Real.pi / 1800 < 2 * Real.arccos (5 / 6) - Real.pi / 3 := by
  have hlo := arccos_five_sixths_gt_deg
  have hhi := arccos_five_sixths_lt_deg
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 4: Generic Pure-Kernel Branch-and-Bound Engine (`BBTree`) -/

/-- Elementwise membership of a real vector `xs` in a box `box : List Iv`. -/
def memBox : List Iv → List ℝ → Prop
  | [], [] => True
  | I :: Is, x :: xs => memIv I x ∧ memBox Is xs
  | _, _ => False

/-- Bisect the `dim`-th coordinate of `box` at its Euclidean midpoint `⌊(lo + hi) / 2⌋`. -/
def splitBox : Nat → List Iv → List Iv × List Iv
  | _, [] => ([], [])
  | 0, I :: Is =>
    let mid := Int.ediv (I.1 + I.2) 2
    ((I.1, mid) :: Is, (mid, I.2) :: Is)
  | dim + 1, I :: Is =>
    let p := splitBox dim Is
    (I :: p.1, I :: p.2)

lemma memBox_splitBox : ∀ (dim : Nat) (box : List Iv) (xs : List ℝ),
    memBox box xs → memBox (splitBox dim box).1 xs ∨ memBox (splitBox dim box).2 xs
  | dim, [], [] => fun _ => by cases dim <;> exact Or.inl trivial
  | _, [], _ :: _ => fun h => False.elim h
  | _, _ :: _, [] => fun h => False.elim h
  | 0, I :: Is, x :: xs => fun ⟨hx, hxs⟩ => by
    dsimp only [splitBox, memBox]
    set mid := Int.ediv (I.1 + I.2) 2
    rcases le_total x ((mid : ℝ) / (ivS : ℝ)) with hle | hge
    · exact Or.inl ⟨⟨hx.1, hle⟩, hxs⟩
    · exact Or.inr ⟨⟨hge, hx.2⟩, hxs⟩
  | dim + 1, I :: Is, x :: xs => fun ⟨hx, hxs⟩ => by
    dsimp only [splitBox, memBox]
    rcases memBox_splitBox dim Is xs hxs with h1 | h2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h2⟩

/-- Compact binary branch-and-bound proof tree: internal nodes split along a coordinate `dim`;
leaves carry a compact `Nat` refutation tag checked in `O(1)` by `leafOk`. -/
inductive BBTree where
  | leaf (reason : Nat) : BBTree
  | split (dim : Nat) (left right : BBTree) : BBTree
  deriving Repr

/-- Pure-kernel evaluator for a `BBTree` certificate. -/
def checkBBTree (leafOk : Nat → List Iv → Bool) : List Iv → BBTree → Bool
  | box, .leaf r => leafOk r box
  | box, .split dim l r =>
    let p := splitBox dim box
    checkBBTree leafOk p.1 l && checkBBTree leafOk p.2 r

/-- **Master Branch-and-Bound Soundness Theorem:**
If `leafOk r box = true` implies no `xs ∈ box` satisfies `P xs`, and `checkBBTree leafOk box t = true`
(discharged by `rfl` / `decide` inside Lean's pure kernel), then no `xs ∈ box` satisfies `P xs`. -/
theorem bbTree_contradiction
    {leafOk : Nat → List Iv → Bool} {P : List ℝ → Prop}
    (hleaf : ∀ r box xs, leafOk r box = true → memBox box xs → ¬ P xs)
    {box : List Iv} {t : BBTree}
    (hcheck : checkBBTree leafOk box t = true)
    {xs : List ℝ} (hxs : memBox box xs) : ¬ P xs := by
  induction t generalizing box with
  | leaf r =>
    exact hleaf r box xs hcheck hxs
  | split dim l r ihl ihr =>
    dsimp only [checkBBTree] at hcheck
    rw [Bool.and_eq_true] at hcheck
    rcases memBox_splitBox dim box xs hxs with h1 | h2
    · exact ihl hcheck.1 h1
    · exact ihr hcheck.2 h2

/-! ## Section 5: Unit-Circle Open-Disk Arc Convexity (`unit_arc_dist_lt_one`, `ivArcKilled`) -/

/-- **Unit-Circle Open-Disk Arc Convexity:**
If `θ₁ ≤ θ ≤ θ₂` with `θ₂ - θ₁ < π` and both unit-circle endpoints `q + (cos θ₁, sin θ₁)` and
`q + (cos θ₂, sin θ₂)` lie strictly inside the open unit disk around `o`, then every point
`q + (cos θ, sin θ)` on the arc `[θ₁, θ₂]` ALSO lies strictly inside the open unit disk around `o`. -/
theorem unit_arc_dist_lt_one {q o : Plane} {θ₁ θ θ₂ : ℝ}
    (h1 : θ₁ ≤ θ) (h2 : θ ≤ θ₂) (hspan : θ₂ - θ₁ < Real.pi)
    (hd1 : dist (q + !₂[Real.cos θ₁, Real.sin θ₁]) o < 1)
    (hd2 : dist (q + !₂[Real.cos θ₂, Real.sin θ₂]) o < 1) :
    dist (q + !₂[Real.cos θ, Real.sin θ]) o < 1 := by
  rcases eq_or_lt_of_le (le_trans h1 h2) with heq | hlt
  · have hθ : θ = θ₁ := le_antisymm (heq ▸ h2) h1
    simpa [hθ] using hd1
  · set a := θ₂ - θ
    set b := θ - θ₁
    have ha0 : 0 ≤ a := by linarith
    have hb0 : 0 ≤ b := by linarith
    have hab : a + b = θ₂ - θ₁ := by dsimp only [a, b]; ring
    have hδ_pos : 0 < θ₂ - θ₁ := by linarith
    have hsinδ : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi hδ_pos hspan
    have ha_le_pi : a ≤ Real.pi := by linarith
    have hb_le_pi : b ≤ Real.pi := by linarith
    have hsina : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 ha_le_pi
    have hsinb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0 hb_le_pi
    set c₁ := Real.sin a / Real.sin (θ₂ - θ₁)
    set c₂ := Real.sin b / Real.sin (θ₂ - θ₁)
    have hc1 : 0 ≤ c₁ := div_nonneg hsina (le_of_lt hsinδ)
    have hc2 : 0 ≤ c₂ := div_nonneg hsinb (le_of_lt hsinδ)
    have hcsum : 1 ≤ c₁ + c₂ := by
      dsimp only [c₁, c₂]
      rw [← add_div, one_le_div hsinδ, ← hab, Real.sin_add]
      have hca : Real.cos a ≤ 1 := Real.cos_le_one a
      have hcb : Real.cos b ≤ 1 := Real.cos_le_one b
      nlinarith
    have hcos_comb : c₁ * Real.cos θ₁ + c₂ * Real.cos θ₂ = Real.cos θ := by
      dsimp only [c₁, c₂, a, b]
      field_simp [ne_of_gt hsinδ]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    have hsin_comb : c₁ * Real.sin θ₁ + c₂ * Real.sin θ₂ = Real.sin θ := by
      dsimp only [c₁, c₂, a, b]
      field_simp [ne_of_gt hsinδ]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    set vx := o 0 - q 0
    set vy := o 1 - q 1
    have hdist_id : ∀ φ : ℝ,
        dist (q + !₂[Real.cos φ, Real.sin φ]) o ^ 2 =
          1 + (vx ^ 2 + vy ^ 2) - 2 * (vx * Real.cos φ + vy * Real.sin φ) := by
      intro φ
      rw [plane_dist_sq]
      have hsc := Real.sin_sq_add_cos_sq φ
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [vx, vy]
      linear_combination hsc
    have h1_lt : vx ^ 2 + vy ^ 2 < 2 * (vx * Real.cos θ₁ + vy * Real.sin θ₁) := by
      have hsq : dist (q + !₂[Real.cos θ₁, Real.sin θ₁]) o ^ 2 < 1 := by
        nlinarith [dist_nonneg (x := q + !₂[Real.cos θ₁, Real.sin θ₁]) (y := o)]
      linarith [hdist_id θ₁]
    have h2_lt : vx ^ 2 + vy ^ 2 < 2 * (vx * Real.cos θ₂ + vy * Real.sin θ₂) := by
      have hsq : dist (q + !₂[Real.cos θ₂, Real.sin θ₂]) o ^ 2 < 1 := by
        nlinarith [dist_nonneg (x := q + !₂[Real.cos θ₂, Real.sin θ₂]) (y := o)]
      linarith [hdist_id θ₂]
    have hstrict : (c₁ + c₂) * (vx ^ 2 + vy ^ 2) <
        c₁ * (2 * (vx * Real.cos θ₁ + vy * Real.sin θ₁)) +
        c₂ * (2 * (vx * Real.cos θ₂ + vy * Real.sin θ₂)) := by
      by_cases hpos : 0 < c₁
      · nlinarith
      · have hc10 : c₁ = 0 := le_antisymm (le_of_not_gt hpos) hc1
        have hc2p : 0 < c₂ := by linarith
        nlinarith
    have hv_nn : 0 ≤ vx ^ 2 + vy ^ 2 := by positivity
    have hle_sum : vx ^ 2 + vy ^ 2 ≤ (c₁ + c₂) * (vx ^ 2 + vy ^ 2) := by nlinarith
    have hrhs : c₁ * (2 * (vx * Real.cos θ₁ + vy * Real.sin θ₁)) +
        c₂ * (2 * (vx * Real.cos θ₂ + vy * Real.sin θ₂)) =
        2 * (vx * Real.cos θ + vy * Real.sin θ) := by
      rw [← hcos_comb, ← hsin_comb]; ring
    have hsq_lt : dist (q + !₂[Real.cos θ, Real.sin θ]) o ^ 2 < 1 := by
      linarith [hdist_id θ]
    nlinarith [dist_nonneg (x := q + !₂[Real.cos θ, Real.sin θ]) (y := o)]

/-- Executable endpoint-only check that an entire arc `[t1/S, t2/S]` (width `< π`) around `Q`
lies strictly inside the open unit disk around `O` (`2` scalar `ivCosSinPt3` calls, ZERO width blowup!). -/
def ivArcKilled (Q O : IvPt) (t1 t2 : Int) : Bool :=
  decide (t1 ≤ t2 ∧ t2 - t1 ≤ 3141590 ∧ -8 * ivS ≤ t1 ∧ t2 ≤ 8 * ivS) &&
  decide ((ptDistSq (ptAdd Q (ivCosSinPt3 t1)) O).2 < ivS) &&
  decide ((ptDistSq (ptAdd Q (ivCosSinPt3 t2)) O).2 < ivS)

lemma ivArcKilled_sound {Q O : IvPt} {q o : Plane} {t1 t2 : Int} {θ : ℝ}
    (hq : memPt Q q) (ho : memPt O o)
    (hθ : memIv (t1, t2) θ)
    (hk : ivArcKilled Q O t1 t2 = true) :
    dist (q + !₂[Real.cos θ, Real.sin θ]) o < 1 := by
  unfold ivArcKilled at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hle, hspan_i, ht1_lo, ht2_hi⟩, hd1_i⟩, hd2_i⟩ := hk
  have ht1_bd : -8 * ivS ≤ t1 ∧ t1 ≤ 8 * ivS := ⟨ht1_lo, le_trans hle ht2_hi⟩
  have ht2_bd : -8 * ivS ≤ t2 ∧ t2 ≤ 8 * ivS := ⟨le_trans ht1_lo hle, ht2_hi⟩
  have hp1 : memPt (ptAdd Q (ivCosSinPt3 t1)) (q + !₂[Real.cos ((t1 : ℝ) / (ivS : ℝ)), Real.sin ((t1 : ℝ) / (ivS : ℝ))]) :=
    memPt_add hq (memPt_ivCosSinPt3 t1 ht1_bd)
  have hp2 : memPt (ptAdd Q (ivCosSinPt3 t2)) (q + !₂[Real.cos ((t2 : ℝ) / (ivS : ℝ)), Real.sin ((t2 : ℝ) / (ivS : ℝ))]) :=
    memPt_add hq (memPt_ivCosSinPt3 t2 ht2_bd)
  have hd1 := ptDistSq_lt_one hp1 ho hd1_i
  have hd2 := ptDistSq_lt_one hp2 ho hd2_i
  have hspan_R : (t2 : ℝ) / (ivS : ℝ) - (t1 : ℝ) / (ivS : ℝ) < Real.pi := by
    have hpi := Real.pi_gt_d6
    have hdiff : ((t2 - t1 : Int) : ℝ) / (ivS : ℝ) ≤ (3141590 : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hspan_i) (le_of_lt ivS_pos)
    have hnum : (3141590 : ℝ) / (ivS : ℝ) < 3.141592 := by norm_num [ivS]
    push_cast at hdiff
    rw [sub_div] at hdiff
    linarith
  exact unit_arc_dist_lt_one hθ.1 hθ.2 hspan_R hd1 hd2

end Erdos1066.Lower19_72.IntervalKernel
