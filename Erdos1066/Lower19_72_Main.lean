module

public import Erdos1066.Lower19_72_R35BFinal

@[expose] public section

/-!
# End-to-End Lean 4 Proof of `g(n) ≥ ⌈19n / 72⌉` (Erdős Problem #1066)

This module exposes the headline unconditional `19 / 72` lower-bound theorems for Erdős
Problem #1066 directly on `Erdos1066.g` and `Erdos1066.UnitDistancePlaneGraph`
(`Erdos1066/Defs.lean`), with **ZERO `sorry`**, **ZERO `native_decide`**, and standard Lean 4
kernel axioms only (`[propext, Classical.choice, Quot.sound]`):

- `Erdos1066.lower_19_72 (n : ℕ) : (19 * n + 71) / 72 ≤ g n`
- `Erdos1066.lower_19_72_mul (n : ℕ) : 19 * n ≤ 72 * g n`
- `Erdos1066.lower_19_72_real (n : ℕ) : (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)`
-/

namespace Erdos1066

/-- **Main Theorem (Erdős Problem #1066 — `19 / 72` Lower Bound):**
Every set of `n` points in `ℝ²` with pairwise distances `≥ 1` has unit-distance graph
independence number at least `⌈19n / 72⌉`, i.e. `(19 * n + 71) / 72 ≤ g n`. -/
theorem lower_19_72 (n : ℕ) : (19 * n + 71) / 72 ≤ g n :=
  Steps.B35.lower_19_72 n

/-- Multiplicative form of the `19 / 72` lower bound: `19 * n ≤ 72 * g n`. -/
theorem lower_19_72_mul (n : ℕ) : 19 * n ≤ 72 * g n :=
  Steps.B35.lower_19_72_mul n

/-- Real-valued form of the `19 / 72` lower bound: `(19 : ℝ) * n / 72 ≤ g n`. -/
theorem lower_19_72_real (n : ℕ) : (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ) :=
  Steps.B35.lower_19_72_real n

end Erdos1066
