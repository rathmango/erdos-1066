module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Erdős Problem #1066: Lower Bound `g(n) ≥ ⌈19n / 72⌉`

This file is the minimal, human-auditable Palomar Challenge statement for our unconditional
`19 / 72` lower bound on the independence number of penny (unit-distance) graphs in `ℝ²`
(Erdős Problem #1066, [erdosproblems.com/1066](https://www.erdosproblems.com/1066)).

It imports only three Mathlib modules and reproduces verbatim the core definitions
`Plane`, `UnitDistancePlaneGraph`, and `g` from `Erdos1066/Defs.lean` (matching
`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1066.lean`).

## Mathematical Statement

Let `X ⊆ ℝ²` (`EuclideanSpace ℝ (Fin 2)`) be any finite set of `n` points with pairwise
Euclidean distances `dist x y ≥ 1` for distinct `x, y ∈ X`. Its *penny graph*
`UnitDistancePlaneGraph (X : Set Plane)` places an edge between `x, y ∈ X` iff `dist x y = 1`.
Let `g n` be the largest integer `m` such that every such `n`-point penny graph has
independence number at least `m`.

We prove unconditionally for every natural number `n : ℕ`:
- `Erdos1066.lower_19_72`:      `(19 * n + 71) / 72 ≤ g n` (i.e., `⌈19n / 72⌉ ≤ g n`)
- `Erdos1066.lower_19_72_mul`:  `19 * n ≤ 72 * g n`
- `Erdos1066.lower_19_72_real`: `(19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)`

This improves Pollack's `n / 4` (1985), Csizmadia's `9n / 35` (1998), Swanepoel's `8n / 31`
(2002), recent unpublished `7n / 27` and `6n / 23` bounds, and our companion `5n / 19` bound.
-/

open SimpleGraph

namespace Erdos1066

/-- The Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A unit-distance (penny) graph in `ℝ²`: two points in `V` are adjacent iff their
Euclidean distance is exactly `1`. Matches DeepMind's `SimpleGraph.UnitDistancePlaneGraph`. -/
def UnitDistancePlaneGraph (V : Set Plane) : SimpleGraph V where
  Adj x y := dist x y = 1
  symm.symm x y := by simp [dist_comm]
  loopless.irrefl x := by simp

/-- `g n` is the largest `m` such that every set `X` of `n` points in `ℝ²` with
pairwise distances at least `1` has unit-distance graph independence number at least `m`. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset Plane, X.card = n →
    (X : Set Plane).Pairwise (fun x y ↦ 1 ≤ dist x y) →
      m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum}

/-- **Main Theorem (Erdős Problem #1066 — `19 / 72` Lower Bound):**
Every set of `n` points in `ℝ²` with pairwise distances `≥ 1` has unit-distance graph
independence number at least `⌈19n / 72⌉`, i.e. `(19 * n + 71) / 72 ≤ g n`. -/
theorem lower_19_72 (n : ℕ) : (19 * n + 71) / 72 ≤ g n := by
  sorry

/-- Multiplicative form of the `19 / 72` lower bound: `19 * n ≤ 72 * g n`. -/
theorem lower_19_72_mul (n : ℕ) : 19 * n ≤ 72 * g n := by
  sorry

/-- Real-valued form of the `19 / 72` lower bound: `(19 : ℝ) * n / 72 ≤ g n`. -/
theorem lower_19_72_real (n : ℕ) : (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ) := by
  sorry

end Erdos1066
