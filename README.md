# Erdős Problem #1066: End-to-End Lean 4 Proof of $g(n) \ge \lceil 19n / 72 \rceil$

**Author:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))
**License:** Apache-2.0

Self-contained, end-to-end, pure-kernel Lean 4 (`v4.35.0` + Mathlib, Palomar-compatible `module` suite) formalization of the unconditional lower bound

$$g(n) \;\ge\; \left\lceil \frac{19n}{72} \right\rceil \;\approx\; 0.263889\, n \qquad (\forall n \in \mathbb{N})$$

for **Erdős Problem #1066** (the minimum independence number of unit-distance / penny graphs in $\mathbb{R}^2$, [erdosproblems.com/1066](https://www.erdosproblems.com/1066)).

## Problem Statement

Let $X \subset \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) be any finite set of $n$ points with pairwise Euclidean distances $\|x - y\|_2 \ge 1$ for all distinct $x, y \in X$. Its *penny (unit-distance) graph* $G(X)$ places an edge between $x, y \in X$ iff $\|x - y\|_2 = 1$. Let $g(n)$ be the largest integer $m$ such that every $n$-point penny graph has independence number at least $m$.

Erdős Problem #1066 asks for the asymptotic ratio $\lim_{n \to \infty} g(n)/n$. This formalization proves the unconditional lower bound $g(n) \ge \lceil 19n / 72 \rceil$ for every $n \in \mathbb{N}$, improving Pollack's $n/4$ (1985), Csizmadia's $9n/35$ (1998), Swanepoel's $8n/31$ (2002), and our companion Palomar-registered $5n/19$ bound ([`PALOMAR-2026-12-03-000001`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000001), Zenodo [`10.5281/zenodo.24684421`](https://doi.org/10.5281/zenodo.24684421)). (Unrefereed $7n/27$ and $6n/23$ notes mentioned in `Challenge.lean` are unverified claims posted in the [Erdős Problems #1066 discussion thread](https://www.erdosproblems.com/forum/discuss/1066) and are not treated as established prior theorems.) The exact asymptotic limit remains open between $19/72 \approx 0.263889$ and the Pach–Tóth upper bound $5/16 = 0.3125$.

## Headline Formalized Theorems (`Challenge.lean` / `Solution.lean`)

Proved directly on `Erdos1066.Plane`, `Erdos1066.UnitDistancePlaneGraph`, and `Erdos1066.g` (matching `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1066.lean`) with **zero `sorry`** outside `Challenge.lean`, **zero `native_decide`**, and standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]` only:

| Declaration | Lean 4 Statement | Source |
| :--- | :--- | :--- |
| `Erdos1066.lower_19_72` | `∀ n : ℕ, (19 * n + 71) / 72 ≤ g n` | [`Erdos1066/Lower19_72_Main.lean`](Erdos1066/Lower19_72_Main.lean) |
| `Erdos1066.lower_19_72_mul` | `∀ n : ℕ, 19 * n ≤ 72 * g n` | [`Erdos1066/Lower19_72_Main.lean`](Erdos1066/Lower19_72_Main.lean) |
| `Erdos1066.lower_19_72_real` | `∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)` | [`Erdos1066/Lower19_72_Main.lean`](Erdos1066/Lower19_72_Main.lean) |

The proof architecture and module map are documented in [`docs/PROOF_19_72.md`](docs/PROOF_19_72.md).

## Companion Theorems Retained in `Erdos1066/`

In addition to the headline `19/72` proof (which is the sole comparison surface in [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json)), `Erdos1066/` retains our complete `sorry`-free companion formalizations:

- [`Erdos1066/Defs.lean`](Erdos1066/Defs.lean): `Plane`, `UnitDistancePlaneGraph`, `g` (exact match to DeepMind `1066.lean`)
- [`Erdos1066/Pollack.lean`](Erdos1066/Pollack.lean): Pollack's `n / 4` lower bound (`pollack_lower`, `pollack_lower_real`)
- [`Erdos1066/G11.lean`](Erdos1066/G11.lean): Pfender's $G_{11}$ (`g 11 ≤ 4`, `g11_not_three_colorable`)
- [`Erdos1066/Upper6_19.lean`](Erdos1066/Upper6_19.lean): `6 / 19` upper bound via $G_{19}$
- [`Erdos1066/PachToth.lean`](Erdos1066/PachToth.lean): Pach–Tóth `5 / 16` upper bound (`pach_toth`)
- [`Erdos1066/RhombusImpossibility.lean`](Erdos1066/RhombusImpossibility.lean): Rhombus-ring impossibilities ($R_7, R_{10}, R_{13}, R_{16}$)
- [`Erdos1066/Lower5_19_Main.lean`](Erdos1066/Lower5_19_Main.lean): Companion unconditional `5 / 19` lower bound (`Erdos1066.lower_5_19`, `lower_5_19_mul`, `lower_5_19_real`)

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — Minimal Mathlib-only Palomar Challenge interface declaring the three `19/72` theorems
- [`Solution.lean`](Solution.lean) — Re-export of `Erdos1066.Lower19_72_Main`
- [`comparator.json`](comparator.json) — Comparator specification targeting `Erdos1066.lower_19_72`, `lower_19_72_mul`, `lower_19_72_real`
- [`formalization.yaml`](formalization.yaml) — Formalization metadata (`v0.4`)
- [`Erdos1066.lean`](Erdos1066.lean) & `Erdos1066/` — Complete `sorry`-free Lean 4 `module` suite (every `.lean` file begins with `module` and has $\le 10{,}000$ physical lines)
- [`docs/PROOF_19_72.md`](docs/PROOF_19_72.md) — Mathematical overview and module map for the `19/72` proof
- [`CITATION.cff`](CITATION.cff) & [`.zenodo.json`](.zenodo.json) — Citation and archival metadata

## Verification

Requires Lean `v4.35.0` via `elan` (pinned in [`lean-toolchain`](lean-toolchain)).

```bash
# Fetch Mathlib cache and build the full Lean 4 suite (single builder)
lake exe cache get
lake build Challenge Solution Erdos1066

# Replay compiled Solution module in Lean's standalone checker
lake env leanchecker -v Solution

# Check axioms on the three headline theorems
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos1066.lower_19_72
#print axioms Erdos1066.lower_19_72_mul
#print axioms Erdos1066.lower_19_72_real
EOF

# Run Palomar Comparator (compares Challenge vs Solution + external kernels)
# Ensure the Lean v4.35.0 toolchain bin directory (containing nanoda_bin) is on PATH.
lake comparator --config comparator.json
```

### Local Multi-Kernel Verification Summary (`v4.35.0`)

- `lake build Challenge Solution Erdos1066`: **PASS** (`3,970` jobs, `19m 12s`, zero errors; only the 3 `sorry` placeholders in `Challenge.lean`)
- `lake env leanchecker -v Solution`: **ACCEPTED** (`exit 0`, `82.13s`; independently replayed in `48.7s`)
- `lake comparator` (`compareAt` + `checkAxioms`): **PASS** (`[propext, Classical.choice, Quot.sound]` only)
- `nanoda_bin` (external Rust kernel, `3.25 GiB` / `372,088`-record export): **ACCEPTED** (`exit 0`, `6h 11m 02s` wall time / `~1,141m` CPU)
- `con-ron --jobs=8 --verified` (`v4.35.0` external Rust arena kernel): **DECLINED (arena capacity, `exit 2`, NOT rejection)** at `Erdos1066.Lower19_72.CertRule.hpath_shard_5` after `2h 00m 48s`, after cleanly parsing and installing all `372,089` records (`66.3M` persistent expression nodes) in `39.1s`
- `leanchecker-paranoid` (`-DLEAN_PARANOID=ON`, single-threaded non-mandatory bonus pass): ran `>20h` wall time (`>975m` single-core CPU, `~5.0 GiB` RSS) with zero errors without completing prior to release

*Palomar Server Policy & Resource Note (`PalomarRegistry/PalomarSubmission` `e54accd4`, PR #231, 2026-12-05):* All `654` `.lean` files (`428.78 MiB` total, max `9,773` lines; `428.93 MiB` full repository) fit strictly under Palomar's `500 MiB` repository cap, begin with `module`, and contain zero `native_decide` and zero `sorry` outside `Challenge.lean`. Under Palomar's current checker policy, official servers run Lean's kernel in `lake comparator`, then `con-ron` (`v4.37.0-rc2`, `--jobs=2`, 1h cap) as mandatory second kernel with `con-leche` (`v4.37.0-rc2`, 3h cap) as automatic fallback when `con-ron` declines on capacity, and `nanoda_bin` last as an advisory check (30m / 60% RAM cap; timeout/capacity produces a non-retryable warning rather than rejection). Default hosted runners (`palomar-namespace-16x32-v1`) provide `30 GiB` RAM and a `5.5h` (`19,800s`) execution budget (with operator-dispatched large runners up to `515 GiB` RAM / `23h` budget). Local pre-flight verification is not an official Palomar Registry ID.
