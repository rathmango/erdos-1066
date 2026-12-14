# Unconditional Lean 4 Proof of $g(n) \ge \lceil 19n / 72 \rceil$ for Erdős Problem #1066

**Author:** Mingyu Jeong (ORCID: `0009-0004-7781-2004`)
**License:** Apache-2.0

## 1. Problem Statement and Headline Theorem

Let $X \subset \mathbb{R}^2$ be a finite set of $n$ points with pairwise Euclidean distances $\|x - y\|_2 \ge 1$ for all distinct $x, y \in X$. Its *unit-distance (penny) graph* $G(X)$ has vertex set $X$ and edges $\{x, y\}$ whenever $\|x - y\|_2 = 1$. Let $g(n)$ denote the largest integer $m$ such that every $n$-point penny graph in $\mathbb{R}^2$ has independence number $\alpha(G(X)) \ge m$. Erdős Problem #1066 asks to determine the asymptotic behavior of $g(n) / n$.

This repository establishes an unconditional, end-to-end Lean 4 formalization of the improved lower bound:

$$g(n) \;\ge\; \left\lceil \frac{19n}{72} \right\rceil \qquad (\forall n \in \mathbb{N}),$$

with $\frac{19}{72} \approx 0.263889$. In the Lean 4 formalization (`Erdos1066/Defs.lean`, `Challenge.lean`, and `Erdos1066/Lower19_72_Main.lean`), using the exact benchmark definitions `Plane`, `UnitDistancePlaneGraph`, and `g` matching `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1066.lean`), the three headline theorems are:

- `Erdos1066.lower_19_72 (n : ℕ) : (19 * n + 71) / 72 ≤ g n`
- `Erdos1066.lower_19_72_mul (n : ℕ) : 19 * n ≤ 72 * g n`
- `Erdos1066.lower_19_72_real (n : ℕ) : (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)`

### Scope and Relationship to Erdős Problem #1066

- This work proves the unconditional lower bound $g(n) \ge \lceil 19n / 72 \rceil$ for all $n \in \mathbb{N}$. It does **not** resolve the full open conjecture of Erdős Problem #1066 (the exact limiting ratio $\lim_{n \to \infty} g(n)/n$ remains open between $19/72 \approx 0.263889$ and the Pach–Tóth upper bound $5/16 = 0.3125$).
- Historical lower-bound progression: Pollack (1985) $1/4 = 0.25$, Csizmadia (1998) $9/35 \approx 0.257143$, Swanepoel (2002) $8/31 \approx 0.258065$, our companion Palomar-registered formalization $5/19 \approx 0.263158$ (`Erdos1066.lower_5_19`, [`PALOMAR-2026-12-03-000001`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000001), Zenodo [`10.5281/zenodo.24684421`](https://doi.org/10.5281/zenodo.24684421)), and the present bound $19/72 \approx 0.263889$ (`Erdos1066.lower_19_72`). (The unrefereed $7n/27$ and $6n/23$ notes mentioned in `Challenge.lean` are unverified claims posted in the [Erdős Problems #1066 discussion thread](https://www.erdosproblems.com/forum/discuss/1066) and are not treated as established prior theorems.)
- Companion theorems retained in `Erdos1066/` (Pollack's $n/4$, Pfender's $G_{11}$, the $6/19$ and Pach–Tóth $5/16$ upper bounds, rhombus-ring impossibilities, and the $5/19$ lower bound) are not part of the Palomar Challenge comparison surface, which targets solely the three `19/72` theorems above.

## 2. Proof Architecture and Module Map

The formal proof proceeds by contradiction from a minimal counterexample `MinimalCounterexample19_72` (a finite $1$-separated point set $X \subset \mathbb{R}^2$ minimizing $|X|$ subject to $72\,\alpha(G(X)) < 19\,|X|$) and is organized into five layers inside `Erdos1066/`:

1. **Core Definitions and Outer-Face Topology**
   - `Erdos1066/Defs.lean`: `Plane`, `UnitDistancePlaneGraph`, `g`, and the defining upper-bound lemma `g_le`.
   - `Erdos1066/Lower5_19_PolygonalJordan.lean`, `Lower5_19_PolygonAngleSum.lean`, `Lower5_19_OuterFace.lean`, `Lower5_19_OuterStrip.lean`: pure-Euclidean polygonal Jordan parity, simple polygon interior-angle sum, outer-boundary cycle extraction, and boundary-strip geometry.

2. **Outer-Boundary Interval Decomposition, Chords, and Angular Discharge (`Lower19_72_*`)**
   - `Lower19_72_GeomBook.lean`, `Lower19_72_ConeChord.lean`, `Lower19_72_OuterModel.lean`, `Lower19_72_OuterDecomp.lean`, `Lower19_72_OuterPentagonCredits.lean`: decomposes the outer boundary of a minimal counterexample into maximal boundary intervals separated by corners and tracks chord clearances and pentagon/angular credits.
   - `Lower19_72_OuterChord.lean`, `Lower19_72_OuterInterval.lean`, `Lower19_72_OuterStripGeo.lean`, `Lower19_72_OuterColGeo.lean`, `Lower19_72_OuterClose.lean`, `Lower19_72_OuterGeomDischarge.lean`, `Lower19_72_OuterIntraSep.lean`: formalizes strip-column geometry, intra-strip separation, chord obstructions, and angular discharging inequalities directly on `Plane`.

3. **Frontier Dynamic Programming, Window Execution, and Master Consumer**
   - `Lower19_72_DP.lean`, `Lower19_72_DPRun.lean`, `Lower19_72_DPM1.lean`, `Lower19_72_DPBridge.lean`, `Lower19_72_DPCorner.lean`, `Lower19_72_DPEval.lean`, `Lower19_72_DPRuleCheck.lean`, `Lower19_72_DPPeriodicity.lean`: defines the finite-state frontier dynamic program tracking independent-set weight surplus ($72\alpha - 19n$) across consecutive boundary columns and proves pool-domination soundness (`SoundDP10`).
   - `Lower19_72_OuterWindow*.lean`, `Lower19_72_OuterStripExec.lean`, `Lower19_72_OuterStripRun.lean`, `Lower19_72_OuterCleanRun.lean`, `Lower19_72_OuterMergedT*.lean`, `Lower19_72_OuterV10*.lean`, `Lower19_72_OuterWinInv3.lean`: lifts window transitions, corner compositions, and cyclic interval execution to the global discharging contradiction (`OuterWinInv3.lower_19_72_of_certBundle_of_ruleGeomExec3`).

4. **Frozen Certificate Tables and Rule Soundness**
   - `Lower19_72_CertCheck.lean`, `Lower19_72_CertData*.lean`, `Lower19_72_CertChord*.lean`, `Lower19_72_CertRule*.lean`: stores the finite automaton/pool transition tables and verifies all certificate invariants inside Lean 4's kernel (zero `native_decide`, zero external oracles).
   - `Lower19_72_OuterClassify*.lean`, `Lower19_72_OuterDispatch.lean`, `Lower19_72_OuterRuleSound*.lean`: classifies boundary intervals into canonical node families and discharges all non-residual rule transitions against the verified certificate tables.

5. **Complete Closure of Residual Strip Families (`Lower19_72_R30*` – `Lower19_72_R35*`) and Headline Export**
   - `Lower19_72_R30*` – `Lower19_72_R31*`: reduces the global geometric obligation `G3bRoute.ExactGeom` to universal step coverage over the seven canonical node labels `R30.S = [352, 353, 354, 355, 357, 359, 361]` and establishes the universal strip classification and assignment.
   - `Lower19_72_R32*` – `Lower19_72_R34*`: proves same-parameter extraction transfer, discharges both corner obligations (`Need5` and `NeedNt`) for arbitrary strip lengths using partitioned opening/bridge comparisons, and isolates the exact clean-strip residual `Clean34.LeftOver`.
   - `Lower19_72_R35A*`: closes all clean strips without a type-3 anchor (`allThree`, `allBang`, `need3`, `needBang`) across all 7 canonical labels and all 33 applicable certificate edges using verified lower score-vector families.
   - `Lower19_72_R35B*`: closes all clean strips with a type-3 anchor (`allAnchored`, covering both interior merged-triple and ordinary branches) via angular exclusion of prohibited consecutive free pairs for arbitrary lengths together with a 6,195-row / 632-node joint domination atlas, discharging `G3bRoute.ExactGeom` with zero remaining hypotheses.
   - `Lower19_72_R35BFinal.lean` and `Erdos1066/Lower19_72_Main.lean`: apply the master consumer directly to `Steps.B35.geometry` to export `Erdos1066.lower_19_72`, `Erdos1066.lower_19_72_mul`, and `Erdos1066.lower_19_72_real`, re-exported by `Solution.lean`.

## 3. Formal Verification and Trusted Base

- **Toolchain and Dependencies:** Pinned Lean `v4.35.0` (`lean-toolchain`) and Mathlib `v4.35.0` (`lakefile.toml`, `lake-manifest.json`).
- **Source Standards:** All `654` `.lean` files in the repository (`651` in `Erdos1066/` plus `Erdos1066.lean`, `Challenge.lean`, and `Solution.lean`; total `449,607,407` bytes / `428.78 MiB`, under Palomar's `500 MiB` repository cap) are valid UTF-8, begin with the Lean 4 `module` header on line 1, and contain at most `10,000` physical lines (maximum `9,773` lines in `Erdos1066/Lower19_72_OuterClassifyGeom.lean`).
- **Zero Trust Expansion:** Zero `sorry` or `admit` outside the three headline target declarations in `Challenge.lean`; zero `axiom` declarations; zero `native_decide` (`Lean.ofReduceBool`).
- **Kernel Axioms:** `#print axioms` on `Erdos1066.lower_19_72`, `Erdos1066.lower_19_72_mul`, and `Erdos1066.lower_19_72_real` depends solely on Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]`.
- **Multi-Kernel Verification Record (Local Pre-Flight on Lean `v4.35.0`):**
  - Clean build (`unset LEAN_PATH && lake build Challenge Solution Erdos1066`): **PASSED** (`exit 0`, `3,970` jobs, `19m 12s`, zero errors).
  - Standalone Lean C++ kernel replay (`lake env leanchecker -v Solution`): **ACCEPTED** (`exit 0`, `82.13s`; independently replayed in `48.7s`).
  - `lake comparator` (`compareAt` + `checkAxioms` matching `Challenge` against `Solution`, `3.25 GiB` / `372,088`-record export): **PASSED**.
  - `nanoda_bin` (external Rust kernel): **ACCEPTED** (`exit 0`, `"nanoda kernel accepts the solution"`, `6h 11m 02s` wall time / `~1,141m` CPU).
  - `con-ron --jobs=8 --verified` (`v4.35.0` external Rust arena kernel): **DECLINED (arena capacity, `exit 2`, NOT rejection)** — parsed and installed all `372,089` records (`66,315,787` persistent expression nodes) in `39.1s`, then hit its `u32` worker scratch arena cap during deep pure-kernel reduction of `Erdos1066.Lower19_72.CertRule.hpath_shard_5` after `2h 00m 48s`.
  - `leanchecker-paranoid` (`-DLEAN_PARANOID=ON`, single-threaded non-mandatory bonus pass): ran `>20h` wall time (`>975m` single-core CPU, `~5.0 GiB` RSS) with zero errors without completing prior to release.
- **Official Palomar Checker Policy & Server Limits (`PalomarRegistry/PalomarSubmission` `e54accd4`, PR #231, 2026-12-05):**
  - Mandatory kernels on official Palomar servers: (1) Lean's kernel inside `lake comparator`, and (2) `con-ron` (pinned from `v4.37.0-rc2`, `--jobs=2`, 1h cap) with `con-leche` (pinned from `v4.37.0-rc2`, 3h cap) as automatic mandatory fallback whenever `con-ron` declines on capacity/timeout. `nanoda_bin` now runs last as an **advisory** checker (30m / 60% RAM cap, 4 threads; capacity or timeout yields a non-retryable warning rather than rejection).
  - Server execution limits (`execution-profiles.json`): repository cap `500 MiB` (this release is `428.93 MiB`); standard GitHub-hosted profile `palomar-standard-v1` (`>= 15 GiB` RAM, `350 min` timeout, `19,800s` / `5.5h` budget); default Palomar server `palomar-namespace-16x32-v1` (`16 vCPU`, `>= 30 GiB` RAM, `350 min` / `5.5h` budget); larger profiles up to `palomar-namespace-32x64-v1` (`64 GiB`, `5.5h`) and operator-dispatched runners `palomar-aws-r7i-16xlarge-v1` (`64 vCPU`, `515 GiB` RAM, `24h` timeout / `23h` budget) and `palomar-baif-c8a-48xlarge-v1` (`192 vCPU`, `215 GiB` RAM, `24h` timeout / `23h` budget).
