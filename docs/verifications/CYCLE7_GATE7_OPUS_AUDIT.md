# Cycle 7 — Gate 7 & Gate 7b Independent Opus Verification Audit

- **Final Verdict (Gate 7b):** **UNCONDITIONAL PASS** (14/14 Gate 7 findings closed; 0 BLOCKER, 0 MAJOR, 0 MINOR; 3,211 Lean build jobs, 0 warnings/errors; 145/145 public theorems in the 3 new Layer-1 modules use standard axioms only — 118 standard + 27 axiom-free pure kernel `decide`)
- **Gate 7 Dispatch:** `ctx_27b0a9e53a05` (`task_c1797fff6101`)
- **Gate 7b Dispatch:** `ctx_807ee6599607` (`task_d6f8208e2be6`)
- **Post-Gate-7b Non-Blocking NIT Polish Applied:** `n-5` (clarified two-sided `L=6` 7-set closure wording in `paper/main.tex` §6.3 and `probe_7_barrier_above_5_19.py`), `O-3` (removed "World-Record" from root `README.md` heading), and `O-4` (added verified MathOverflow URL `https://mathoverflow.net/questions/92883` to `pfender2012` in `paper/references.bib`).

---

# Part I: Gate 7b Final Delta Audit — UNCONDITIONAL PASS

# Cycle 7 — Gate 7b Delta Verification Audit (Opus)

- **Task / dispatch:** `task_d6f8208e2be6` / `ctx_807ee6599607`
- **Scope:** closure of all 14 Gate 7 findings (`/tmp/gate7_opus_audit_report.md`): `M-1`..`M-4`, `m-1`..`m-6`, `n-1`..`n-4`.
- **Method:**
  - Diffed every touched file against my Gate 7 snapshot (`/tmp/gate7_audit/proj`).
  - Ran a clean isolated rebuild in `/tmp/gate7b_audit/proj` (rsync copy with symlinked `.lake/packages`).
  - Ran `#print axioms` on every public theorem in the three new modules.
  - Compiled extra Lean instantiation tests (outside the repo).
  - Ran 40–50-digit `mpmath` checks, re-ran every script and regenerated the figures.
- **Repository files modified by this audit:** none. `git status --short` is the same as at the start.
- **Artifacts:** `/tmp/gate7b_audit/{lake_build.log,axioms.out,invtest.out}`, `/tmp/gate7b_audit/scripts/{fig1_check.py,consts7b.py}`, `/tmp/gate7b_audit/proj/{Gate7bAxioms.lean,Gate7bInvTest.lean}`.

## Verdict: **PASS**

All 14 Gate 7 findings are **closed**. The few new observations below are non-blocking nits and wording suggestions; none affects correctness or the soundness of any claim.

### Closure table

| ID | Gate 7 sev. | Status | Evidence (Gate 7b) |
|---|---|---|---|
| M-1 | MAJOR | **CLOSED** | `x1Lo := 2387237`, i.e. 2.387237 < 2.387237874121770… = ang(w*−s₂)+π/3 (margin 8.74e-7 rad). `yHi = 2387240` > the same value; `x1Hi = 2680081` > 2.6800806459. `cert3_check`, `cert4_check`, `cert12a/b/c_check` pass by pure kernel `decide` (axiom-free). The x₁ domain now has no endpoint gap. |
| M-2 | MAJOR | **CLOSED** | Six new `Plane` theorems plus `cert12a_wstar_sep` lift **every** clause of `checkCert12a/b/c`. Source and destination lists match `certify_5_19_intervals.py` one-to-one, and every parameter domain contains the full geometric range (§2). |
| M-3 | MAJOR | **CLOSED** | Paper Remark 6.1 and the README scope paragraph now list (i) A.1, A.3–A.6; (ii) A.2 applications, A.7–A.12, the strip-angle derivation of Lemma 3.1, Lemma 3.2, Lemma 3.3 outside `Re-sep`, Lemma 3.4 integration (README adds Cert 11), and the 4.1 / 4.2(2)–(4) reductions; (iii) the initial invariant and its round preservation. I found no omission and no overstatement. |
| M-4 | MAJOR | **CLOSED** | The new signature takes `Inv`, `hinv0 : Inv st0`, `hproj : Inv st → Nonempty (DetailedSoundModel X st)`, and `hround_pres` scoped to the leaf's actual non-empty rounds and gated by `Inv`. It is sound (kernel-checked, standard axioms) and non-vacuous: I compiled two instantiations (§3). It can be discharged by a future semantic geometric invariant. Docstring item 5 is softened. |
| m-1 | MINOR | **CLOSED** | Fig. 1 now uses τ = (0,4,30,4,0,0,0)°. In a 40-digit recomputation all 40 drawn edges are exactly unit, the minimum pairwise distance is exactly 1, no pair is closer than 1, every unit pair is drawn, and \|s₂−r₃\| = 1.03260. θ_s = 64° and θ_r = 86° sit at the endpoints of the Lemma 3.2 Step 1 ranges. The committed PDF/SVG are byte-identical to a fresh regeneration. |
| m-2 | MINOR | **CLOSED** | Paper §6.1 and the README now call `lemma_3_1_extra_neighbors_le_two` an abstract buffered-arc lemma taking the outward-arc bounds as hypotheses, and `lemma_4_2_1_deg_Lm13_le_five` a full Euclidean proof. |
| m-3 | MINOR | **CLOSED** | The probe docstring now describes one-sided stall versus two-sided closure accurately. It prints and asserts (4−2)+(4−2)+(4−3)+(4−3) = 6 ≥ 6 (arithmetic restatement). Paper §6.3 mentions two-sided L = 5 (4/15) and L = 6 (7/26). Optional rewording in n-5. |
| m-4 | MINOR | **CLOSED** | The probe prints "96 (5-set N=15: 92, 10-set N=29: 4)", which matches my Gate 7 recount. Paper Wall 1 and the README report 92 + 4 = 96 witnesses in 96 distinct steps, with the 10/(10+28) = 5/19 justification. |
| m-5 | MINOR | **CLOSED** | The "1,020 states / 322,642 pairs" sentence is removed from `paper/main.tex` §5. The tracked `Lower5_19_Cert.lean` docstring still cites it, but there it points to the committed Gate 6 report (O-2). |
| m-6 | MINOR | **CLOSED** | The cap `ext[v] = min(ext[v], max(0, 6 − len(nb[v])))` is applied to all vertices every round. All 14 Wall 3 outcomes are unchanged and identical to my Gate 7 capped run. |
| n-1 | NIT | **CLOSED** | The draft "Wait: … Let us use …" text is gone from the CirclePack docstring; `grep` finds no matches. |
| n-2 | NIT | **CLOSED** | Now reads "closed 4-chromatic rhombus-ring penny graphs R₇, R₁₀, R₁₃, R₁₆". |
| n-3 | NIT | **CLOSED** | `cert8_check` now requires `(ptDistSq iWother iQ2).2 < 543169` (= 0.737²·10⁶) and `(ptDistSq iLm23 iWstar).2 < 90000` (= 0.3²·10⁶). `cert8_D2_Z_pair_overlap` proves `dist rWother rQ2 < 737/1000` and `dist rLm23 rWstar < 3/10` on `Plane`. The true values are 0.7365955 (d² = 0.542573) and 0.2917975 (d² = 0.085146). |
| n-4 | NIT | **CLOSED** | "world-record" is removed from `paper/README_ARXIV.md`. `pfender2012` is now an `@misc` MathOverflow comment ("Small 4-chromatic coin graphs", Apr 2012) rather than the wrong JCTB article. I could not confirm the thread externally (O-4). |

---

## 1. Clean build and axiom audit

- `lake build` in the isolated copy: **"Build completed successfully (3211 jobs)."** (3 min 53 s; exit 0).
- `grep -ciE "warning|error"` on the log returns **0**.
- There are **13** "Built Erdos1066…" lines: the 12 modules plus the root.
- `#print axioms` covered all **145** public theorems/lemmas in `Lower5_19_CirclePack` (14), `Lower5_19_Soundness` (15) and `Lower5_19_Intervals` (116, up from 110). Private helpers are covered transitively through the public theorems that use them.
  - **118** depend on exactly `[propext, Classical.choice, Quot.sound]`.
  - **27** depend on **no axioms**: all `certN_check`, `cert10_box0..13` and `cert12a/b/c_check`, including the updated `cert3/4/8/12*_check`.
  - **0** use `sorryAx`, `Lean.ofReduceBool` or any custom axiom.
- Source grep over `Erdos1066/*.lean` and `Erdos1066.lean` finds no `sorry`, `admit`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` or `axiom` declarations; only docstring mentions.

New or changed declarations checked by name:

| Declaration | Axioms |
|---|---|
| cert3_check, cert4_check, cert8_check, cert12a_check, cert12b_check, cert12c_check | none |
| cert3_D2_Y2a_wstar_before, cert4_D2_Y2a_wstar_after, cert8_D2_Z_pair_overlap | standard three |
| cert12a_wstar_sep, cert12a_x1pin_sep, cert12a_x1_sep, cert12a_y_sep, cert12a_y1_sep | standard three |
| cert12b_left_end_sep, cert12c_right_end_sep | standard three |
| replayTrace_contradiction, all_912_leaves_contradiction, lemma_4_2_1_deg_Lm13_le_five | standard three |

## 2. M-1 / M-2 / n-3 — Intervals module

**M-1.** 50-digit values: ang(w*−s₂)+π/3 = ang(s₂−r₃)−π/3 = 2.387237874121770972…
- `x1Lo/S` = 2.387237 lies **below** it (margin 8.741e-7).
- `yHi/S` = 2.387240 lies above it.
- All other constants were already verified in Gate 7 and are unchanged.
- Certs 3 and 4 and the `x1` parts of Cert 12 now hypothesise `memIv (2387237, 2680081) αx`, which contains the full Python range `[x1_lo, x1_hi]`.

**M-2.** Supporting lemmas:
- `subBoxes_covers`: every θ ∈ [lo, hi] lies in some `subBoxes lo hi n` cell b with lo ≤ b.1 and b.2 ≤ hi. It is proved from `grid_cell_covers`, plus `Int.ediv` bounds for the cell endpoints, which `memPt_moving` / `memPt_ivCosSin` need for their ±60S/64S side conditions.
- `allStrictSep_pair` gives one-pair soundness from `ptDistSq_gt_one`.

Lift theorems checked against `checkCert12a/b/c` and the Python certifier (lines 581–655):

| Theorem | Source | Destinations | Domain ⊇ Python range |
|---|---|---|---|
| `cert12a_wstar_sep` | w* | base strip (15) ++ all 16 lattice points | — |
| `cert12a_x1pin_sep` | x₁ᵖⁱⁿ | base ++ [r₃] ++ 16 lattice points | — |
| `cert12a_x1_sep` | s₂ + e^{iαx} | base∖{t₁} ++ [r₃] ++ 16 lattice points | αx ∈ [x1Lo, x1Hi] ✓ |
| `cert12a_y_sep` | r₃ + e^{iαy} | base ++ lattice∖{(−1,3), (−2,4)} | αy ∈ [yLo, yHi] ✓ |
| `cert12a_y1_sep` | r₃ + e^{iαy1} | base∖{t₃} ++ [s₂] ++ lattice∖{(−1,3), (−1,4), (−2,4), (−2,5), (0,3)} | αy1 ∈ [y1Lo, y1Hi] ✓ |
| `cert12b_left_end_sep` (1) | {w*, x₁, y, y₁} | {p₀ = p₁ − e₀, q₀ = p₀ + ω e₀, p₋₁ = p₀ + e^{iαpm1}} | see below ✓ |
| `cert12b_left_end_sep` (2) | {w*, y₁} | {r₁ = q₁ + e^{iαr1}} | αr1 ∈ [τ₃ + 2π/3, π] ✓ |
| `cert12c_right_end_sep` | {w*, x₁, y, y₁} | {p₇ = p₆ + e₆, q₆ = p₆ + ω e₆, p₈ = p₇ + e₇, q₇ = p₇ + ω e₇, s₅ = q₅ + e^{iαs5}} | see below ✓ |

Domain details:
- **12b:**
  - The Lean e₀ angle is αe0 ∈ [0.585685, 1.047198], which contains Python's τ₃ + τ₁ ∈ [τ₃, π/3].
  - The Lean p₋₁ angle is the absolute angle αpm1 ∈ [2.680079, 6.283186]. Python's absolute angle αe0 + a with a ∈ [2π/3, 5π/3] lies in [αe0 + 2π/3, αe0 + 5π/3] ⊆ [τ₃ + 2π/3, 2π] for every αe0 ∈ [τ₃, π/3], so the Lean range contains it. The decoupling makes the Lean statement stronger.
  - The Lean r₁ range αr1 ∈ [2.680079, 3.141593] contains Python's τ₃ + 2π/3 + f·τ₁ ∈ [τ₃ + 2π/3, π].
- **12c:**
  - The Lean statement takes τ₆ ∈ [0, remHi] and φ = τ₆ + τ₇ ∈ [0, remHi] independently. This contains Python's constrained domain, where τ₆ + τ₇ ≤ π/3 − τ₃ gives φ ∈ [τ₆, π/3 − τ₃].
  - e₆ = e^{−iτ₆} and e₇ = e^{−iφ}, as in Python.
  - The Lean s₅ angle αs5 ∈ [0.585685, 1.047198] contains Python's (π/3 − τ₆) + f·τ₆ ∈ [τ₃, π/3].

The vertex constructions p₀, q₀, p₋₁, r₁, p₇, q₆, p₈, q₇, s₅, x₁, y and y₁ are identical to the Python formulas. Every clause of the three Boolean checks is now consumed by a `Plane` theorem: 12a clauses `.1.1.1.1`, `.1.1.1.2`, `.1.1.2`, `.1.2`, `.2`; 12b `.1` (with the inner p₋₁ loop) and `.2`; 12c `.1` (with the inner φ loop) and `.2`.

**n-3.** The `nlinarith` step from d² ≤ hi/S < 0.737² (and 0.3²) with d ≥ 0 to d < 0.737 (and 0.3) is valid. The Boolean check is kernel-verified.

## 3. M-4 — Soundness signature

```
all_912_leaves_contradiction (Inv : StripState → Prop) (hmem) (hmin) (hinit)
  (hinv0 : Inv st0) (hproj : ∀ st, Inv st → Nonempty (DetailedSoundModel X st))
  (hround_pres : ∀ rd st st', let rdSteps := leaf.trace.filter (stepRound · == rd);
                 !rdSteps.isEmpty → Inv st → replayRound st rdSteps = some st' → Inv st') : False
```

- **Matches the trace semantics.** `replayTrace` (`Lower5_19_Cert.lean:805`) folds over `List.range (maxRd+1)` and applies `replayRound` only to non-empty `rdSteps`. These are exactly the transitions that `hround_pres` covers. The induction proof is kernel-checked.
- **Non-vacuous and dischargeable.** `/tmp/gate7b_audit/proj/Gate7bInvTest.lean` compiles (exit 0) two instantiations:
  - (1) `Inv := Nonempty (DetailedSoundModel X ·)` with `hproj := fun _ h => h`, which recovers the old shape restricted to the leaf's rounds;
  - (2) `Inv := G ∧ Nonempty (DetailedSoundModel X ·)` for arbitrary extra geometric data `G`.

  So a future Layer-2 proof can carry the strip embedding and τ-data inside `Inv`. That was the missing ingredient in Gate 7.
- **Observation O-1 (not a defect).** `hround_pres` must still hold for every `Inv`-state and every non-empty round index of the leaf, not only for the "next" round in order. A future `Inv` therefore has to be a semantic, order-independent invariant ("X soundly realizes `st` with its strip geometry"), not a position-indexed one.
  - This is natural: `replayRound` re-verifies each step's checks against the current `st` (Phase A), so step soundness is local.
  - A position-indexed variant (preservation only along `st0 → st₁ → …`) would be strictly weaker and is optional.

## 4. Scripts and figures (m-1, m-3, m-4, m-6)

**Probe.** `uv run --directory experiments python scripts/probe_7_barrier_above_5_19.py`: exit 0.
- Thresholds: k_max = 5 / 4 and N_max(5) = 14 / 13, as before.
- 86 exact-5/19 leaves (18 forced) across the same 8 buckets.
- 96 dying witnesses (92 + 4).
- The deficit line prints `= 6 >= 6`.
- Wall 3: one-sided L = 5 stalls at 1/4; one-sided L = 6 stalls at 6/23; two-sided L = 5 closes at 4/15 via {p₀, p₂, p₄, p₆}, N = 11; two-sided L = 6 closes at 7/26, N = 19. All identical to my Gate 7 independent and capped runs.

**pytest and lint.** `uv run --directory experiments pytest -v` gives **17 passed** (3.65 s). `python3 paper/lint_latex.py` gives **PASS** (616 lines, 40 labels, 123 references, 8/8 citations, 4 figures, 0 errors).

**Figure 1** (`/tmp/gate7b_audit/scripts/fig1_check.py`, 40 digits, reproducing `make_fig1` exactly):

| Check | Result |
|---|---|
| Turn sums | Στ = 38° < 60°; τ₂ + 2τ₃ + τ₄ = 68° ≥ 60° (Lemma A.11) |
| Points / drawn edges | 23 points; 40 drawn edges, all with \|d − 1\| < 1e-30 |
| Pairwise distances | minimum exactly 1.0; **no pair closer than 1**; no undrawn unit pair |
| Break pair | \|s₂ − r₃\| = 1.0325956 > 1; \|s₂ − q₃\| = \|r₃ − q₂\| = 1.5685 > 1 |
| Lemma 3.2 Step 1 (frame q₂ = 0, e₂ = 1) | θ_s = 64° ∈ (30°, 64°] (endpoint because s₂t₁ ∈ E, so e_L = 1); θ_r = 86° ∈ [86°, 120°) (endpoint because r₃t₃ ∈ E, so e_R = 1) |
| p₋₁ | at 120°: \|p₋₁ − p₀\| = \|p₋₁ − q₀\| = 1; Re(p₋₁) = −½ < ½ (Lemma A.7) |
| Cyclic order around q₂ | q₃ (341°), s₂ (60°), r₂ = t₁ (120°), q₁ (178°) ✓ |

Running `generate_figures.py` in the temporary copy reproduces all eight committed figure files byte-for-byte.

## 5. Consistency (M-3, m-2, m-5, n-1, n-2, n-4)

- `paper/main.tex`:
  - Remark 6.1 (l.409) has the full (i)/(ii)/(iii) bridge.
  - §6.1 bullets (l.401–404) describe CirclePack, Soundness ("conditional trace-scoped … induction") and Intervals ("Certs 1–10 and all clauses of Cert 12a/b/c … as Euclidean theorems") accurately.
  - §4(ii) (l.300, "every single certificate (Certs 1–10 and 12) directly on ℝ²") is now true.
  - Lemma 4.2(3) "< 0.737" now matches the Lean bound.
  - §5 (l.387) no longer cites the /tmp-only count. l.397 wording is fixed.
  - The paper never introduces a "Cert 11" (Lemma 3.4 is closed-form there), so its Remark omitting "Cert 11" while the README includes it is consistent.
- `README.md`:
  - The module table and scope paragraph match the paper.
  - The probe bullet now lists 92 + 4 = 96, the one-sided stalls, the two-sided closures and the deficit.
- `paper/README_ARXIV.md`: "improved lower bound"; no residual overclaims.
- `paper/references.bib`: the `pfender2012` `@misc` entry is well formed and cited (lint 8/8).

## 6. New observations (all non-blocking)

| ID | Severity | Note |
|---|---|---|
| n-5 | NIT | Paper §6.3 Wall 3 and the probe docstring say the two-sided closures "match short intervals already excluded by Lemma A.5". That holds for L = 5 (D = 6, |S| = 4, which is A.5's own S) and for L = 6 **only at c = 5/19**. For L = 6, A.5's set {p₀, p₂, p₄, p₆, p₈} needs |S| = 5, which fails for c > 5/19 (N_max(5) = 13 < 14). The probe's 7/26 closure uses a different 7-set {p₀, p₃, p₆, p₈, q₁, q₄, t₂}. Suggested wording: "…close directly (4/15 for L = 5; 7/26 for L = 6 via a 7-set), so they pose no barrier". |
| O-1 | Observation | As in §3, the `Inv` in M-4 must be order-independent. This is fine and natural; a position-indexed variant is optional. |
| O-2 | NIT | The tracked `Lower5_19_Cert.lean` (unchanged since `9a4c69f`) still cites "1,020 replay states / 322,642 pairs" (l.279, pointing to the committed Gate 6 report). Its module scope docstring (l.31–39) still says the forcing semantics and Certs 1–12 enter only through `SoundModel`. That is now an **understatement** relative to the Cycle 7 modules, not an overclaim; a cross-reference to CirclePack, Soundness and Intervals would help. |
| O-3 | NIT | The root `README.md` heading (l.19, pre-existing and tracked) still says "New World-Record Lower Bound". Gate 7 n-4 targeted `README_ARXIV.md`, which is fixed. Consider matching the README. |
| O-4 | NIT | I could not independently confirm the `pfender2012` MathOverflow metadata (thread title, April 2012): mathoverflow.net is not crawlable from this environment, erdosproblems.com returned 403 in Gate 7, and web search did not surface the thread. Wikipedia's "Penny graph" article does show a 4-chromatic 11-vertex penny graph. Recommend adding the MathOverflow URL (question/answer id) to the `@misc` entry for verifiability. |

## Reproduction

```bash
cd /tmp/gate7b_audit/proj
lake build                                   # 3211 jobs, 0 warnings/errors
lake env lean Gate7bAxioms.lean              # 145 entries: 118 standard, 27 axiom-free
lake env lean Gate7bInvTest.lean             # M-4 instantiations compile
cd /Users/mingyu/erdos-1066
uv run --directory experiments python /tmp/gate7b_audit/scripts/consts7b.py
uv run --directory experiments python /tmp/gate7b_audit/scripts/fig1_check.py
uv run --directory experiments python scripts/probe_7_barrier_above_5_19.py
uv run --directory experiments pytest -v && python3 paper/lint_latex.py
```

---

# Part II: Gate 7 Initial Audit — CONDITIONAL PASS (Baseline Finding List)

# Cycle 7 — Gate 7 Final Independent Audit (Opus)

- **Task / dispatch:** `task_c1797fff6101` / `ctx_27b0a9e53a05`
- **Base:** `9a4c69f` (`v2.0-lean4-suite`) plus the uncommitted Cycle 7 delta (3 new Lean modules, updated `Erdos1066.lean`, `README.md`, `docs/RESEARCH_PROTOCOL.md`, `experiments/scripts/probe_7_barrier_above_5_19.py`, `paper/`, `docs/debates/CYCLE7_ABDUCTION_DEBATE.md`)
- **Repository files modified by this audit:** none. `git status --short` is the same before and after. All builds and experiments ran in `/tmp/gate7_audit/` (an rsync copy with symlinked `.lake/packages`) or as read-only commands.
- **Audit scripts and logs:** `/tmp/gate7_audit/scripts/`, `/tmp/gate7_audit/lake_build.log`, `/tmp/gate7_audit/axioms.out`, `/tmp/gate7_audit/x1fix/`

## Verdict: **CONDITIONAL PASS**

The three new Lean modules build cleanly. Every theorem in them uses only the standard axioms. The mathematics I checked in CirclePack, Soundness and Intervals is correct as stated, and no top-level claimed theorem is false. The barrier numbers and the paper's leaf table reproduce exactly. Pytest passes 17/17 and the linter passes.

The condition is one real coverage defect in the Lean interval certificates (M-1, `x1Lo` is not a lower bound; the one-line fix is verified to build). There are also three documentation/scope overclaims (M-2 to M-4) that must be corrected before tagging. **No BLOCKER:** the paper's actual proof relies on the Python `mpmath.iv` certifier, which uses the correct endpoint and is unaffected.

| ID | Severity | Summary |
|---|---|---|
| M-1 | **MAJOR** | `x1Lo = 2387238` is **above** the true lower endpoint 2.38723787412… rad (by 1.26e-7 rad). The Lean Certs 3, 4 and the Cert 12 `x1` checks miss a sliver of the `x1` domain. Fix `x1Lo := 2387237`; I verified it compiles with all `decide` checks passing. |
| M-2 | **MAJOR** | Cert 12 is only partly lifted to `Plane`. Only `cert12a_wstar_sep` (the `w*` clause) has a Euclidean theorem. The other 12a clauses (`x1_pinned`, `x1`, `y`, `y1`) and all of 12b/12c are bare Boolean `decide` facts. README and paper say "all Class II certificates (Certs 1–10 & 12) directly on ℝ²". |
| M-3 | **MAJOR** | The new "remaining unformalized bridge" list (README scope paragraph and paper Remark 6.1) omits many unformalized parts: A.2 applications, A.7–A.12, Lemma 3.1 geometry, Lemma 3.3 except the `Re-sep` core, the Lemma 4.1/4.2 geometric reductions, D1/Cert 11, and construction of the initial `DetailedSoundModel`. `Lower5_19_Cert.lean`'s own scope docstring still lists the broader, correct set. |
| M-4 | **MAJOR** | `hround_pres` in `replayTrace_contradiction` / `all_912_leaves_contradiction` is quantified over **all** `StripState`s and step lists. `DetailedSoundModel` carries no strip geometry, so it is very likely not dischargeable for any concrete `X`. "Round-refresh preservation" therefore cannot be closed just by proving that hypothesis. The module docstring item 5 also overclaims ("derive `False` on any 5/19-minimal counterexample"). |
| m-1 | MINOR | Fig. 1 draws an impossible configuration: \|s₂ − r₃\| = 0.6015 < 1, τ₂+2τ₃+τ₄ = 40° < 60° (violates Lemma A.11), and the edge p₋₁q₀ is drawn with length √2. A valid choice is τ = (0, 4°, 30°, 4°, 0, 0, 0). |
| m-2 | MINOR | Paper §6.1 says CirclePack gives "full Euclidean neighbor-count proofs for Lemmas 3.1 and 4.2(1)". The Lemma 3.1 version **assumes** the extras lie in an arc; it does not derive that from the strip geometry. |
| m-3 | MINOR | The probe script's docstring says it "verifies" the Wall 3 deficit 2+2+1+1 = 6, but no code computes it. The docstring also calls the two-sided runs a "stall", yet the script's own output shows they **close** (L = 5 at 4/15; L = 6 at 7/26). The paper correctly explains the L = 5 two-sided case but does not mention two-sided L = 6. |
| m-4 | MINOR | The Wall 1 count is correct but incomplete. Besides the 92 witnesses with \|S\| = 5 and N = 15, **4** witnesses with \|S\| = 10 and N = 29 also die for every c > 5/19 (96 dying witnesses in 96 steps). |
| m-5 | MINOR | The paper cites "exact state-for-state identity across all 1,020 states and 322,642 vertex pairs". That check exists only as a `/tmp` script from the Gate 6 audit and is not in the repository or the arXiv package. |
| m-6 | MINOR (no impact) | `simulate_flat_strip` over-counts `ext` for a few vertices (e.g. q_{qm+1} gets degree 7). I re-ran it with `ext` capped at 6 − known degree for every vertex: **all 14 outcomes are unchanged.** |
| n-1 | NIT | `Lower5_19_CirclePack.lean:485` docstring contains draft text ("Wait: … Let us use …"). |
| n-2 | NIT | `paper/main.tex:397` says "closed 4-vertex rhombus rings R₇, R₁₀, R₁₃, R₁₆". These are 4-**chromatic** rhombus-cycle graphs, not 4-vertex graphs. |
| n-3 | NIT | `x1Lo` comment "`< 136.7787 deg`" is false (see M-1). Lean Cert 8 uses `< 1` thresholds where the paper states `< 0.737` / `< 0.30`. That is enough logically, but it is not a re-certification of the stated numbers. |
| n-4 | NIT | `paper/README_ARXIV.md` says "world-record". I could not verify the bibliography metadata externally (erdosproblems.com returned HTTP 403); please double-check the `pfender2012` entry (title, journal, year). |

---

## Pillar 1 — Lean modules

### 1.1 Clean isolated build

- An rsync copy at `/tmp/gate7_audit/proj` (no `.lake` build artifacts; packages symlinked) ran `lake build`: **"Build completed successfully (3211 jobs)."** Wall time was 4 min 04 s. The longest modules were `Lower5_19_Cert` (218 s) and `Lower5_19_Intervals` (36 s).
- `grep -ciE "warning|error"` on the log returns **0**.
- 12 modules plus the root `Erdos1066`: Defs, Pollack, G11, Upper6_19, PachToth, RhombusImpossibility, Lower5_19_Analytic, Lower5_19_CertData, Lower5_19_Cert, Lower5_19_CirclePack, Lower5_19_Intervals, Lower5_19_Soundness.
- No `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `ofReduceBool` or `axiom` declarations appear in the three new modules or in `Erdos1066.lean`. The only hits are docstring mentions.

### 1.2 `#print axioms` on every theorem/lemma in the three new modules

`/tmp/gate7_audit/scripts/Gate7Axioms.lean` contains 139 declarations: CirclePack 14, Soundness 15, Intervals 110. It was run with `lake env lean` (exit 0).

- **112** depend on exactly `[propext, Classical.choice, Quot.sound]`.
- **27** depend on **no axioms**: every `certN_check`, `cert10_box0..13` and `cert12a/b/c_check` (pure-kernel `decide`).
- **0** nonstandard axioms. No `sorryAx`, `Lean.ofReduceBool` or custom axioms.

### 1.3 `Lower5_19_CirclePack.lean` — correct

- `unitAngle u = if 0 ≤ u.y then arccos u.x else 2π − arccos u.x` lies in `[0, 2π)`. The edge cases are handled correctly:
  - u = (1, 0) gives 0.
  - u = (−1, 0) gives π via the `y ≥ 0` branch.
  - y < 0 with x → 1 approaches 2π but never reaches it, because `arccos x > 0` when x < 1.
- `cos/sin_unitAngle` and `unit_eq_of_unitAngle_eq` give a genuine bijection with the unit circle.
- `unitAngle_gap_ge_pi_div_three`, `unit_circle_arc_packing` ((|V| − 1)·π/3 ≤ b − a) and `unit_circle_card_le_six` are correct, including the wrap-around gap.
- `deg_six_forces_hexagon`: six ≥1-separated unit neighbours have all gaps exactly π/3, so the set is the regular hexagon based at any one neighbour. Correct.
- `lemma_3_1_extra_neighbors_le_two` is an abstract buffered-arc lemma with the arc hypothesis **assumed** (see m-2).
- `lemma_4_2_1_deg_Lm13_le_five` is a genuine Euclidean proof. It needs only r₃, w* ∈ X, which is *stronger* than documented.
- Only the docstring nit n-1.

### 1.4 `Lower5_19_Soundness.lean` — correct, but the bridge is over-quantified (M-4)

- `DetailedSoundModel` (`verts_some`, `verts_inj`, `sel_sub`, `nb_sub`, `sep_nonadj`, `extSet`/`ext_sub`/`ext_card`, `nb_cover`, `lemC_overlap`, origin/e₁ frame, `coord_eq`, `atCoord_eq`, `lattice_nb`) is satisfiable by honest configurations, so it is non-vacuous. Nothing in it is circular.
- `detailed_nb_upper` derives `nb_upper` from the per-vertex cover. The `pairSaving` (Lemma C) zero-slack accounting uses `lemC_overlap` correctly.
- `detailed_force_exact_cover`, `tight_six_forces_deg_six` and `tight_six_forces_eisenstein_sites` are correct:
  - The occupied sites, the flank-free symbolic flanks and `extSet` are pairwise disjoint subsets of the unit neighbours, with total size 6. Since the unit-neighbour count is at most 6 (`unit_circle_card_le_six`), the degree is exactly 6.
  - Hexagon pinning from one occupied site then gives all six Eisenstein sites.
- **M-4.** `replayTrace_contradiction` (l.1072) and `all_912_leaves_contradiction` (l.1138) take
  `hround_pres : ∀ st st' rdSteps, DetailedSoundModel X st → replayRound st rdSteps = some st' → Nonempty (DetailedSoundModel X st')`.
  - The quantifier ranges over **every** strip state and step list, not only the states reached from `st0` along `leaf.trace`.
  - `replayRound` adds separations and lattice sites whose justification is geometric: Lemma 3.3 B-sep/Re-sep and flat-vs-nonflat rules, the Cert 12 D2 specials, and the (−1,1)/(R−L+1,1) caps. These need the τ-parameters, which `DetailedSoundModel` does not record.
  - So for an arbitrary `st` the new `sep_nonadj` (and `verts_inj` for new sites) obligations cannot be derived. As stated, the hypothesis is almost certainly unprovable for any concrete counterexample `X`.
  - The theorem is a correct conditional, but it is not the stated bridge. The README's description of the remaining step as "round-refresh `DetailedSoundModel` preservation" understates what is missing.
  - **Fix:** restrict preservation to the actual rounds of `leaf.trace`, and carry a geometric invariant (strip embedding and τ-data) inside the model. Also soften docstring item 5.

### 1.5 `Lower5_19_Intervals.lean` — arithmetic sound; one domain defect (M-1); partial Cert 12 lift (M-2)

**Arithmetic kernel (all correct):**
- `divFloor`/`divCeil` via `Int.ediv` are valid for negative numerators (positive divisor).
- `ivMul` takes min/max over the four products. `ivSq` handles the interval straddling 0. `ivClampUnit` is only used for reals in [−1, 1]. `memIv_*` and `memPt_*` are sound.
- `ivCosSinSmall` uses the Taylor error bounds from Mathlib's `Real.cos_bound`/`Real.sin_bound` (valid for |x| ≤ 1) on x/64. `ivDoubleAngle` is applied 6 times. `ivCosSin` uses a midpoint plus 1-Lipschitz radius. These are valid for |q| ≤ 64S, and every call site proves −60S ≤ lo, hi ≤ 60S.
- `checkCover`, `cert_cap0_of_cover` and `cert_cap_of_cover` are correct: [0, lo] and [hi, twoPiHi] are covered by blocker discs, and hi − lo < cap·pi3Lo < cap·π/3 gives |U| ≤ cap through `unit_circle_arc_packing`. `twoPiHi > 2π` and `pi3Lo < π/3` are proved.
- `checkPairGrid`/`grid_cell_covers` give a correct ceil/floor subdivision that covers [lo, hi].
- `cert_pair_overlap_of_cover` is correct:
  - Each width is < 2·pi3Lo, so each set has ≤ 2 neighbours.
  - If one width is < pi3Lo, its set has ≤ 1, so the union has ≤ 3.
  - Otherwise, if |U₁ ∪ U₂| ≥ 4 then both sets have exactly 2 elements and are disjoint. The Eastmost point of U₁ lies in [l₁, u₁ − pi3Lo] (because the other angle is ≥ e + π/3 ≥ e + pi3Lo/S). The Westmost point of U₂ lies in [l₂ + pi3Lo, u₂]. The grid shows these two points are at distance < 1, a contradiction.
  - All arcs lie in [0, twoPiHi], so there is no wrap-around issue.

**Constants (50-digit `mpmath`, `/tmp/gate7_audit/scripts/consts.py`):** τ₃ = atan2(√11, 5) = 2·asin(1/(2√3)) = 0.585685543457…, and \|s₂ − r₃\| = 1 exactly.

| const | value/10⁶ | true | role | ok? |
|---|---|---|---|---|
| yLo | 2.094395 | 2π/3 = 2.0943951024 | lo | ✓ |
| yHi | 2.387240 | ang(s₂−r₃) − π/3 = 2.3872378741 | hi | ✓ |
| **x1Lo** | **2.387238** | ang(w*−s₂) + π/3 = **2.3872378741** | lo | **✗ (+1.26e-7)** |
| x1Hi | 2.680081 | ang(t₁−s₂) − π/3 = 2.6800806459 | hi | ✓ |
| y1Lo / y1Hi | 1.047197 / 1.340042 | π/3 / 1.3400403229 | lo/hi | ✓ |
| r1Lo / r1Hi | 2.680080 / 3.141593 | τ₃+2π/3 = 2.6800806459 / π | lo/hi | ✓ |
| iTau3 | [0.585685, 0.585686] | 0.5856855435 | encl. | ✓ |
| remHi | 0.461513 | π/3 − τ₃ = 0.4615120077 | hi | ✓ |
| pi3Lo/pi3Hi, twoPiHi, ivPi, ivSq3, ivSq11 | — | — | encl. | ✓ |
| iTau3.1 + 2·pi3Lo (12b) | 2.680079 | τ₃ + 2π/3 | lo | ✓ |

**M-1 detail.**
- The Python certifier uses `x1_lo = (ang_w_from_s2 + π/3).a` = 2.38723787412…, which is correct.
- Lean rounds this to the nearest 10⁻⁶ instead of flooring, so `cert3_D2_Y2a_wstar_before`, `cert4_D2_Y2a_wstar_after` (hypothesis `memIv (x1Lo, x1Hi) αx`) and the `x1Pts` clauses of `checkCert12a/b/c` leave α_x ∈ [2.3872378741, 2.387238) uncovered.
- That open sliver belongs to Branch Y2a, where x₁ is strictly non-adjacent to w*. Only the single endpoint itself is the pinned Y2b case.
- The Lean theorems remain *true*, but they do not cover the domain the paper says they cover.
- **Verified fix:** in `/tmp/gate7_audit/x1fix/` I changed only that line to `2387237` and ran `lake env lean` on the whole module (30 s). Exit 0 with no output: every `decide` (Certs 3, 4, 12a/b/c) still passes. Please also fix the comment.

**Certs 1–10 versus `certify_5_19_intervals.py`:** blockers, caps and centres match one-to-one.
- Cert 1: s₂ with [q₂, t₁, r₃, L₋₁,₃, y]; cap 1.
- Cert 2: L₋₁,₃ with [r₃, t₃, L₀,₃, L₋₁,₄, s₂, y]; cap 1.
- Cert 3: w* with [s₂, r₃, L₋₁,₃, x₁]; cap 2. Cert 4 adds L₋₂,₄; cap 1.
- Cert 5: x₁ᵖⁱⁿ with [s₂, w*, t₁, q₂, r₃]; cap 3.
- Cert 6a: w* with [s₂, r₃, x₁ᵖⁱⁿ, L₋₁,₃]; cap 2. Cert 6b adds L₋₂,₄; cap 1.
- Cert 7: t₁ with [q₁, q₂, r₁(α), s₂, x₁ᵖⁱⁿ, w*]; cap 1. Python's 2D (τ₁, f) domain maps exactly onto α ∈ [τ₃+2π/3, π] ⊆ [r1Lo, r1Hi].
- Cert 8: pair (s₂: [q₂, t₁, r₃]; r₃: [q₃, t₃, s₂]), plus \|w_other − q₂\| < 1 and \|L₋₂,₃ − w*\| < 1.
- Cert 9: t₃ with [q₃, q₄, r₃, t₄, L₀,₃, y₁]; cap 0.
- Lean uses different subdivision and fuel parameters than Python, which is immaterial. Cert 11 (D1 bonus) is not in Lean, consistent with the "Certs 1–10 & 12" wording.

**Cert 10 (Lemma C) 2D reduction — exact:**
- The Lean frame matches Python: q₃ = −1+ω, q₄ = ω, t₃ = −1+2ω, r₃ = −2+2ω, q₅ = 1 + ω e^{−iτ₅}, t₄ = q₄ + ω e^{−iτ₅}, s₅ = q₅ + e^{iθ}. Blockers are t₃: [q₃, q₄, r₃, t₄] and t₄: [q₄, q₅, t₃, s₅].
- Python's angle θ = (π/3 − τ₅ − τ₆) + f(τ₅ + τ₆) ranges over [π/3 − τ₅ − τ₆, π/3]. Over all admissible τ₆ ≤ π/3 − τ₃ − τ₅ this is exactly [τ₃, π/3] for every τ₅. So the projection of the 3D domain is exactly [0, π/3 − τ₃] × [τ₃, π/3] ⊆ [0, remHi] × [iTau3.1, pi3Hi].
- The 14 boxes tile the domain with no gaps. τ₅ breakpoints: 0, 115378, 230756, 288445, 346134, 403823, 432668, 461513. θ breakpoints: 585685, 643374, 701063, 816441, 1047198.
- `cert10_lemma_C_pair_overlap` case-splits over exactly these cells, so coverage is kernel-checked in any case. Every box has widths in (pi3Lo, 2·pi3Lo).

**Cert 12:**
- *Booleans versus Python (equivalent or stronger):*
  - 12a has the same source/destination lists: base strip ± t₁/t₃, + r₃ / + s₂, the 16 lattice points, and the y/y₁ lattice exclusions.
  - 12b decouples the p₋₁ angle to [τ₃+2π/3, 2π] for every e₀ box. This contains Python's [α_{e0}+2π/3, α_{e0}+5π/3] for every α_{e0} ∈ [τ₃, π/3]. The r₁ range [τ₃+2π/3, π] is also covered.
  - 12c decouples φ = τ₆+τ₇ ∈ [0, remHi], which is a superset, and uses s₅ ∈ [τ₃, π/3].
- *M-2 — missing lifts:*
  - Only `cert12a_wstar_sep` proves a `Plane` statement (`∀ d ∈ base ++ lattice, 1 < dist rWstar d`).
  - There is no `subBoxes` covering lemma and no Euclidean theorem for `x1_pinned`, `x1`, `y`, `y1` (12a) or for any 12b/12c clause.
  - `allStrictSep_sound` and `grid_cell_covers` already exist, so the lifts are mechanical: add a `subBoxes` cover lemma and four or five theorems mirroring `cert12a_wstar_sep`.
  - Until then, README ("re-certifying all Class II lemmas (Certs 1–10 & 12) directly on `Plane`") and paper §4(ii) and §6.1 overclaim for Cert 12.

### 1.6 Scope statement (M-3)

The new README scope paragraph and paper Remark 6.1 say the remaining bridge is "Layer-2 planar outer-face topology (A.1, A.3–A.6) together with Lemma 3.2 and round-refresh `DetailedSoundModel` preservation". A grep of every declaration in `Erdos1066/` shows that the following have **no** Lean counterpart either:
- A.7 (base-strip separations) and A.8–A.12 (second-layer neighbours, t_i formula and adjacency equivalences, break convexity, turn inequalities, single break).
- The geometric derivations behind Lemma 3.1 (only the angular inequality and an assumed-arc packing lemma exist) and A.2 applications.
- Lemma 3.3 B-sep and flat-vs-nonflat separations (only the `lemma_3_3_re_sep` core).
- The Lemma 4.1 and Lemma 4.2(2)–(4) reductions from the strip configuration to the certified parameter boxes (branch exhaustiveness, angle ranges, w* forcing).
- D1 neighbour-count integration and Cert 11.
- Construction of `M0 : DetailedSoundModel X st0` from a counterexample.

`Lower5_19_Cert.lean`'s module docstring still lists the correct broader set ("Appendix A except A.2, Lemma 3.2, Lemma 3.3 flat-vs-nonflat, Lemma 4.1, 4.2(2)–(4), forcing semantics, SoundModel preservation"). The repository now contradicts itself. Paper §6.1, Remark 6.1 and the README should list the full residual set. The paper's headline statement — that Theorem 1.1 is **not** an end-to-end Lean theorem — remains honest.

---

## Pillar 2 — Barrier probe (`probe_7_barrier_above_5_19.py`)

The script ran in 0.22 s. I recounted everything independently with `/tmp/gate7_audit/scripts/wall.py` and `table.py`. Certificate SHA-256 `c86579204c23d2fb1453a9420be16fb5c4e679745c2fa65dd3b54955252c9545` ✓.

**Wall 1 ✓ (with m-4):**
- k_max = 5 at 5/19 and k_max = 4 for 19/72, 14/53, 9/34, 13/49 and 4/15.
- N_max(5) drops from 14 to 13 for c > 5/19.
- The witness distribution over 256 steps (268 witnesses, since 12 steps carry both s₂ and r₃ witnesses) is: (4,12)×40, **(5,15)×92**, (6,17)×16, (7,20)×30, (8,23)×78, (9,26)×8, **(10,29)×4**.
- The witnesses that die for every c > 5/19 are exactly those with 5(N−1) = 14|S|: the 92 five-sets **and** the 4 ten-sets (96 witnesses, in 96 distinct steps). The others survive just above 5/19.

**Wall 2 ✓:**
- 86 leaves sit at exactly 5/19: 68 at Round 0 and 18 forced.
- They fall into 8 buckets: h=1 (16), Zt_a (4), Zt_b (2), h=2 sr=1 eL=F eR=T (16), h=2 (1,1) direct/Lemma C (8), h=3 (1,0) (16), h=3 (1,1) (16), h=4 (8).
- The 18 forced leaves are:
  - all 12 forced leaves of the rigid h = 3 bucket (`h=3 sr=1 eL=T eR=T`, z ∈ *1101** ∪ *11001*);
  - the 4 rigid h = 2 Zt leaves with z = *101110 (two each in Zt_a and Zt_b);
  - the 2 Zt_a leaves with z = *101111 (10/38 = 5/19), which the paper covers with "including".

**Wall 3 ✓ (with m-3, m-6):**
- One-sided L = 5 (q₁..q₃ or q₁..q₄ exact) stalls at 1/4 after 2 rounds, at both 9/34 and 4/15.
- One-sided L = 6 stalls at 6/23.
- Two-sided L = 5 closes through {p₀, p₂, p₄, p₆} with N = 11 (ratio 4/15). I checked that neighbourhood union by hand. The paper's parenthetical about this case is accurate.
- Two-sided L = 6 closes at 7/26 (not mentioned in the paper).
- Re-running with `ext` capped at 6 − known degree for every vertex (`probe_capfix.py`) leaves all 14 outcomes identical.
- Deficit check against Lemma A.3 (Σ(4−j)D_j ≥ 6): (4−2)+(4−2)+(4−3)+(4−3) = 6 meets the necessary condition, so no contradiction arises and the chord cannot be excluded, as the paper says. N_max(m) = 3m − 2 at 9/34 for m = 6..9 ✓. This is hand arithmetic; the script does not compute it.

---

## Pillar 3 — Paper and README

- `python3 paper/lint_latex.py`: **PASS** (616 lines, 40 labels, 114 refs, 8/8 bib entries cited, 4 PDF figures, 0 errors).
- `uv run --directory experiments pytest -v`: **17 passed** in 3.23 s.
- There is no `pdflatex` here, so the LaTeX was reviewed by reading.
- **Table 5.1 versus `cert_5_19.json`:** exact match on every row: leaves, Round-0 count, forced count, forced z-patterns, round counts, ratio sets, and the totals 912 / 860 / 52 / 256 steps / max 4 rounds / max \|S\| = 11.
- **Paper versus `docs/PROOF_5_19.md`:**
  - §§2–5 and Appendices A/B follow the proof document statement by statement.
  - Numeric spot-checks all agree: 1.8594, 1.242, 0.737, 1.2420, 0.039, 70,579, 0.2918, 0.292, 16.7787°, 2.001, 321 boxes, 33.557°, 26.44°, 384 = 128 + 4×64, 912 = 128 + 64 + 64 + 5·64 + (4·64 + 56 + 8·3).
  - I re-derived the angle algebra in Lemmas 2.1, 2.2, 3.1, 3.4 and A.3–A.6 while reading and found no sign or index errors.
- **§6.2 Pach–Tóth:** M = 1940987, K = 3M = 5822961, D = 12916956, the 120 + 256 checks, ⟨Tᵐq − p, τ⟩ ≥ 16 ≥ ‖τ‖, the ψ potential and the formula 5⌊n/16⌋ + 1 + (n mod 16) all match `PachToth.lean`.
- **§6.3:** the numbers 92, 86, 68, 18, 1/4, 6/23, 4/15 and 6 match the probe; see m-3 and m-4 for nuance.
- **Figures:**
  - fig4: the B₁₆ coordinates are identical to `b16Coord`. The figure's glide map reproduces `b16Coord1` with error 9e-41. Three blocks have minimum distance exactly 1 and 86 unit edges. The G₁₁ coordinates are identical to `g11Coord` (19 unit edges, minimum distance 1).
  - fig3: exact ℚ(√3, √11) frame, with an assertion of \|L₋₂,₃ − w*\| = √(2 − √(11/3)).
  - fig2: r₄ is solved by bisection, and the asserts confirm \|r₄ − L*\| > 1 and \|w₁ − r₄\| < 1.
  - fig1 is invalid as drawn (m-1).
- **§6.1 / Remark 6.1 / README:** M-2, M-3, M-4, m-2 and n-2 apply. The statement that Theorem 1.1 is "not yet an end-to-end Lean theorem" is correct and prominent.

---

## Required before tagging (the conditions)

1. **M-1:** set `x1Lo := 2387237` and fix its comment. Already verified to compile.
2. **M-2:** either add the `Plane` lift theorems for the remaining Cert 12a clauses and for 12b/12c, or change the README and paper wording to "Certs 1–10 and the w* part of Cert 12 on ℝ²; remaining Cert 12 clauses as kernel-checked interval predicates".
3. **M-3:** replace the residual-bridge list in the README and paper Remark 6.1 with the full list in §1.6, consistent with the `Lower5_19_Cert.lean` docstring.
4. **M-4:** reword the Soundness docstring item 5 and the scope text. Preferably restate `hround_pres` as preservation along the leaf's own trace with a geometric invariant.
5. Recommended: m-1 (regenerate Fig. 1 with τ = (0, 4°, 30°, 4°, 0, 0, 0), giving \|s₂ − r₃\| = 1.0326, and p₋₁ at 120° if the p₋₁q₀ edge is meant to be drawn), m-2 to m-5, and the NITs.

## Reproduction

```bash
# isolated build + axioms
cd /tmp/gate7_audit/proj && lake build && lake env lean /tmp/gate7_audit/scripts/Gate7Axioms.lean
# x1Lo fix test (copy the file into the temporary project first)
lake env lean Erdos1066/Lower5_19_Intervals_x1fix.lean   # exit 0
# constants, Wall 1/2 recount, table, capped probe, figures
cd /Users/mingyu/erdos-1066
uv run --directory experiments python /tmp/gate7_audit/scripts/consts.py
uv run --directory experiments python /tmp/gate7_audit/scripts/wall.py
uv run --directory experiments python /tmp/gate7_audit/scripts/table.py
uv run --directory experiments python /tmp/gate7_audit/scripts/probe_capfix.py
python3 /tmp/gate7_audit/scripts/fig1.py
uv run --directory experiments python /tmp/gate7_audit/scripts/fig4.py
python3 paper/lint_latex.py && uv run --directory experiments pytest -v
```
