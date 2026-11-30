# Cycle 8 — Gate 8C Final Independent Adversarial Audit (Opus)
## End-to-end Lean 4 proof of `g(n) ≥ ⌈5n/19⌉` (Pillar III + `Erdos1066.lower_5_19` + Track A sync)

**Verdict: PASS.** 0 BLOCKER, 0 MAJOR, 0 MINOR, 4 NIT.

- **Independence: L2.** Same model family as the proposer, fresh audit context. I did not read the proposer's proofs before checking the statements. An L3 check (different kernel or model family) is not available; the closest substitute is the `leanchecker` kernel replay in §1.4.
- **Oracle: deductive.** Lean `leanprover/lean4:v4.33.1`, Mathlib `0df444a360ea` (`v4.33.1`), pinned in `lean-toolchain` / `lake-manifest.json`, both unchanged since `7e893ee`. Axiom allowlist: `[propext, Classical.choice, Quot.sound]`. `statement_amendments` = 0 relative to `Erdos1066/Defs.lean`.
- **Scope.** The working tree on top of `7e893ee` as of this audit:
  - 5 new Pillar III modules: LatticeFlank, Invariant, Preservation, Steps, Main;
  - the root import file `Erdos1066.lean`;
  - docstring-only edits to `Lower5_19_Cert` / `Lower5_19_Analytic`;
  - the Track A documents and bundles.
- **Repository files modified by this audit:** none (`git status --short` is unchanged). All builds and checks ran in an rsync copy at `/tmp/gate8c_audit/proj` with no project `.lake/build`, only `.lake/packages` symlinked.
- **Artifacts:**
  - `/tmp/gate8c_audit/lake_build.log`, `axioms.out`, `sanity.out`, `leanchecker*.out`, `deepmind_1066.lean`, `udpg.lean`
  - `/tmp/gate8c_audit/proj/Gate8cAxioms.lean`, `/tmp/gate8c_audit/proj/Gate8cSanity.lean`

Evidence tags: **[V]** = checked first-hand in this audit (as of 2026-11-30 UTC, with the scope stated); **[L]** = reported by others and not re-checked here.

---

## 1. Build, hygiene and axioms

### 1.1 Clean isolated build [V]
- `lake build`: **"Build completed successfully (3223 jobs)"**, exit 0, 7 min 09 s.
- `grep -ciE "warning|error"` on the log returns **0**.
- 25 "Built Erdos1066…" lines: 24 modules plus the root.
- Pillar III build times: LatticeFlank 10 s, Invariant 7.7 s, Preservation 8.4 s, Steps 17 s, Main 39 s (the latter runs the 19 `decide` well-formedness proofs).

### 1.2 Diff discipline [V]
- `git diff 7e893ee -- Erdos1066/Defs.lean` is **empty**. `Defs.lean` has a single commit in its history (`10066d3`, project initialisation), so there has been no definition drift at any point.
- `git diff 7e893ee -- Erdos1066/Lower5_19_Cert.lean Erdos1066/Lower5_19_Analytic.lean` touches **only the module docstrings**: the "Formalization Scope" paragraphs. There are zero code changes.
- `lean-toolchain`, `lake-manifest.json` and `lakefile.toml` are unchanged.

### 1.3 Hygiene grep [V]
- Over all 24 `Erdos1066/*.lean` files plus `Erdos1066.lean`, searching for `sorry`, `admit`, `native_decide`, `axiom`, `ofReduceBool`, `implemented_by`, `unsafe`, `unsafeCast`, `trustCompiler` and `@[extern]`, the **only hits are docstrings** (e.g. "zero `sorry`", and the Soundness docstring's word "axiom").
- The only `set_option`s are `maxRecDepth` / `maxHeartbeats` (Cert, Intervals, Main, PolygonalJordan, PolygonAngleSum). These are resource limits and do not widen the trusted base.

### 1.4 `#print axioms` and kernel replay [V]
**`#print axioms`.** `Gate8cAxioms.lean` covers the 3 headline theorems, `g`, `g_le`, `UnitDistancePlaneGraph`, **all 124 public theorems/lemmas** of the 5 Pillar III modules (LatticeFlank 25, Invariant 42, Preservation 12, Steps 18, Main 27) and **all 21 definitions/structures** in those modules. That is 151 entries, each a subset of the allowlist:
- 79 depend on `[propext, Classical.choice, Quot.sound]`;
- 24 on `[propext, Quot.sound]`;
- 45 on `[propext]` (e.g. the 19 `wf_bucket_*` and `all_leaves_wf`);
- 3 on none.
- **0** depend on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any custom axiom.

Headline results: `Erdos1066.lower_5_19`, `lower_5_19_mul` and `lower_5_19_real` each depend on exactly `[propext, Classical.choice, Quot.sound]`.

**Kernel replay (`leanchecker`, shipped with the v4.33.1 toolchain).** This re-type-checks the declarations stored in the compiled `.olean` files with the kernel, independently of the elaborator:
- `lake env leanchecker Erdos1066.Lower5_19_Main …_Steps …_Preservation …_Invariant …_LatticeFlank Erdos1066.Defs` gives **exit 0, no diagnostics** (64 s).
- **The full replay over all 24 project modules plus the root `Erdos1066` (25 modules, passed with `xargs`) also gives exit 0 with no diagnostics** (5 min 16 s; `/tmp/gate8c_audit/leanchecker_all.out`).

The three earlier modules (Pillar I/II and Layer 1) were audited at Gates 6–8B; their axioms were also re-confirmed transitively here, because the headline theorems depend on them.

## 2. Statement faithfulness and non-vacuity

### 2.1 `Defs.lean` against DeepMind's current `1066.lean` [V]
Both files were fetched from the public `google-deepmind/formal-conjectures` `main` branch and saved in `/tmp/gate8c_audit`.
- **`g`:** `Defs.g` is textually identical to DeepMind's `Erdos1066.g`, apart from the alias `Plane` versus `ℝ²`. Both are `sSup {m | ∀ X : Finset _, X.card = n → X.Pairwise (1 ≤ dist) → m ≤ (UnitDistancePlaneGraph X).indepNum}`.
- **`g_le`:** identical statement and proof.
- **`UnitDistancePlaneGraph`:** DeepMind's `SimpleGraph.UnitDistancePlaneGraph` (in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph.lean`) has `Adj x y := dist x y = 1` on `V : Set (EuclideanSpace ℝ (Fin 2))`. That is the same adjacency as `Defs.UnitDistancePlaneGraph`; the explicit `loopless` proof in `Defs` changes nothing.
- **`Plane`:** `abbrev Plane := EuclideanSpace ℝ (Fin 2)`, the same as DeepMind's `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).

### 2.2 Exact checked statements [V] (`Gate8cSanity.lean`, exit 0)
```
lower_5_19      : ∀ (n : ℕ), (5 * n + 18) / 19 ≤ g n          -- = ⌈5n/19⌉ ≤ g n
lower_5_19_mul  : ∀ (n : ℕ), 5 * n ≤ 19 * g n
lower_5_19_real : ∀ (n : ℕ), 5 * ↑n / 19 ≤ ↑(g n)
```
- These are unconditional, quantified over all n, with no extra hypotheses and no weakened conclusion.
- `rfl` checks confirm that `g`, `UnitDistancePlaneGraph.Adj` and `Plane` in the environment are exactly the `Defs.lean` objects.

### 2.3 Concrete instances [V]
All of the following compile:
- `1 ≤ g 1`, `5 ≤ g 19`, `6 ≤ g 20` and `53 ≤ g 200`, each obtained by `simpa using lower_5_19 n`.
- For an arbitrary penny set `X : Finset Plane`: `(5 * X.card + 18) / 19 ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum`, via `lower_5_19 X.card` and `g_le X hX`.

**Non-vacuity.** The headline theorem has **no hypotheses**, so it cannot be vacuous. Internal structures (`MinimalCounterexample`, `StripBreakData`, `BucketHyp`, `GeoInv`, `PostMergeInv`) appear only inside a proof by contradiction. Even if one of them were unsatisfiable, that could not make a false unconditional statement provable; kernel soundness and the allowlist are the only trust assumptions.

## 3. Line-by-line semantic audit of Pillar III [V]

### `Lower5_19_Main.lean` (390 lines; read in full)
- **`all_leaves_wf`.** `verifyBucketWellFormed b = (bucketCerts b).all (verifyLeafWellFormed b)` is proved by kernel `decide` for each of the 19 constructors. `cases b` is exhaustive over `BucketId`.
- **`exists_bucketHyp`.**
  - `B.hOpt_valid` (`isValidHZ`) restricts `hOpt` to {none, 1, 2, 3, 4} (via `interval_cases`).
  - h ∈ {none, 1, 4}: one bucket each (hNone / h1 / h4).
  - h = 3: `Classical.em` on sr / eL / eR gives `h3_sr0`, `h3_FF`, `h3_FT`, `h3_TF`, `h3_TT`.
  - h = 2: if ¬sr, `h2_sr0`; otherwise eL × eR gives FF / FT / TF / TT. For TT, the flat test `z₂ ∧ ¬z₃ ∧ z₄ ∧ z₅` either sends the case to `h2_TT_dir` or gives `RigidH2Flat5Cfg`, after which z₆ splits it:
    - z₆ = 0: `w* ∉ X` gives Y1; `w* ∈ X` with `x₁* ∉ X` gives Y2a; `w* ∈ X` with `x₁* ∈ X` gives Y2b.
    - z₆ = 1: `L₋₁,₃ ∉ X` gives Znt; `L₋₁,₃ ∈ X` with `x₁* ∉ X` gives Zta; `L₋₁,₃ ∈ X` with `x₁* ∈ X` gives Ztb.
  - Every case proves `b ∈ expectedBuckets B.hOpt B.zMask` from the code of `expectedBuckets`. The case tree is exhaustive (each `by_cases` covers both branches).
  - The membership-based D2 split agrees with the paper's adjacency-based split, by the Pillar II iff-lemmas: `y ∼ s₂ ↔ y = w*`, `x₁ ∼ w* ↔ x₁ = x₁*`, `y₁ ∼ t₃ ↔ y₁ = L₋₁,₃`.
- **`stripBreak_contradiction`.**
  1. `cert_partition_complete.2`, applied at (`B.hOpt` ∈ `allHOptions`, `B.zMask` ∈ `range 128`), uses `B.hOpt_valid` to give `(actualBucketZs b).elem B.zMask` for the dispatched b.
  2. This yields a leaf in `bucketCerts b` with `leaf.z = B.zMask`.
  3. `all_leaves_wf` gives `verifyLeafWellFormed`; `cert_all_912_leaves_verified` gives `verifyLeaf`.
  4. `leaf_wf_contradiction` closes the case.
- **`minimalCounterexample_false`.** It uses `exists_strip_break_data M`, which produces `StripBreakData M.reflect` (Pillar II). Because `stripBreak_contradiction` is universally quantified over `M`, the reflection is handled correctly.
- **`forall_alphaPlane_5_19`** (`by_contra`, then `exists_minimal_counterexample`) feeds into `lower_5_19_of_forall_alphaPlane` (Gate 8A) and then `lower_5_19`.

### `Lower5_19_Invariant.lean`
- **`checkRoundWellFormed`** is `replayRound` word for word, plus four computable guards:
  1. the forcing vertex has an occupied neighbour (`occNe`);
  2. every new site has s ≥ 3, or s = 2 at an `allowedS2Bool` site;
  3. rigid states only create sites in `allD2LatCoords`;
  4. D2 guards: `.d2Z _ true` requires `(0,3)` to be present, and `.d2X1` requires `rigidSub ≠ .Znt`.

  These turn the trace-data facts that Gate 8B m-2 listed as Pillar III obligations into checkable conditions.
- **`verifyLeafWellFormed`** is `verifyLeaf`'s `initState` plus the round fold with `checkRoundWellFormed`, plus `rigidOk` (D2 buckets require `fr = (3, R)` with 5 ≤ R ≤ 7). The final witness check comes from `verifyLeaf`, which is the certificate's original verifier.
- **`BucketHyp`** links `hh`, sr / eL / eR (as `dist = 1` iff the corresponding flag) and the D2 membership facts to `bucketSpec b`, exactly as above.
- **`GeoInv`** = `StructInv` + spec agreement + `IsFlatRun` + `ActiveD2Ok` + `verts_mem` + `edge_spec` + `ext_bound` + `EssentialEdges`:
  - `edge_spec`: every model edge is a true unit edge or one of 5 explicitly listed speculative kinds: (p₋₁, q₀); a tᵢ flank name; a `(−1,1)` / `(R−L+1,1)` cap edge; Y2a (x₁, t₁); Y1 (y, L₋₁,₃).
  - `ext_bound`: |N(x) ∖ emb(model nbs)| ≤ `getExt`.
- **`PostMergeInv`** adds `NoFlankAlias` and lattice adjacency.
- **`PostMergeInv.toDetailedSoundModel`** discharges every `DetailedSoundModel` field:
  - `lemC_overlap` via `lemC_padded_extSet`, which pads E₃ and E₄ inside X, keeps cardinality ≤ 2, and forces a non-empty intersection given |E₃ ∪ E₄| ≤ 3 from `lemma_4_1_pair_overlap`. This closes Gate 8B m-2(c).
  - `coord_eq` / `atCoord_eq` via `geoInv_coord_emb`.
  - `verts_inj` via `postMerge_verts_inj`.
  - `sep_nonadj` via `geoInv_isSep_sound`.

  No field is assumed, and the projection has no extra hypotheses.

### `Lower5_19_LatticeFlank.lean` / `Lower5_19_Preservation.lean` / `Lower5_19_Steps.lean`
- **Flank uniqueness, s = 2 caps and pins.** These provide the general break-vertex pins, flank merges and `(−1,1)` / `(R−L+1,1)` caps that Gate 8B m-1 listed. Also present: `d2Y1_init_ext_le_four` / `d2X1_init_ext_le_four` (the `ext = 4` caps at D2 install) and `ext_pm1_le_two`, `ext_q0_le_four`, `ext_q6_le_two_sub`.
- **`refreshAll_sound : GeoInv B b d2 st → PostMergeInv B b d2 st.refreshAll`** covers all phases of `StripState.refreshAll`.
- **`initState_sound`** gives `ExistsPostMergeInv` for `initState b z fr` under `BucketHyp`, `z = B.zMask` and the rigid flat-run hypothesis.
- **`round_latSteps_sound`** is stated with the exact `checkRoundWellFormed` lattice fold as its hypothesis.
- **`applyD2Step_sound`** is stated for an arbitrary `step`, taking exactly the guard used in `checkRoundWellFormed`. It therefore covers every constructor: `.d2Y1`, `.d2Wstar`, `.d2X1` (with the `rigidSub ≠ .Znt` guard), `.d2Z` with `notouch` both `false` and `true` (the latter with the `(0,3)` guard), and `.lattice` (which returns `none`).
- **`checkRoundWellFormed_sound`** proves `replayRound st rd = some st'` together with invariant preservation. This makes the bridge to the certificate's own replay exact.
- **`leaf_wf_contradiction`** folds the rounds and obtains `replayTrace st0 trace = some stEnd` together with `PostMergeInv` at `stEnd`. It then calls `toDetailedSoundModel.detailed_final_contradiction M.hmin_openNb` with `verifyLeaf`'s final witness. I read it in full; there is no gap.

## 4. Track A sync, Python suite and bundles [V]
- `python3 paper/lint_latex.py`: **PASS**, 0 errors (610 lines, 40 labels / 117 refs, 8/8 citations with `main.bbl` 1-to-1, 4 figures).
- Abstract lengths: `paper/main.tex` **1,517** (≤ 1,800); `paper/ARXIV_METADATA.txt` **1,438** (≤ 1,920). The metadata title now uses `$\lceil 5n/19 \rceil$`.
- `\label{rem:scope}` is preserved (`main.tex:402`).
- Remark 6.1, §6.1, the abstract, `README.md` ("24 modules", "~42.5k lines", "3,223 build jobs", "0 warnings") and the `docs/PROOF_5_19.md` status line all match what I verified: 24 modules, **42,506** lines, 3,223 jobs, 0 warnings, standard axioms only.
- **No stale scope statements:** a grep for "not yet", "remaining unformalized" and "12/16/19 modules" across README, PROOF, paper, metadata, CITATION, AGENTS and all `.lean` files finds nothing stale.
- **Bundles:**
  - `arxiv_submission.tar.gz` (6 members) and `overleaf_project.zip` (7 members) **byte-match** the current `paper/` sources, including the new `main.tex`.
  - A fresh rebuild in `/tmp` (run twice) reproduces both archives with **identical SHA-256** (`30cc4cb7…`, `270b3d13…`).
  - The gzip header now has mtime 0 and no filename, which closes Gate 8A M-1.
- `uv run --directory experiments pytest -v`: **17 passed**.

## 5. Abduction on the PASS result (assay I3)

| Hypothesis | What would discriminate it | Outcome |
|---|---|---|
| H1: a genuine, faithful end-to-end proof | build, axioms, statement identity, kernel replay | **Supported** |
| H2 (artifact): definition or statement drift | `Defs.lean` against DeepMind; `rfl` checks; `#check` of headline statements | **Refuted:** identical definitions, `statement_amendments = 0` |
| H3 (artifact): hidden trust expansion | `#print axioms`; grep for `native_decide`, `ofReduceBool`, `implemented_by`; `leanchecker` replay | **Refuted** |
| H4 (artifact): stale build cache masking errors | fresh `/tmp` copy with no project `.lake/build`; full 3,223-job rebuild | **Refuted** |
| H5 (null): a vacuous headline statement | the headline theorems have no hypotheses; concrete instances compile | **Refuted** |

## 6. Findings

| ID | Sev. | Location | Finding |
|---|---|---|---|
| n-1 | NIT | `README.md` L.51–52 | The Pillar II/III table rows cite names that do not exist. `PreMergeGeoInv` is `GeoInv` in the code (the audit brief also uses `PreMergeGeoInv`). `lemma_3_1_t_ext_le_two` is `lemma_3_1_tPt_ext_le_two`. `d2_cert1..` are `d2_Y1_s2_cap` … `d2_Znt_t3_zero`. `lemma_3_3_*` actually refers to `re_sep_*` / `B_sep_*` / `flatSepNonflat_sound`. |
| n-2 | NIT | `README.md` | It lists "Gates 5b, 7b, 8A, 8B, 8C" as audited and points to `docs/verifications/`, but no Gate 8C report is there yet. Add this report when committing. |
| n-3 | NIT | `paper/main.tex` Remark 6.1 | "Lean~4.33.1 kernel" should read "Lean 4 (v4.33.1) kernel". Mathlib is not part of the kernel's trusted base, though its definitions (`EuclideanSpace`, `dist`, `indepNum`, `sSup`) are part of the statement's meaning; consider rewording to "the Lean 4 kernel, plus the statement-level definitions in Mathlib and `Defs.lean`". |
| n-4 | NIT | `Main.lean`, `Cert.lean`, Polygon modules | Elevated `maxHeartbeats` / `maxRecDepth` limits (up to 4,000,000 / 16,384). They do not affect soundness, but they lengthen build time; mention them in the reproducibility notes. |

**Final verdict: PASS.** `Erdos1066.lower_5_19 : ∀ n, (5 * n + 18) / 19 ≤ g n` (i.e. ⌈5n/19⌉ ≤ g(n)) is an unconditional, kernel-checked Lean 4 theorem on the exact DeepMind definitions, using only `[propext, Classical.choice, Quot.sound]`. The Pillar III bridge is complete, and the Track A materials are consistent and reproducible.

**Open `[U]` items:** none for the verdict. An L3 (different-kernel) re-check, e.g. with `lean4lean` or an external checker, was not available in this environment.
