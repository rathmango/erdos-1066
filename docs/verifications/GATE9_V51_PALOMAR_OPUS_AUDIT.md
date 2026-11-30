# Gate 9 Independent Adversarial Audit — `v5.1-palomar` (Lean v4.35.0 + `module` + Palomar files)

**Verdict: CONDITIONAL PASS.** 0 BLOCKER, 1 MAJOR, 3 MINOR, 5 NIT.

The 5/19 formalization itself is **PASS** with no drift. All three `5/19` headline statements are unchanged from v5.0, the build is clean, the Comparator accepts the Solution with Lean's kernel, and every axiom set is a subset of the standard three. The only conditions are metadata fixes in `formalization.yaml` (one MAJOR: v0.4 schema violation) and citation hygiene (MINOR). Apply them before committing the v5.1 snapshot and submitting it to Palomar.

- **Independence: L2.** Same model family as the proposer, fresh audit context, raw artefacts only.
- **Oracle: deductive.** Lean `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (tag `v4.35.0`).
- **Allowlist:** `[propext, Classical.choice, Quot.sound]`. `statement_amendments` = 0 relative to v5.0 and to DeepMind.
- **Scope:** the working tree on top of `HEAD = c363e29`. The v5.1 changes are uncommitted: 36 modified tracked files plus untracked `.github/`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` and `docs/OUTREACH_AND_SUBMISSIONS.md`.
- **Repository files modified by this audit:** none. Builds, Comparator and `leanchecker` ran in an rsync copy at `/tmp/gate9_audit/proj` with no project `.lake/build` (packages symlinked).
- **Artifacts:** `/tmp/gate9_audit/{lake_build.log, check.out, comparator_nonanoda.out, comparator_nanoda.out, lc_seq.out, CONTRIBUTING.md, submission_pinned.yml, submission_contract.py, schema_v04.json, apache2.txt}`.

Evidence tags: **[V]** = checked first-hand in this audit (as of 2026-11-30 UTC, with the scope stated).

---

## 1. Statement preservation and non-vacuity [V]

### 1.1 The v5.0 tag is untouched
`v5.0-end-to-end-lean4-5-19` is an annotated tag (`51edc5e8…`) pointing to **`c4b82b20…`**, whose `lean-toolchain` is `v4.33.1`. The only commit after it is `c363e29` (adds `LICENSE`, updates `CITATION.cff`); the v5.1 work is uncommitted.

### 1.2 Diff from `c4b82b2` (`Erdos1066/` + `Erdos1066.lean`)
Every changed line was classified mechanically.

| Change | Count |
|---|---|
| `module` / `@[expose] public section` header lines | 98 |
| `import` → `public import` lines | 132 |
| line pairs differing **only** by `if_pos` → `ite_eq_left`, `if_neg` → `ite_eq_right` | 340 |
| further hunks: `dif_pos` → `dite_eq_left`, `dif_neg` → `dite_eq_right`, or `simp`/`rw` lists mixing these renames | 48 |
| visibility only: `private` removed in `PachToth` (`ptM`, `ptK`, `ptD`, `b16A00`, `b16A01`, `b16P1x`, `b16P1y`) | 7 |

There are no other changes: no statement, definition-body or tactic-logic edits.

- `Defs.lean`: only the header and import lines changed.
- `Lower5_19_Main.lean`: only the header plus three `if_pos`/`if_neg` renames. `lower_5_19`, `lower_5_19_mul` and `lower_5_19_real` are textually identical.

### 1.3 `Challenge.lean`
72 lines, 3,186 bytes, which is under the 300-line / 32 KiB warning threshold.
- (a) Imports: only `public import Mathlib.Analysis.InnerProductSpace.PiL2`, `…SimpleGraph.Basic` and `…SimpleGraph.Clique`. There are no project imports.
- (b) `Plane`, `UnitDistancePlaneGraph` and `g` have **code bodies identical** to `Erdos1066/Defs.lean`; only the docstring of `UnitDistancePlaneGraph` differs. They are also identical to DeepMind's current `1066.lean` definitions, which I compared at Gate 8C.
- (c) It declares exactly the three headline theorems, each `:= by sorry`, and nothing else. There is no `g_le` and no lemma.
- (d) It is well under 1,000 lines and 100 KiB.

### 1.4 `Solution.lean` and `comparator.json`
- `Solution.lean` is `module` / `public import Erdos1066.Lower5_19_Main` / `@[expose] public section` (14 lines).
- `comparator.json` has `theorem_names` = exactly `["Erdos1066.lower_5_19", "Erdos1066.lower_5_19_mul", "Erdos1066.lower_5_19_real"]`, `definition_names: []`, and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`. Its keys are within Palomar's allowed set; `enable_nanoda` is accepted but ignored.

### 1.5 Non-vacuity on v4.35.0
`Gate9Check.lean` imports `Solution` and compiles with exit 0:
- `#check` prints `lower_5_19 : ∀ n, (5 * n + 18) / 19 ≤ g n`, `lower_5_19_mul : ∀ n, 5 * n ≤ 19 * g n` and `lower_5_19_real : ∀ n, 5 * ↑n / 19 ≤ ↑(g n)`.
- Proved instances: `1 ≤ g 1`, `5 ≤ g 19`, `6 ≤ g 20`, and `(5|X| + 18)/19 ≤ indepNum` for an arbitrary penny set (via `g_le`).
- `rfl` checks for `g`, `UnitDistancePlaneGraph.Adj` and `Plane` pass.

## 2. Build, Comparator, `leanchecker` and axioms on v4.35.0 [V]

**Isolated `lake build`.** "Build completed successfully (3358 jobs)", exit 0, 5 min 30 s.
- All 27 targets were built (24 proof modules, the root, `Challenge`, `Solution`).
- Exactly **3 warnings**, all `Challenge.lean:61/65/69: declaration uses 'sorry'`, the deliberate statement holes. There are 0 errors and no other warnings.

**`#print axioms`.** `lower_5_19`, `lower_5_19_mul`, `lower_5_19_real`, `g`, `g_le` and the four instance theorems each depend on exactly `[propext, Classical.choice, Quot.sound]`.

**`lake comparator --config /tmp/…/comparator_nonanoda.json --inadvisably-no-sandbox`** (the repo config without `enable_nanoda`):
- Builds and exports the Challenge, then builds and exports the Solution.
- Reports "**Lean default kernel accepts the solution / Your solution is okay!**", **exit 0** (5 min 43 s).

**Comparator with the repo's own `comparator.json` (`enable_nanoda: true`).**
- Contrary to the brief's premise, the v4.35.0 toolchain **does bundle** `nanoda_bin` (alongside `lean4lean`, `con-leche`, `con-ron` and `leanchecker-paranoid`) in `~/.elan/toolchains/…v4.35.0/bin`.
- Without that directory on PATH the comparator exits 2 ("`nanoda_bin` was not found").
- The result of the re-run with PATH set is in §6 (addendum).

**`leanchecker`** (kernel replay of the compiled `.olean` declarations), run sequentially:

| Modules | Result |
|---|---|
| all 24 `Erdos1066.*` proof modules, `Challenge`, `Solution` | **exit 0** (26 of 27) |
| root `Erdos1066` (imports only, declares nothing) | **exit 137** (killed at 20.5 GB peak RSS on a 48 GB macOS host, reproducible) |

The root failure is a local resource limit, not a kernel rejection, and every declaration it would replay is covered by the other 26 runs (see n-3). `lake env leanchecker Solution` exits 0.

**Hygiene.** Across `Solution.lean`, `Erdos1066.lean` and all 24 `Erdos1066/*.lean`:
- 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `ofReduceBool`, 0 `implemented_by`, 0 `unsafe`, 0 `axiom` / `opaque` declarations;
- hits appear only in docstrings, plus the 3 deliberate `sorry`s in `Challenge.lean`.

## 3. Palomar policy mechanical pre-check [V]
Checked against the current `PalomarPolicy/CONTRIBUTING.md` and the verifier code at the pinned `PalomarSubmission` commit `351a8fde…`, which is also current `main`.

| Rule | Result |
|---|---|
| Every regular `.lean` file (27 that would be committed) starts with `module` | ✓ (all 27) |
| ≤ 10,000 physical lines per file | ✓ (largest: `Lower5_19_Steps.lean`, 5,574) |
| No `.lean` symlinks; no committed `.olean`/`.ilean`/`.a`/`.bc`/`.dll`/`.dylib`/`.o`/`.obj`/`.so`/`.trace` | ✓ |
| Committed content size ≤ 500 MiB | ✓ (4.35 MiB) |
| `lean-toolchain` ≥ `toolchains.json` minimum (`v4.35.0-rc2`) | ✓ (`v4.35.0`) |
| Project toolchain = toolchain of the resolved Mathlib revision | ✓ (`56a00585…` is `leanprover-community/mathlib4` tag `v4.35.0`; its `lean-toolchain` is `leanprover/lean4:v4.35.0`; local `.lake/packages/mathlib` HEAD is the same SHA) |
| Exactly one of `lakefile.toml` / `lakefile.lean` | ✓ (`lakefile.toml`, valid TOML) |
| `lake-manifest.json`: every package uses a `https://github.com/…` URL (the verifier's `GITHUB_RE` allows `.git`) and a 40-char lowercase SHA | ✓ (9/9 packages) |
| Exactly one root licence file | ✓ (`LICENSE` only) |
| `LICENSE` text | ✓ **byte-identical** to `https://www.apache.org/licenses/LICENSE-2.0.txt`; matches `project.license: "Apache-2.0"` |
| Challenge transitive imports are Mathlib-only | ✓ |
| `comparator.json` keys and `permitted_axioms` | ✓ |
| `formalization.yaml`: `project.name` (106 chars), `description` (831), `authors`, `responsible_maintainers` (human only: "Mingyu Jeong"), `license` | ✓ |
| `classification.arxiv` `[math.CO, math.MG]` and `msc2020` `[52C10, 05C69, 05C10, 68V20]` in Palomar's taxonomy snapshots | ✓ (all present) |
| `sources`: one `type: original-proof` with `relationship: other`; all others `background`, giving `result_origin = original` | ✓ |
| `repository` omitted (substantive development) | ✓ |
| `automation.methods` (`manual`, `agent`) and `review.status` (`agent-reviewed`) | ✓ (honest) |
| `formalization.yaml` against upstream **v0.4 JSON schema** | ✗ **3 errors** (M-1) |
| `sources[].type` vocabulary (`paper`, `book`, `web discussion`, `folklore`, `original-proof`, `other`) | ✗ (m-2; the pinned verifier does not enforce it) |
| `.github/workflows/palomar-preflight.yml` | ✓ (details below) |

**Preflight workflow details.**
- `uses: …/submission.yml@351a8fde2398f75215fc3e4ada37061d0ef4f151` matches `pipeline_commit`, and that commit is current `main`.
- `mode: full`; `execution_profile: palomar-standard-v1` (the verifier's `HOSTED_PROFILE`).
- `request_id` defaults to `preflight001`, which matches `^[0-9a-z]{12}$`.
- `options` contains `comparator_config_path: "comparator.json"` and `authorization_relationship: "I am a responsible author or maintainer"`, an exact key of `AUTHORIZATION_RELATIONSHIPS`.
- `commit: ${{ github.sha }}`.

## 4. Docs, bundles and tests [V]
- `python3 paper/lint_latex.py`: **PASS**, 0 errors (abstract 1,517 / 1,920 characters).
- `arxiv_submission.tar.gz` (6 files) and `overleaf_project.zip` (7 files) **byte-match** the current `paper/` sources, including the v5.1 `main.tex`.
- `CITATION.cff` validates against the CFF 1.2.0 JSON schema with 0 errors, and its ORCID checksum is valid.
- `uv run --directory experiments pytest -v`: **17 passed**.
- **Docs wording:**
  - The README qualifies "ZERO `sorry` (outside Palomar's `Challenge.lean` statement surface)".
  - `paper/main.tex` §6.1 says "every **proof** module compiles with zero warnings, zero sorry".
  - The docs say "Palomar-ready/compatible" and claim no registration.

## 5. Findings

| ID | Sev. | Location | Finding | Remediation |
|---|---|---|---|---|
| M-1 | **MAJOR** | `formalization.yaml` `status.main_results` | **Fails the upstream v0.4 schema.** Each `main_results` item must be an object (`declaration`, `file`, `sorry_count`, `axioms`, `comparator_config`, …), but the file lists bare strings. This yields 3 `jsonschema` errors (Draft 7, `v0.4.schema.json`). Palomar's pinned verifier does not schema-validate, so mechanical intake would still pass. The brief, however, requires clean v0.4 validation, and the upstream self-reporting standard is violated. | Replace each string with `{declaration: "Erdos1066.lower_5_19", file: "Erdos1066/Lower5_19_Main.lean", sorry_count: 0, axioms: [propext, Classical.choice, Quot.sound], comparator_config: "comparator.json"}`, and likewise for `_mul` and `_real`. |
| m-1 | MINOR | `formalization.yaml` `sources` | **Wrong citation identifiers / misattribution** (checked against Crossref): (a) the Pollack DOI `10.1016/0097-3165(85)90089-5` is Fürlinger–Hofbauer, *q-Catalan numbers*; the correct DOI is **`10.1016/0097-3165(85)90106-2`**. (b) The Swanepoel DOI `10.1007/s00454-002-2797-1` does not resolve; the correct DOI is **`10.1007/s00454-002-2897-y`** (DCG 28:649–670). (c) Csizmadia is listed as "Gábor"; Crossref records **György Csizmadia** (e.g. *Furthest neighbours in space*, Discrete Math. 1996), consistent with `paper/references.bib`. Palomar's editorial review marks down wrong or misattributed citations. | Correct all three. |
| m-2 | MINOR | `formalization.yaml` `sources[].type` | `web-post` and `article` are not in Palomar's documented vocabulary (`paper`, `book`, `web discussion`, `folklore`, `original-proof`, `other`). The pinned verifier accepts any non-empty type, but CONTRIBUTING §3.2 says the type "must be" one of these. | Use `paper` for the three journal articles and `web discussion` for erdosproblems.com. |
| m-3 | MINOR | `paper/references.bib` (Pollack) | `doi = {10.1016/0097-3165(85)90105-0}` resolves to Coppersmith, *Each four-celled animal tiles the plane* (pp. 444–449). `amsplain` does not print DOIs, so the PDF and bundles are unaffected, but the source is wrong. | Set `doi = {10.1016/0097-3165(85)90106-2}` and rebuild the Overleaf zip (the `.bib` is inside it). |
| n-1 | NIT | `formalization.yaml` `review.notes` / `automation…prompting_notes` | These state that the "v5.1 upgrade audit verified clean isolated lake build (0 warnings/errors)" and cite "Gate 9" logs under `docs/verifications/`. The v4.35 build has the 3 deliberate Challenge `sorry` warnings, and no Gate 9 report is in `docs/verifications/` yet. | Say "0 errors; only the 3 deliberate Challenge `sorry` warnings", and commit this report before submitting. |
| n-2 | NIT | repository state | All v5.1 changes are **uncommitted**. Palomar requires a pushed commit SHA, and the preflight workflow uses `github.sha`. | Commit (and ideally tag `v5.1-palomar`) after the fixes, keeping `v5.0-end-to-end-lean4-5-19` on `c4b82b2`. |
| n-3 | NIT | `leanchecker Erdos1066` (root) | Exit 137 (killed at ~20.5 GB RSS) on this 48 GB macOS host, reproducibly. The root has no declarations of its own, and all 24 proof modules plus `Challenge` and `Solution` replay with exit 0; Comparator's kernel acceptance is the authoritative mechanical check. | Optionally re-check on a larger Linux host or with `lake check`. |
| n-4 | NIT | brief premise / NanoDa | `nanoda_bin` **is** bundled with the v4.35.0 toolchain (not on PATH by default). See §6 for the NanoDa-enabled Comparator result. | Use it for local preflights. |
| n-5 | NIT | `docs/OUTREACH_AND_SUBMISSIONS.md` | The proposed DeepMind-PR snippet says "formalization registered on Palomar" with a `<PALOMAR_ID>` placeholder. That is fine as a template, but it must not be sent before registration. | No change needed now. |

## 6. Addendum: NanoDa-enabled Comparator [V]
I ran the repository's own `comparator.json` (`enable_nanoda: true`) with the v4.35.0 toolchain `bin/` prepended to `PATH`:

```bash
lake comparator --inadvisably-no-sandbox
```

The output reads: **"Running nanoda kernel on solution / nanoda kernel accepts the solution / Running Lean default kernel on solution / Lean default kernel accepts the solution / Your solution is okay!"**, with **exit 0** (310 s wall time, 12.8 GB peak RSS).

This is an **independent-kernel (L3-class) acceptance** of the exact `Challenge`/`Solution` pair by NanoDa, a separate implementation of the Lean type checker. It mirrors what Palomar's protected verifier runs: Lean's kernel plus NanoDa.

**Final verdict: CONDITIONAL PASS.** 0 BLOCKER, 1 MAJOR, 3 MINOR, 5 NIT.
- The formal content passes: no drift from v5.0, Comparator accepted by both the Lean and NanoDa kernels, standard axioms only.
- The single condition is metadata: fix the `formalization.yaml` v0.4 schema shape (M-1) and the citation errors (m-1 to m-3), then commit the v5.1 snapshot before running the Palomar preflight or submitting.
