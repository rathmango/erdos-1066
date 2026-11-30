# Cycle 6B / Gate 6: Independent Adversarial Audit of the Lean 4 Suite (`Erdos1066/`)

- **Auditor:** Independent Formalization & Numerical Verifier (Claude Code Opus 5.5, `xhigh`). Orca task `task_1c5632e27882`, dispatch `ctx_ad537f8e3215`. 2026-11-30.
- **Policy:** I modified no repository files. `git status` shows the same 10 entries before and after.
- **Build isolation:** all builds ran in an isolated copy at `/tmp/v1066_gate6_audit/proj`, with `.lake/packages` symlinked read-only. Only the 10 `Erdos1066*` modules were built; no dependency was rebuilt.
- **Scratch:** all scripts and outputs are in `/tmp/v1066_gate6_audit/`.

## Verdict: CONDITIONAL PASS
- **The formal content passes on every axis tested:**
  - kernel purity;
  - statement fidelity, including an exact match to DeepMind's definitions;
  - exact equality of the certificate data with the JSON;
  - the Lean replay checker is identical to the Python standalone verifier on every state;
  - the soundness bridge is sound.
- **No BLOCKER was found.**
- **The condition is one MODERATE documentation issue (M-1):** the README and two module docstrings must say explicitly that `g n ≥ ⌈5n/19⌉` is **not** a Lean theorem. The Lean suite kernel-verifies only:
  - the certificate replay (under the encoded axioms);
  - the computational cores of selected lemmas;
  - a per-witness bridge that takes a `SoundModel` as a hypothesis.
- **Also needed:** commit and tag the suite (P-1).

| ID | Class | Finding |
|---|---|---|
| M-1 | **MODERATE** (documentation scope) | The README and the docstrings of `Lower5_19_Analytic` / `Lower5_19_Cert` do not state that the Euclidean → `StripState` reduction is not formalized. That reduction comprises: <ul><li>Prop 2.3 / Appendix A except A.2;</li><li>Lemma 3.2 (B);</li><li>the Lemma 3.3 flat-vs-nonflat bounds;</li><li>Lemma 4.1 (C) and Lemma 4.2(2)–(4) (Certs 1–12);</li><li>the forcing semantics "tight-6 ⇒ lattice sites occupied";</li><li>the evolution of the forcing chain.</li></ul>The README also calls the analytic module "Exact real-analytic Euclidean proofs of the core 5/19 lemmas", but several entries formalize only the final computation. For example, `lemma_3_1_super_t_contradiction` is the closing linear inequality, and D1 Parts 2–3 and 4.2(1) prove the distance inequalities but not the neighbor-count conclusions their docstrings name. No false statement is involved, but an external reader could infer a Lean-verified 5/19 bound. **Fix:** add a "Formalization scope" paragraph. |
| P-1 | COSMETIC (process) | All 8 new `Erdos1066/*.lean` files are untracked, and the root file and README edits are uncommitted. Commit and tag them, and record the sha256 of the frozen JSON next to the tag. |
| C-1 | COSMETIC | `G11.lean` header claims "strict > 1 on all 36 non-edges" and "(indeed = 4)" for χ(G₁₁). Only `≥ 1` for all pairs and χ ≥ 4 are formalized. |
| C-2 | COSMETIC | The `isSep` docstring cites "0 mismatches in 226,018 pairs", which no artifact reproduces. My independent count (§3.3) is 0 mismatches over 322,642 pairs in 1,020 states. Cite a reproducible check. |
| C-3 | COSMETIC | Small docstring/statement drift in `lemma_3_4_D1_part3`: it says "w₁ ≠ r₄", which is not in the statement. Same issue for the "forcing deg(L₋₁,₃) ≤ 5" wording of `lemma_4_2_1_Lm23_collides_wstar`. |

## 1. Kernel purity and build
- **Clean isolated build:** `lake build` gave `Build completed successfully (3107 jobs)` in 4 min 19 s. 0 warnings, 0 errors. `Lower5_19_Cert` alone took 240 s of kernel `decide`.
- **Axioms:** `#print axioms` on **all 76 public theorems** across the 10 files (`Gate6Audit/Axioms.lean`, output in `axioms.txt`):
  - 50 depend on `[propext, Classical.choice, Quot.sound]`;
  - 3 on `[propext, Quot.sound]`;
  - 22 on `[propext]`, including all 19 `cert_bucket_*` theorems, `cert_all_912_leaves_verified`, `cert_partition_complete` and `cert_valid_hz_count`;
  - 1 on none (`cert_leaf_counts`).
- **None** depends on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or a custom axiom.
- **Source scan:** no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, `@[csimp]` or custom `instance`. The only options are `maxRecDepth 16384` and `maxHeartbeats 4000000` on the `decide` theorems, which are resource limits and harmless to trust.

## 2. Statement fidelity and vacuity

### 2.1 DeepMind reference
I fetched `FormalConjectures/ErdosProblems/1066.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph.lean`.
- `UnitDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph V` with `Adj x y := dist x y = 1`.
- `ℝ²` is `EuclideanSpace ℝ (Fin 2)`.
- `g n` is the `sSup` of `{m | ∀ X : Finset ℝ², X.card = n → pairwise 1 ≤ dist → m ≤ indepNum}`.

**`Defs.lean` matches structurally** (`Plane := EuclideanSpace ℝ (Fin 2)`, the same `Adj` and the same `g`). I could only quote short fragments of the DeepMind source, so this is a structural match, not a character-level diff. `g_le` matches DeepMind's API theorem.

### 2.2 Per module
- **Pollack:**
  - `pollack_lower : (n+3)/4 ≤ g n` is ⌈n/4⌉.
  - `pollack_lower_real : (n:ℝ)/4 ≤ g n` is exactly DeepMind `variants.pollack`.
  - `le_csSup` is justified by an explicit bounded-above proof (a line of n points gives indepNum ≤ n). The proof uses a lex-min vertex with arcsin angles in (−π/2, π/2], so δ ≤ 3, then deletes the vertex and its neighbors.
  - **PASS.**
- **G11:**
  - `g_eleven_le_four` combines `g_le` with exact `ℤ[√3, √11]` coordinates.
  - All 55 pairs are certified `≥ 1` by a decide plus √33 bounds; the 19 unit edges are decided exactly.
  - `indepNum ≤ 4` follows from triangle/edge covers.
  - `g11_not_three_colorable` is a sound propagation over the two fans.
  - **PASS** (C-1).
- **Upper6_19:**
  - `upper_6_19 : g n ≤ 6(n/19) + n%19`: copies are spaced 10 apart with |x| ≤ 3, and the isolated points sit beyond them. α(G₁₉) ≤ 6 follows from the 5- and 6-triangle covers.
  - `_mul` and `_asymptotic` follow correctly.
  - **PASS.**
- **PachToth:**
  - `pach_toth : ∀ ε > 0, ∃ᶠ n in atTop, g n ≤ (5/16 + ε) n` is **exactly DeepMind `variants.pach_toth`**.
  - It is obtained from the strictly stronger `pach_toth_eventually`, which comes from `pach_toth_exact : g n ≤ 5(n/16) + 1 + n%16`.
  - **PASS** (§2.3).
- **Rhombus:**
  - `R7/10/13/16_impossible` prove that the closing distance is ≠ 1 for any `RhombusChain k`. A chain needs only unit rhombi joined at hinges, with consecutive-rhombus side vertices at distance ≥ 1.
  - These hypotheses are weaker than "penny subgraph", so the theorems are stronger than needed. They are not vacuous.
  - **PASS.**
- **Lower5_19_Analytic** (checked against `PROOF_5_19.md`):
  - Lemma 2.1(1)/(2) and Corollary 2.2 are exact ℕ-arithmetic cores; truncated subtraction is guarded by `k + N ≤ n`.
  - `lemma_A_2_identity` and `_directed` / `_directed_strict` are exact. The hypotheses α, β ≥ π/3 plus distance ≥ 1 or > 1 in the case α, β < π are faithful.
  - `lemma_3_3_re_sep`: q_h, s_h and t_{h+1} are encoded exactly in the e_{h+1} frame, and the θ_s range and τ bounds are faithful.
  - `lemma_3_4_D1_part1`: exact closed form under the closure hypothesis, and the hypothesis is satisfiable for every τ₅.
  - `_part2` takes ψ ∈ (−π/6, 0), a superset of the true ψ range, so it is more general.
  - `_part3` is correct.
  - `lemma_4_2_1`: the coordinates are exact; s₂ = (−√33/6, 5√3/6) = i√3·e^{iτ₃}.
  - Every statement is true, has no missing hypothesis, and is non-vacuous. The scope caveat is M-1.
  - **PASS.**

### 2.3 PachToth mathematics, independently re-checked (`c3_pachtoth_numeric.py`, 50-digit mpmath)
- A = [[a₀₀, a₀₁], [a₀₁, −a₀₀]] with a₀₀² + a₀₁² − 1 = 0 (exact), so A² = I and T is an isometry.
- T maps `b16Coord` onto `b16Coord1` (maximum error 2·10⁻⁵⁰).
- τ = (6.27942, 1.13325) and |τ|² = 40.715, inside [40, 41]; ⟨pᵢ, τ⟩ ∈ [1.133, 24.891], inside [1, 25].
- For a block gap m ≥ 2, the projection gap is ≥ 1 + 2·20 − 25 = 16 ≥ 7 > √41, which gives separation via Cauchy–Schwarz.
- The remainder points (−2 − 2t, 0) have projection ≤ −12.
- A 4-block strip has minimum pairwise distance exactly 1, attained only on unit edges, with no near-unit non-edges.
- B₁₆ has 26 internal edges, and the cross-block edges are exactly (9,0), (9,3), (15,2), (15,6). These match `hif_excl`, so all three triangle covers are valid.
- Brute-force α of q-block strips is **6, 11, 16** for q = 1, 2, 3, equal to 5q + 1. The bound is tight.

## 3. Certificate fidelity

### 3.1 `Lower5_19_CertData.lean` versus `cert_5_19.json`
Using my independent tokenizer and parser (`c1_certdata_vs_json.py`), the JSON's sha256 is `c86579204c…c9545` as stated. Comparison results:
- 19/19 buckets, **912/912 leaves, 256/256 steps, 1,180/1,180 witnesses** (912 finals plus 268 forcing witnesses; each D2-Z step has 2).
- Compared fields: z mask, flat run, round, rule kind, `at`, `wS`, `wN`, `added`, and `notouch`.
- **0 discrepancies.** The Lean z-lists are sorted and duplicate-free.

### 3.2 `Lower5_19_Cert.lean` versus `verify_cert_5_19_standalone.py`, line by line
- **`initState`:**
  - (h, z) validity and genuine flatness are checked.
  - The caps are: p₋₁ 2; p₀..p₇ 0; p₈ 4; q₁..q₅ 0; q₆ 2; q₀, q₇ 4; r/s 5; tᵢ 2.
  - Base edges, `rName`/`sName`, the Lemma A flank edges, `sel`, and the patch coordinates are built as in Python.
  - Lemma B is applied, with the eL/eR/sr split, the `(h−L, 2)` pins, and refresh.
  - Identical to Python.
- **`isSep`:**
  - Lattice pairs use exact Eisenstein distance.
  - `baseSepPQT` matches the Python base rules.
  - Lemma B and B-sep match.
  - The Clean pins (pinL/pinR), D1, and the Re-sep rules are all present. The thresholds are the integer forms of Python's: rx ≥ 1 ⇔ 2rx ≥ 2; rx ≥ 2.001 − (L−h)/2 ⇔ 2rx ≥ 5 − (L−h); and so on.
  - `_flat_sep_nonflat` uses doubled-real-part integer thresholds. I re-derived every one: p₋₁ ≥ 4 / ≥ 5 − L, then ≥ 3 − (L−a) and ≥ 3 forms, plus the three norm ≥ 5 reverse-triangle bounds.
  - The four D2 blanket rules carry the same coordinate guards as Python. r95 is not separated from r90, so the G4-1 fix is kept.
- **`refreshAll`:**
  - Eisenstein edges, the four flank merges (with the same guards), lattice/flat-t/q₆ caps, the generalised Lemma 4.5 pessimistic edges, the Clean caps, and D1 (r₄ ≤ 1).
  - The D2 caps (Y1 with its `(0,3)` precondition; s₂; deg(L₋₁,₃) ≤ 5; r90 ≤ 1 or 2; t₁ ≤ 1; Z_notouch t₃ = r₃ = 0).
  - Identical to Python.
- **`checkWitness`:** nonempty, distinct, target ∈ S, all selectable, every pair `isSep` and non-adjacent, `nb(S) ∩ S = ∅`, exact N equality, and 5N ≤ 14|S| (final) or 5(N−1) ≤ 14|S| (forcing). **`pairSaving`** applies Lemma C exactly under its hypotheses, including the target exclusion.
- **`checkLatticeStep`:**
  - Runs the witness check (with the target), excludes p₋₁, needs a coordinate with s ≥ 2, checks **zero symbolic-flank sharing**, the **tight-6** count (occ + sf + ext = 6), and that all missing coordinates have s > 0.
  - **`commitLatticeStep`** requires added set = expected set.
- **`applyD2Step`:** every precondition matches Python (`rigidSub`, the `(−1,3)` presence, the ext(r₃)/ext(s₂) values, both Z witnesses, the Znt/Zta/Ztb branches, and the installs with caps 4/4/5/4).
- **`replayRound` / `replayTrace`:** every round 0..max is visited and every step is processed. Lattice steps are checked against the immutable pre-round state, then committed, then refreshed once; D2 steps follow sequentially. Any failure propagates to `none`. **No step is skipped or dropped.**
- **`cert_partition_complete`:** for each bucket, the stored z-list equals the sorted, duplicate-free filter of valid (h, z) for which `expectedBuckets` contains the bucket. This rules out missing, extra, duplicate and misfiled leaves. `expectedBuckets` reproduces the Python partition, including the D2 pattern z₂ ∧ ¬z₃ ∧ z₄ ∧ z₅ split on z₆. `cert_valid_hz_count = 384`.

### 3.3 Executable equality check (strongest test)
I dumped the Lean replay's states with `lake env lean --run` (`Gate6Audit/Dump.lean`) and compared them with the Python standalone verifier's states (`c2_lean_vs_python_states.py`):
- **1,020 states:** every pre-round state (108) and every final state (912).
- Compared: verts, sel, ext map, edge set, v2c, and the **full separation relation on all 322,642 unordered vertex pairs**.
- **0 differences.** Lean `checkWitness` passes all 912 finals.
- The code contains no `implemented_by` or `extern`, so the compiled evaluation follows the same definitions the kernel `decide` reduces.
- Lean's on-demand `isSep` can in principle separate r99 from lattice vertices created after r99 is installed, which Python's install-time rule does not. This never occurs in the certificate, and any such pair would fall in Cert 12's y-list anyway.

### 3.4 Soundness bridge
- **`checkWitness_final_sound` and `checkWitness_force_sound`** are correct and honestly scoped. They derive `False`, or |N_G(T)| = N, from a passing check, a `SoundModel`, and the minimality inequality.
- **`minimal_counterexample_satisfies_hmin`** derives that inequality from abstract minimality hypotheses through `lemma_2_1_contradiction`.
- **`SoundModel` is a hypothesis that carries all the geometry.** It consists of:
  - an injective embedding of the selectable vertices;
  - `isSep` implies non-adjacency;
  - `nb_upper`, the model's count bounding the true |N(T)| for every admissible S.
- **It is non-vacuous in principle:** all 899 flat runs in the certificate are maximal, so the model never names one real vertex twice, and the injectivity requirement can be met.
- **Not formalized:** the existence of a `SoundModel` for some leaf of a real minimal counterexample, and its preservation along forcing steps. The `Lower5_19_Cert` header describes this honestly ("on any soundly-modeled … counterexample"). The README needs the explicit scope statement (M-1).

## 4. README and hygiene
- **Numbers verified:**
  - sha256 of the JSON;
  - 384 / 912 / 860 / 52 / 256;
  - 70,579 decided comparisons (my Gate 5b run);
  - pytest **17/17** (re-run: 17 passed);
  - standard axioms only;
  - DeepMind statement matches for `g`, `pollack_lower_real` and `pach_toth`.
- **Links:** all local link targets exist, and the DeepMind and ORCID URLs are well-formed.
- **Issues:** M-1 (scope), P-1 (uncommitted files), and C-1 to C-3.

## 5. Reproduction (all under `/tmp/v1066_gate6_audit/`)
```
cd proj && lake build                                   # clean build, 0 warnings
cd proj && lake env lean Gate6Audit/Axioms.lean         # 76 x #print axioms -> ../axioms.txt
cd proj && lake env lean --run Gate6Audit/Dump.lean     # Lean replay states -> ../lean_states.jsonl
python3 c1_certdata_vs_json.py                          # CertData == JSON (0 discrepancies)
cd /Users/mingyu/erdos-1066/experiments && uv run python /tmp/v1066_gate6_audit/c2_lean_vs_python_states.py   # 1,020 states, 0 diffs
cd /Users/mingyu/erdos-1066/experiments && uv run python /tmp/v1066_gate6_audit/c3_pachtoth_numeric.py        # B16 strip re-check
cd /Users/mingyu/erdos-1066 && uv run --directory experiments pytest -v                                         # 17/17
```
