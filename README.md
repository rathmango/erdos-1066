# Project 1066 — Erdős Problem #1066

**Researcher:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

Independent mathematical research on **Erdős Problem #1066** (minimum independence ratio of unit-distance / penny graphs in $\mathbb{R}^2$), combining rigorous analytic proofs, outward-rounded interval arithmetic, independent computational certification, and **100% pure-kernel Lean 4 (`v4.35.0` + Mathlib, Palomar-compatible `module` suite)** formalization.

## Problem Statement

Let $X \subset \mathbb{R}^2$ be a set of $n$ points such that every two distinct points satisfy $\|x - y\|_2 \ge 1$, and form the unit-distance (penny) graph $G(X)$ with an edge between $x, y \in X$ iff $\|x - y\|_2 = 1$.

Let $g(n)$ be the largest integer $m$ such that every penny graph on $n$ vertices has an independent set of size at least $m$. Estimate $g(n)$, and in particular determine:

$$\lim_{n \to \infty} \frac{g(n)}{n}.$$

---

## Major Results Achieved

### 1. Improved Lower Bound: $g(n) \ge \lceil 5n / 19 \rceil$ (`v1.0-proof-5-19`)

We established an **unconditional, 100% self-contained proof** of:

$$g(n) \;\ge\; \left\lceil \frac{5n}{19} \right\rceil \;\approx\; 0.263158\, n \qquad (\forall n \ge 0),$$

strictly improving the published Swanepoel (2002) bound $8/31 \approx 0.258065$ and the unpublished 2026 forum/preprint claims $7/27 \approx 0.259259$ and $6/23 \approx 0.260870$:

- **Full self-contained manuscript (zero unrefereed dependencies):** [docs/PROOF_5_19.md](docs/PROOF_5_19.md) (including complete self-contained Appendix A re-proving the $k = 5$ strip machinery from scratch via Directed Lemma A.2, and Appendix B verifier axiom provenance table).
- **Frozen 912-leaf certificate:** [experiments/certificates/cert_5_19.json](experiments/certificates/cert_5_19.json) (`sha256: c86579204c23d2fb1453a9420be16fb5c4e679745c2fa65dd3b54955252c9545`) partitioning all $384$ valid $(h, z)$ states into $912$ leaves ($860$ Round-0 + $52$ forced leaves, $256$ forcing steps).
- **Outward-rounded interval arithmetic certifier (50-digit `mpmath.iv`):** [experiments/scripts/certify_5_19_intervals.py](experiments/scripts/certify_5_19_intervals.py) (`70,579` decided interval comparisons, `0` ambiguous).
- **Zero-shared-code standalone verifier:** [experiments/scripts/verify_cert_5_19_standalone.py](experiments/scripts/verify_cert_5_19_standalone.py) (Python stdlib only; `17/17` pytest checks passing).
- **Independent adversarial verification:** [docs/verifications/CYCLE6ABIS_GATE5B_OPUS_AUDIT.md](docs/verifications/CYCLE6ABIS_GATE5B_OPUS_AUDIT.md) (unconditional self-contained PASS; 0 violations across $3.40\text{M}$ witness/final pair checks and $18.58\text{M}$ all-pairs D2 checks).

### 2. Complete `sorry`-Free, Pure-Kernel Lean 4 Formalization Suite (`Erdos1066/`)

All modules compile under Lean `v4.35.0` + Mathlib matching DeepMind [`FormalConjectures/ErdosProblems/1066.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1066.lean), with **ZERO `sorry`** (outside Palomar's `Challenge.lean` statement surface), **ZERO `native_decide`**, and **standard kernel axioms only** (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Formalized Theorems | Proof Method |
|---|---|---|
| [`Erdos1066/Defs.lean`](Erdos1066/Defs.lean) | `Plane`, `UnitDistancePlaneGraph`, `g`, `g_le` | Exact match to DeepMind `1066.lean` |
| [`Erdos1066/Pollack.lean`](Erdos1066/Pollack.lean) | `pollack_lower : (n + 3) / 4 ≤ g n`, `pollack_lower_real` | Zero-topology `Real.arcsin` min-degree $\le 3$ proof |
| [`Erdos1066/G11.lean`](Erdos1066/G11.lean) | `g_eleven_le_four : g 11 ≤ 4`, `g11_not_three_colorable` | Exact $\mathbb{Z}[\sqrt{3}, \sqrt{11}]/12$ embedding of Pfender's $G_{11}$ |
| [`Erdos1066/Upper6_19.lean`](Erdos1066/Upper6_19.lean) | `upper_6_19`, `upper_6_19_mul`, `upper_6_19_asymptotic` | Exact $\mathbb{Z}[\sqrt{2}, \sqrt{3}]/6$ embedding of $G_{19}$ + triangle covers |
| [`Erdos1066/PachToth.lean`](Erdos1066/PachToth.lean) | `pach_toth_exact`, `pach_toth_eventually`, `pach_toth` | Exact parity-graded $\mathbb{Q}(\sqrt{3}, \sqrt{1940987})$ glide-reflection strip + 1-bit triangle-cover potential (matches DeepMind `erdos_1066.variants.pach_toth`!) |
| [`Erdos1066/RhombusImpossibility.lean`](Erdos1066/RhombusImpossibility.lean) | `R7_impossible`, `R10_impossible`, `R13_impossible`, `R16_impossible` | Pure 2D inner-product proof (zero trigonometry) |
| [`Erdos1066/Lower5_19_Analytic.lean`](Erdos1066/Lower5_19_Analytic.lean) | `lemma_2_1_contradiction`, `lemma_2_1_equality_forcing`, `lemma_A_2_directed_strict`, `lemma_3_1_super_t_contradiction`, `lemma_3_3_re_sep`, `lemma_3_4_D1_part1/2/3`, `lemma_4_2_1_Lm23_collides_wstar` | Exact algebraic & real-analytic cores of selected $5/19$ lemmas from `PROOF_5_19.md` |
| [`Erdos1066/Lower5_19_CertData.lean`](Erdos1066/Lower5_19_CertData.lean) + [`Erdos1066/Lower5_19_Cert.lean`](Erdos1066/Lower5_19_Cert.lean) | `cert_valid_hz_count` (384), `cert_leaf_counts` (912 / 860 / 52 / 256), `cert_partition_complete`, `cert_all_912_leaves_verified`, `checkWitness_final_sound`, `checkWitness_force_sound` | Pure-kernel `decide` verification of all 19 buckets (912 leaves, 256 forcing steps) + per-witness `SoundModel` bridge to Lemma 2.1 |
| [`Erdos1066/Lower5_19_CirclePack.lean`](Erdos1066/Lower5_19_CirclePack.lean) | `unit_circle_arc_packing`, `unit_circle_card_le_six`, `deg_six_forces_hexagon`, `lemma_3_1_extra_neighbors_le_two`, `lemma_4_2_1_deg_Lm13_le_five` | Branch-cut-free full-circle `Real.arccos` bijection on `Plane`, regular-hexagon pinning, abstract buffered-arc Lemma 3.1 cap, and full Euclidean proof of Lemma 4.2(1) |
| [`Erdos1066/Lower5_19_Soundness.lean`](Erdos1066/Lower5_19_Soundness.lean) | `detailed_nb_upper`, `detailed_final_contradiction`, `detailed_force_exact_cover`, `tight_six_forces_deg_six`, `tight_six_forces_eisenstein_sites`, `replayTrace_contradiction`, `all_912_leaves_contradiction` | Per-vertex `DetailedSoundModel`, first-principles tight-6 degree/Eisenstein-lattice pinning, and trace-scoped `replayTrace` induction over any geometric invariant |
| [`Erdos1066/Lower5_19_Intervals.lean`](Erdos1066/Lower5_19_Intervals.lean) | `cert1_D2_Y1_s2_cap` .. `cert9_D2_Znt_t3_zero`, `cert10_lemma_C_pair_overlap`, `cert12a_wstar/x1pin/x1/y/y1_sep`, `cert12b_left_end_sep`, `cert12c_right_end_sep` | Pure-kernel `Int`-scaled (`S = 10^6`) interval arithmetic (`Real.cos_bound`/`Real.sin_bound`, zero `arccos`/`atan2`, zero `native_decide`) re-certifying all Class II lemmas (Certs 1–10 & all clauses of Cert 12a/b/c) directly on `Plane` |
| [`Erdos1066/Lower5_19_PolygonalJordan.lean`](Erdos1066/Lower5_19_PolygonalJordan.lean) + [`Lower5_19_PolygonAngleSum.lean`](Erdos1066/Lower5_19_PolygonAngleSum.lean) + [`Lower5_19_OuterFace.lean`](Erdos1066/Lower5_19_OuterFace.lean) + [`Lower5_19_OuterStrip.lean`](Erdos1066/Lower5_19_OuterStrip.lean) | `exists_outer_boundary`, `outer_defect_curvature`, `outer_deg3_ge_six`, `exists_anchored_strip_7`, `alphaPlane_eq_indepNum`, `lower_5_19_of_forall_alphaPlane` | Layer-2 Pillar I: pure-Euclidean polygonal Jordan parity, simple polygon interior-angle sum, outer-face boundary cycle, Lemma A.1–A.6 curvature/defect reduction, and `AnchoredStrip7` construction |
| [`Erdos1066/Lower5_19_StripBreak.lean`](Erdos1066/Lower5_19_StripBreak.lean) + [`Lower5_19_ClassI.lean`](Erdos1066/Lower5_19_ClassI.lean) + [`Lower5_19_ClassII.lean`](Erdos1066/Lower5_19_ClassII.lean) | `exists_strip_break_data`, `baseSepPQT_sound`, `lemma_3_1_tPt_ext_le_two`, `lemma_3_2_sh/rhp1_ext_le_two`, `B_sep_*`, `re_sep_*`, `flatSepNonflat_sound`, `lemma_3_4_D1_*`, `lemma_4_1_pair_overlap`, `d2_Y1_s2_cap`..`d2_Znt_t3_zero`, `d2_cert12_*` | Layer-2 Pillar II: rigid frame isometries, Lemmas A.7–A.12 unique break (`StripBreakData`), full arbitrary-frame Class I analytic caps & separations, 8-digit pure-kernel $\tau_3 = \arccos(5/6)$ bracket, and full arbitrary-frame Class II / Cert 1–12 lifts |
| [`Erdos1066/Lower5_19_LatticeFlank.lean`](Erdos1066/Lower5_19_LatticeFlank.lean) + [`Lower5_19_Invariant.lean`](Erdos1066/Lower5_19_Invariant.lean) + [`Lower5_19_Preservation.lean`](Erdos1066/Lower5_19_Preservation.lean) + [`Lower5_19_Steps.lean`](Erdos1066/Lower5_19_Steps.lean) | `PostMergeInv.toDetailedSoundModel`, `refreshAll_sound`, `initState_sound`, `round_latSteps_sound`, `applyD2Step_sound`, `checkRoundWellFormed_sound`, `leaf_wf_contradiction` | Layer-2 Pillar III: concrete two-phase geometric invariant (`GeoInv` $\to$ `PostMergeInv`), flank-alias unification, speculative-edge invariance, Lemma C padded overlap, and multi-round replay soundness |
| [`Erdos1066/Lower5_19_Main.lean`](Erdos1066/Lower5_19_Main.lean) | **`Erdos1066.lower_5_19 : (5 * n + 18) / 19 ≤ g n`**, **`lower_5_19_mul`**, **`lower_5_19_real`**, `all_leaves_wf`, `exists_bucketHyp` | **End-to-end pure-kernel proof of $g(n) \ge \lceil 5n/19 \rceil$ directly on `Erdos1066.g` / `UnitDistancePlaneGraph`!** Pure-kernel `decide` trace well-formedness across all 19 buckets (912 leaves, 256 steps) + Round-0 `Classical.em` dispatcher |

> **End-to-End Formalization & Palomar Registry Readiness:** **Every** main theorem in this repository — **`Erdos1066.lower_5_19` ($\lceil 5n/19 \rceil \le g(n)$)**, `pollack_lower`, `g_eleven_le_four`, `upper_6_19`, `pach_toth`, and `R7/R10/R13/R16_impossible` — is an **end-to-end, unconditional, `sorry`-free Lean 4 (`v4.35.0`, `module` system) theorem** proved directly on `Erdos1066.g` / `UnitDistancePlaneGraph` (`Erdos1066/Defs.lean`), across **24 proof modules** + root + Palomar [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) (`~42.7k` lines, `3,358` build jobs, `0` warnings outside `Challenge.lean`, `0` `native_decide`), depending solely on Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]`, and verified by `lake comparator` against [`comparator.json`](comparator.json) (targeting **solely** the three headline `5/19` theorems). In parallel, the complete human-readable manuscript ([docs/PROOF_5_19.md](docs/PROOF_5_19.md), [paper/main.tex](paper/main.tex)), 50-digit outward-rounded interval certifier (`certify_5_19_intervals.py`), and standalone Python stdlib verifier (`verify_cert_5_19_standalone.py`) provide independent dual-engine verification.

### 3. arXiv-Ready LaTeX Manuscript & `5/19` Triple-Barrier Analysis (`paper/`)

- **Complete self-contained manuscript:** [`paper/main.tex`](paper/main.tex) (`amsart`, Appendices A & B, §6 end-to-end Lean 4 formalization, exact $\mathbb{Q}(\sqrt{3},\sqrt{1940987})$ Pach–Tóth $B_{16}$ realization, and §6.3 `5/19` triple-barrier analysis), [`paper/references.bib`](paper/references.bib), [`paper/main.bbl`](paper/main.bbl), [`paper/README_ARXIV.md`](paper/README_ARXIV.md), and deterministic bundles [`paper/arxiv_submission.tar.gz`](paper/arxiv_submission.tar.gz) & [`paper/overleaf_project.zip`](paper/overleaf_project.zip).
- **Exact-coordinate vector figures:** [`paper/generate_figures.py`](paper/generate_figures.py) $\to$ `paper/figures/fig1..fig4.{pdf,svg}` (zero external dependencies).
- **Automated LaTeX linter & deterministic bundler:** [`paper/lint_latex.py`](paper/lint_latex.py) & [`paper/build_arxiv_bundle.py`](paper/build_arxiv_bundle.py) (0 structural, delimiter, reference, citation, figure, or numerical errors).
- **Sharpness & Triple-Barrier Probe:** [`experiments/scripts/probe_7_barrier_above_5_19.py`](experiments/scripts/probe_7_barrier_above_5_19.py) confirming all three simultaneous walls at $c = 5/19$ (92 five-set $N_{\mathrm{pess}} = 15$ and 4 ten-set $N_{\mathrm{pess}} = 29$ forcing witnesses — 96 total — die for every $c > 5/19$; 86 terminal leaves sit at exact $5/19$ with zero slack; one-sided $L=5$ stalls at $1/4$, one-sided $L=6$ stalls at $6/23$, two-sided $L=5, 6$ close at $4/15, 7/26$, and 2-interval chord exclusion fails Lemma A.3 at deficit $6 = 6$).
- **Independent Adversarial Verification (Gates 5b, 7b, 8A, 8B, 8C):** Audited end-to-end by Claude Code Opus `xhigh`, including a clean isolated `lake build` (3,223 jobs, 0 warnings) and full `leanchecker` kernel replay across all 25 modules (`exit 0`); see [`docs/verifications/CYCLE8C_GATE8C_OPUS_AUDIT.md`](docs/verifications/CYCLE8C_GATE8C_OPUS_AUDIT.md) and [`docs/verifications/`](docs/verifications/).

---

## Repository Layout

- `Erdos1066/` — Lean 4 definitions and end-to-end verified (`sorry`-free, pure-kernel) proofs (24 modules)
- `paper/` — arXiv-ready LaTeX manuscript, exact vector figure generator, and automated linter
- `experiments/` — Python verification suite, 50-digit interval arithmetic certifier, standalone verifier, `5/19` barrier probe, and frozen certificates (`pytest` 17/17 passing)
- `docs/` — Self-contained proof manuscript (`PROOF_5_19.md`), abduction debate logs (`docs/debates/`), and independent adversarial audit reports (`docs/verifications/`)

## Quick Verification

```bash
# Verify the entire Lean 4 suite (requires Lean v4.35.0 via elan; pure-kernel `decide` modules use
# elevated `maxHeartbeats`/`maxRecDepth` resource limits and take ~7 min from a clean build)
lake exe cache get
lake build
# Optional: independent kernel replay & Palomar Comparator check
lake env leanchecker Solution
lake comparator --config=comparator.json

# Run the independent Python certificate, interval, barrier & LaTeX verification checks
uv run --directory experiments pytest -v
uv run --directory experiments python scripts/verify_cert_5_19_standalone.py
uv run --directory experiments python scripts/certify_5_19_intervals.py
uv run --directory experiments python scripts/probe_7_barrier_above_5_19.py
python3 paper/lint_latex.py
```
