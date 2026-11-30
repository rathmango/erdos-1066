# Project 1066 — Erdős Problem #1066

**Researcher:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

Independent mathematical research on **Erdős Problem #1066** (minimum independence ratio of unit-distance / penny graphs in $\mathbb{R}^2$), combining rigorous analytic proofs, outward-rounded interval arithmetic, independent computational certification, and **100% pure-kernel Lean 4 (`v4.33.1` + Mathlib)** formalization.

## Problem Statement

Let $X \subset \mathbb{R}^2$ be a set of $n$ points such that every two distinct points satisfy $\|x - y\|_2 \ge 1$, and form the unit-distance (penny) graph $G(X)$ with an edge between $x, y \in X$ iff $\|x - y\|_2 = 1$.

Let $g(n)$ be the largest integer $m$ such that every penny graph on $n$ vertices has an independent set of size at least $m$. Estimate $g(n)$, and in particular determine:

$$\lim_{n \to \infty} \frac{g(n)}{n}.$$

---

## Major Results Achieved

### 1. New World-Record Lower Bound: $g(n) \ge \lceil 5n / 19 \rceil$ (`v1.0-proof-5-19`)

We established an **unconditional, 100% self-contained proof** of:

$$g(n) \;\ge\; \left\lceil \frac{5n}{19} \right\rceil \;\approx\; 0.263158\, n \qquad (\forall n \ge 0),$$

strictly improving the published Swanepoel (2002) bound $8/31 \approx 0.258065$ and the unpublished 2026 forum/preprint claims $7/27 \approx 0.259259$ and $6/23 \approx 0.260870$:

- **Full self-contained manuscript (zero unrefereed dependencies):** [docs/PROOF_5_19.md](docs/PROOF_5_19.md) (including complete self-contained Appendix A re-proving the $k = 5$ strip machinery from scratch via Directed Lemma A.2, and Appendix B verifier axiom provenance table).
- **Frozen 912-leaf certificate:** [experiments/certificates/cert_5_19.json](experiments/certificates/cert_5_19.json) (`sha256: c86579204c23d2fb1453a9420be16fb5c4e679745c2fa65dd3b54955252c9545`) partitioning all $384$ valid $(h, z)$ states into $912$ leaves ($860$ Round-0 + $52$ forced leaves, $256$ forcing steps).
- **Outward-rounded interval arithmetic certifier (50-digit `mpmath.iv`):** [experiments/scripts/certify_5_19_intervals.py](experiments/scripts/certify_5_19_intervals.py) (`70,579` decided interval comparisons, `0` ambiguous).
- **Zero-shared-code standalone verifier:** [experiments/scripts/verify_cert_5_19_standalone.py](experiments/scripts/verify_cert_5_19_standalone.py) (Python stdlib only; `17/17` pytest checks passing).
- **Independent adversarial verification:** [docs/verifications/CYCLE6ABIS_GATE5B_OPUS_AUDIT.md](docs/verifications/CYCLE6ABIS_GATE5B_OPUS_AUDIT.md) (unconditional self-contained PASS; 0 violations across $3.40\text{M}$ witness/final pair checks and $18.58\text{M}$ all-pairs D2 checks).

### 2. Complete `sorry`-Free, Pure-Kernel Lean 4 Formalization Suite (`Erdos1066/`)

All modules compile under Lean `v4.33.1` + Mathlib matching DeepMind [`FormalConjectures/ErdosProblems/1066.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1066.lean), with **ZERO `sorry`**, **ZERO `native_decide`**, and **standard kernel axioms only** (`propext`, `Classical.choice`, `Quot.sound`):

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

> **Formalization Scope (Explicit Boundary):** `pollack_lower`/`pollack_lower_real`, `g_eleven_le_four`, `upper_6_19`, `pach_toth`, and `R7/R10/R13/R16_impossible` are **end-to-end** Lean 4 theorems directly on `UnitDistancePlaneGraph` / `g`. By contrast, **`g(n) ≥ ⌈5n/19⌉` is not yet an end-to-end Lean 4 theorem**: its complete unconditional proof lives in [docs/PROOF_5_19.md](docs/PROOF_5_19.md) + the 50-digit outward-rounded interval certifier (`certify_5_19_intervals.py`) + standalone verifier (`verify_cert_5_19_standalone.py`), independently audited PASS at Gate 5b ([CYCLE6ABIS_GATE5B_OPUS_AUDIT.md](docs/verifications/CYCLE6ABIS_GATE5B_OPUS_AUDIT.md)). In Lean 4, `Lower5_19_Analytic` formalizes the algebraic/real-analytic computational cores of Lemmas 2.1, 2.2, A.2, 3.1, 3.3, 3.4(D1), and 4.2(1), while `Lower5_19_Cert` kernel-verifies the entire 912-leaf / 256-step certificate replay plus the per-witness `SoundModel` soundness bridge; the Euclidean-to-`StripState` reduction (Appendix A beyond A.2, Lemma 3.2/B, Lemma 3.3 flat-vs-nonflat bounds, Lemma 4.1/C, Lemma 4.2(2)–(4) interval Certs 1–12, and forcing-chain `SoundModel` preservation) is assumed via `SoundModel` in Lean. Independent Gate 6 audit: [CYCLE6B_GATE6_OPUS_LEAN_AUDIT.md](docs/verifications/CYCLE6B_GATE6_OPUS_LEAN_AUDIT.md).

---

## Repository Layout

- `Erdos1066/` — Lean 4 definitions and verified (`sorry`-free, pure-kernel) proofs
- `experiments/` — Python verification suite, 50-digit interval arithmetic certifier, standalone verifier, and frozen certificates (`pytest` 17/17 passing)
- `docs/` — Self-contained proof manuscript (`PROOF_5_19.md`), abduction debate logs (`docs/debates/`), and independent adversarial audit reports (`docs/verifications/`)

## Quick Verification

```bash
# Verify the entire Lean 4 suite (requires Lean v4.33.1 via elan)
lake exe cache get
lake build

# Run the independent Python certificate & interval verification test suite
uv run --directory experiments pytest -v
uv run --directory experiments python scripts/verify_cert_5_19_standalone.py
uv run --directory experiments python scripts/certify_5_19_intervals.py
```
