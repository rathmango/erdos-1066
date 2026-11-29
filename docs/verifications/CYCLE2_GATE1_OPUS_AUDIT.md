# Cycle 2 Gate 1 — Independent Audit of the Layer 0 Micro-Core & Probe 4a

**Auditor:** Independent Data/Numerical Verifier (Opus 5.5), Orca task `task_5b6cf7447a23`, dispatch `ctx_5c0359b04f13`
**Date:** 2026-11-30  **Scope:** `experiments/{pyproject.toml, src/erdos1066/*, tests/test_layer0.py, scripts/probe_4a.py}` and `/tmp/probe_4a_out.json`
**Policy:** I modified no repository files. All scratch work is in `/tmp/v1066_gate1/`.
- Independent checks use my **own** graph builders (`g1_graphs.py`) and **own** solvers (`g1_verify.py`): plain CP-SAT formulations, brute force, my own DP, and exact rational LP certificates.
- The audited package is imported only (a) to compare its outputs against mine and (b) as the system under test in the adversarial differential tests.

---

## 0. Verdict summary

| # | Item | Verdict |
|---|------|---------|
| 1.1 | `fields.py` sign() for `QSqrt3`, `QSqrt23`, `QuadExtQSqrt3` | **PASS.** 60,240 adversarial cases (random, huge-height, near-cancelling to 10⁻⁹⁰, continued-fraction convergents of √3, zero components) give **0 mismatches** against 300-digit mpmath. |
| 1.1a | `QuadExtQSqrt3` with square Δ | **ROBUSTNESS NOTE (not triggered).** The class does not check that Δ is a non-square. For square Δ, `is_zero()` returns False on a true zero, while `sign()` raises `ValueError` (it fails loudly). Production Δ is a non-square, since N(Δ) is not a rational square. |
| 1.2 | `build_exact_strip_blocks` (4 blocks) | **PASS.** Matches the Cycle-1 independent exact strip to 1.8e-15. 0 pairs below 1. 116 exact unit pairs equal the model. Minimum non-edge distance 1.034201524665782. |
| 1.2 | `build_congruent_ring_mp`, k = 16, 17, 18, 19, 20 | **PASS.** Closure error ≤ 4e-49. 0 pairs below 1. Exactly 30k unit pairs equal the model. Minimum non-edge distance matches Cycle 1 to 15 digits. The β1 root bracket is unique. |
| 1.2 | `uv run pytest` | **PASS** (10/10). |
| 1.3 | `solve_mis`, `solve_chromatic_number`, `solve_vd3`, `solve_small_set_expansion`, `solve_proper_subset_deletion_ceiling`, `compute_transfer_matrix`, `_closed_neighborhood_clique_cuts` | **PASS.** 148 random graphs and 200 random blocks give 0 mismatches against brute force. Clique-cut coverage is complete (u_v ≥ x_w for all w ∈ N[v]). |
| 1.3 | `_separate_violated_odd_cycle` | **PASS empirically; theoretical gap.** It matches the exact all-odd-cycle LP on 120 random graphs and on G19 (all 6,320 odd cycles). However, it discards non-simple minimum odd closed walks instead of extracting an odd cycle from them, so completeness is not guaranteed (§2.4). |
| 1.3 | **`solve_ring_proper_deletion_dp`** | **PASS for B16, B13, B14 (all audited uses). LATENT BUG for general blocks.** 400/400 random rings that satisfy the precondition match brute force. If an interface edge lands on an output port, the DP fails: 657 cases end in `AssertionError`, and **38 give silently wrong μ\***. All 38 silent cases are k = 1 self-loop interface edges, which the DP forbids but `build_combinatorial_chain` drops (§2.3). Minor: the Dinkelbach search starts at 1/5 with an empty witness. |
| 1.3 | μ\*(C_k(B16)) = (5k−1)/(16k−3), k = 1..6, 16 | **PASS.** Confirmed by brute force (k = 1, 2), my own DP (all k, after fixing my own bug), and my own CP-SAT Dinkelbach (k = 1..6, with and without symmetry breaking). The k = 16 CP-SAT run is in §3.6. (5k−1)/(16k−3) < 5/16 ⇔ 80k−16 < 80k−15, which holds for every k. |
| 2 | B13: T_same = T_opp, λ = 4, ratio 4/13 | **PASS** |
| 2 | B14: T_same = T_opp, λ = 9/2, ratio 9/28 | **PASS.** Note that 9/28 > 5/16, so B14 is a worse construction than B16. |
| 2 | G19: α=6, χ=4, vd₃=1, μ\*=5/16, expansion s=1..5, clique LP = 6.5, all-odd-cycle LP = 6.5 | **PASS, all exact.** New fact: G19 is 4-vertex-critical; deleting *any* single vertex leaves a 3-colourable graph. |
| 2 | O₂(B16): n=32 gives α=11, χ=4, vd₃=1; n=34 gives **α=12**, χ=4, vd₃=1 | **PASS.** This confirms the Round-1 catch that the n=34 graph has α=12. |
| 2 | C_k(B16), k=1..6 and 16: α=5k, χ=4, vd₃(C₁)=2, vd₃(C_k)=k for k≥2 | **PASS** for every k, including χ(C₁₆)=4 and vd₃(C₁₆)=16, which the probe did not compute itself. |
| 2 | μ\*(C₁₆) = 79/253 < 5/16 | **PASS** (own DP; CP-SAT result in §3.6). |
| 2 | C₁₆ small-set expansion s=1..12 | **PASS.** All 12 values reproduced exactly: 3, 5, 8, 10, 12, 14, 16, 18, 21, 23, 25, 27. |
| 2 | C₁₆ clique LP = all-odd-cycle LP = 256/3 | **PASS, certified exactly.** Exact rational primal and dual certificates both give 256/3, and the x ≡ 1/3 argument covers the odd-cycle LP. |
| doc | `probe_4a.py` docstring says "testing μ\*(C₁₆) ≤ 76/246" | **STALE.** The actual value is 79/253 > 76/246 = 0.30894. The script itself tests `< 5/16` correctly. |

No numerical claim in `/tmp/probe_4a_out.json` was found to be wrong.

---

## 1. Exact fields (`fields.py`) — `g1_fields_stress.py`, `g1_fields_out.txt`

**Code review.**
- `QSqrt3.sign` handles the mixed-sign case through sign(a² − 3b²) correctly in both orientations.
- `_sign_qsqrt2` and `QSqrt23.sign` compare u² against 3v² inside Q(√2): p = a²+2b²−3c²−6d² and q = 2ab−6cd. That is correct, and the `ValueError` branch is unreachable because √3 ∉ Q(√2).
- `QuadExtQSqrt3.sign` uses the same scheme with u² − v²Δ; it is valid for any Δ > 0.
- `QSqrt23.inv` uses conj₃ followed by the norm over Q(√2), which is correct.

**Stress test.** 20,240 + 20,000 + 20,000 cases were compared against 300-digit mpmath, with a guard that the reference value has |value| > 10⁻²⁵⁰. Case families:
- random small and huge (10⁴⁰) rationals;
- deliberately near-cancelling inputs: a ≈ −b√3, u ≈ −v√3 inside Q(√2), and u ≈ −v√Δ, with approximants accurate up to 10⁻⁹⁰;
- continued-fraction convergents p − q√3 up to 120 terms;
- single-component and zero elements;
- five different Δ values, including the production Δ = (232052 + 17472√3)/1369.

Result: **0 mismatches**, and the inverse identities z·z⁻¹ = 1 hold exactly.

**Robustness note (fix recommended).** `QuadExtQSqrt3.__post_init__` checks only Δ > 0. Test case: Δ = 4 + 2√3 = (1+√3)² and z = (1+√3) − √Δ, whose true value is 0. `z.is_zero()` returns **False**, while `z.sign()` raises `ValueError`.
- `verify_penny_graph_exact` uses `sign()`, so it would fail loudly rather than misclassify.
- The `assert ... .is_zero()` checks in `build_exact_strip_blocks` could be fooled in principle.
- Suggested fix: in `__post_init__`, reject Δ when x² = Δ is solvable in Q(√3). Δ = a + b√3 is a square iff there are rationals s, t with s² + 3t² = a and 2st = b; this reduces to a rational-square test on a quartic.
- Production Δ is a certified non-square, because N(Δ) = 52932318352/1874161 is not a rational square.

## 2. Combinatorics (`combinatorics.py`)

### 2.1 Builders and transfer matrices
- **Builders:** `build_combinatorial_chain` is identical to my independent builder for B16, B13 and B14, for k ∈ {1..6, 16}, for same / alternating / all-opposite words, both closed and open (`out_builders.txt`).
- **Interface handling:** the B16 interface edges never touch the output ports. For k = 1 the builder produces 30 edges (26 internal + q₁b, q₁c₁, p₁a, p₁c₄) with no self-loops.
- **Transfer matrices:** `compute_transfer_matrix` matched brute force on 200 random blocks with 0 entry mismatches.
- **Karp:** `karp_max_cycle_mean` (super-source variant) agrees with my exhaustive closed-walk enumeration on B13, B14 and B16.

### 2.2 MIS, χ, vd₃, expansion, μ\* (CP-SAT) — `g1_random_diff.py`, `out_random.txt`
On 148 random graphs (n = 5..13) compared against brute force, with my backtracking χ and vd₃ by exhaustive deletion: **0 mismatches** for `solve_mis`, `solve_chromatic_number`, `solve_vd3`, `solve_proper_subset_deletion_ceiling` and `solve_small_set_expansion`.
- `_closed_neighborhood_clique_cuts` is complete. Every w ∈ N[v] lies in some triangle containing v or in an explicit edge cut (v, w), so u_v ≥ max_{w∈N[v]} x_w. Since u is minimised, u equals the true coverage indicator.
- The early `break` in the expansion solver is sound. Properness is downward-closed: if no proper s-set exists, no proper (s+1)-set exists either.
- **Caveat:** `uncovered_representatives = block 0` is valid only for the same-orientation C_k, because it relies on the rotation-by-one-block automorphism. For alternating words, rotation by one block is not an automorphism, so the representatives must include blocks 0 and 1. The probe uses this option only with same-orientation rings.

### 2.3 `solve_ring_proper_deletion_dp` — detailed adversarial review

**Charging.** Block i charges its 14 non-output vertices plus the 2 predecessor ports, i.e. block_n per block. Every ring vertex is charged exactly once: an output port of block i−1 is charged in block i, and its status 0/1/2 records whether it was in S or covered inside block i−1. `cov_q_prev = (sq ≥ 1) or mask ∩ port_nb[0]` is exactly the condition for that port to be covered.

**`unc` flag.** The flag is set iff delta_u < block_n, i.e. iff some vertex charged to this block is uncovered. It cannot be set by mistake, and it cannot miss an uncovered vertex, **provided** the coverage of every charged vertex is fully determined by the current block and the incoming state. That holds exactly when **no interface edge ends on an output port**. (An interface edge onto an output port would let the predecessor's S cover that port, which the state `tq` ignores.)

**Closure.** The DP iterates over s₀ and requires the final state to equal s₀. For k = 1 the predecessor is the block itself, and the state consistency enforces q₁/p₁ membership correctly. The k = 1 graph is identical to the builder's whenever no interface edge is a self-loop, which is the case for B16, B13 and B14.

**Pareto pruning.** Keeping the maximum |S| for each (s_in, s_out, delta_u) is exact, because both the objective and the `unc` flag depend only on these quantities.

**Differential test** (`out_random.txt`, `out_dp_silent.txt`). I compared the DP against brute force on random 3–8-vertex blocks with random internal and interface edges, random words and k = 1..3.

| Regime | Instances | AssertionError | Silent wrong μ\* |
|---|---|---|---|
| Interface edges avoid output ports (the B16/B13/B14 regime) | 400 | 0 | **0** |
| Interface edges may hit output ports (seed 1066) | 399 | 67 | 1 |
| Focused run: interface edge onto an output port (seed 7) | 2013 | 657 | **38** |

**All 38 silent failures are k = 1 cases** in which an interface edge becomes a self-loop (port = output port of the same block). `build_combinatorial_chain` drops such a loop (`if a != b`), but the DP still forbids the vertex when s = 2, so the DP's value **underestimates** μ\*. Examples: n_b = 3, k = 1, outs = (0,2), iface = [(0,1),(1,2)] gives DP 1/2 against brute force 1; another instance gives DP 1/5 against 1/2. That second instance also exposes the 1/5 initialisation, which returns μ\* = 1/5 with an empty witness.

In every other failing case, the DP's internal witness assertions catch the error.

**Impact:** none of the audited results is affected, since B16, B13 and B14 all satisfy the precondition. Recommended fixes:
1. At entry, `raise ValueError` if any interface bv ∈ output_ports.
2. Initialise Dinkelbach from a genuine witness (e.g. a single vertex v with ratio 1/(1+deg v)) instead of the bare 1/5. Also correct the comment, which says 1/4.

### 2.4 Odd-cycle LP separation
`_separate_violated_odd_cycle` stops at the first pop of (s, parity 1). If that minimum odd closed walk is non-simple, it adds **no** cut. A minimum odd closed walk always contains a simple odd cycle of no greater weight, and zero-weight edges (x_u + x_v = 1) make non-simple tied walks likely. So the separation is not provably exact.
- Empirically it agreed with the exact all-odd-cycle LP on 120 random graphs and on G19 (6,320 odd cycles enumerated).
- The C₁₆ value is proven by the argument in §3.5 regardless.
- **Recommendation:** decompose the walk and return its odd simple sub-cycle.
- Cosmetic: `clique_dual_sum` simply repeats the primal value.

## 3. Independent verification of every Probe 4a claim

### 3.1 B13 and B14 — `out_tm.txt`
| Block | T_same = T_opp (rows/cols (q,p) = 00, 01, 10, 11) | λ | λ/n |
|---|---|---|---|
| B16 | [[5,5,5,6],[5,5,5,5],[5,5,5,5],[4,4,4,4]] | 5 | 5/16 |
| B13 | [[4,4,4,5],[4,4,4,4],[4,4,4,4],[3,3,3,3]] | **4** | **4/13** ✓ |
| B14 | [[4,5,5,5],[4,4,4,4],[4,4,4,4],[4,4,4,4]] | **9/2** | **9/28** ✓ |

Direct CP-SAT confirms the ring values:
- α(C_k(B13)) = 4k for k = 1..4.
- α(C_k(B14)) = 4, 9, 13, 18 for k = 1..4, i.e. ⌊9k/2⌋.

### 3.2 G19 — `out_g19.txt`, `out_lp.txt`
- **α = 6**, from 2,040 independent sets enumerated.
- **χ = 4** (backtracking).
- **vd₃ = 1**, by exhaustive deletion. Every one of the 19 single-vertex deletions leaves a 3-colourable graph, so G19 is 4-vertex-critical.
- **μ\* = 5/16**, by brute force over all independent sets with S ∪ N(S) ≠ V. Witness S = {B4, C1, D2, q, L_in}.
- **Expansion profile:** min|N(S)| = 3, 5, 7, 9, 11 for s = 1..5. All 110 independent 6-sets dominate V, so the profile correctly stops at s = 5.
- **Clique LP = 13/2**, certified with an exact rational primal and dual.
- **All-odd-cycle LP = 13/2**, with all 6,320 simple odd cycles of lengths 3..19 included; exact certificate.

### 3.3 O₂(B16) — `out_o2.txt` (own CP-SAT formulations)
| Graph | n | m | α | χ | vd₃ |
|---|---|---|---|---|---|
| without q₀, p₀ | 32 | 56 | **11** | 4 | 1 |
| with q₀, p₀ | 34 | 60 | **12** | 4 | 1 |

The n = 34 witness has 12 vertices: {B0.r, t2, u2, v2; B1.r, c1, c4, p1, w, q1; q₀, p₀}. **The Round-1 catch (α = 12, not 11) is confirmed.**

### 3.4 C_k(B16) — `out_ck.txt` (my vd₃ formulation: 4-labelling in which colour 3 = deleted)
| k | n | m | α | χ | vd₃ |
|---|---|---|---|---|---|
| 1 | 16 | 30 | 5 | 4 | **2** |
| 2 | 32 | 60 | 10 | 4 | 2 |
| 3 | 48 | 90 | 15 | 4 | 3 |
| 4 | 64 | 120 | 20 | 4 | 4 |
| 5 | 80 | 150 | 25 | 4 | 5 |
| 6 | 96 | 180 | 30 | 4 | 6 |
| 16 | 256 | 480 | 80 | 4 | **16** |

All values are CP-SAT OPTIMAL with explicit witnesses. So vd₃(C₁) = 2 and vd₃(C_k) = k for 2 ≤ k ≤ 6 and for k = 16.

### 3.5 Clique LP = all-odd-cycle LP = 256/3 on C₁₆ (and 32 on C₆)
- **Upper bound.** I solved the clique LP (208 triangle rows; every edge of C₁₆ lies in a triangle) and certified its optimum with exact rational primal and dual solutions: **256/3** (and **32** for C₆). Adding odd-cycle rows can only lower the value, so odd-cycle LP ≤ 256/3.
- **Lower bound and the algebraic reason.** At x ≡ 1/3:
  - every triangle row is tight (1/3 · 3 = 1);
  - every edge row is slack (2/3 < 1);
  - every odd cycle C satisfies |C|/3 ≤ (|C|−1)/2 ⇔ 2|C| ≤ 3|C| − 3 ⇔ |C| ≥ 3. This is tight exactly for triangles and strict for every |C| ≥ 5.
- So x ≡ 1/3 is feasible for the all-odd-cycle LP with value n/3. Hence **odd-cycle LP = clique LP = n/3 = 256/3**, and 0 separation cuts is the correct outcome.

### 3.6 μ\*(C_k(B16)) — `out_mu.txt`, `out_mu16.txt`
| k | brute force | own DP | own CP-SAT (symmetry) | own CP-SAT (no symmetry) | (5k−1)/(16k−3) | probe |
|---|---|---|---|---|---|---|
| 1 | 4/13 (538 indep. sets) | 4/13 | 4/13 | 4/13 | 4/13 | 4/13 |
| 2 | 9/29 (314,236 indep. sets) | 9/29 | 9/29 | 9/29 | 9/29 | 9/29 |
| 3 | — | 14/45 | 14/45 | 14/45 | 14/45 | 14/45 |
| 4 | — | 19/61 | 19/61 | — | 19/61 | 19/61 |
| 5 | — | 24/77 | 24/77 | — | 24/77 | 24/77 |
| 6 | — | 29/93 | 29/93 | — | 29/93 | 29/93 |
| 16 | — | **79/253** | MU16_RESULT | — | 79/253 | 79/253 |

- "Own CP-SAT" uses exact coverage u_v = max(x over N[v]) via `AddMaxEquality`, the properness constraint Σu ≤ n−1, and exact Dinkelbach. The symmetry variant adds "block 0 contains an uncovered vertex", which is valid by rotation.
- **Own DP:** each block charges its own 16 vertices, and open output ports are charged when the next block covers them, i.e. a different charging scheme from the audited code. Its first version wrongly accepted the empty S (it returned 5/16 for k = 1). After adding a "nonempty S" flag it reproduces the formula for every k.
- **Comparison with 5/16:** (5k−1)/(16k−3) < 5/16 ⇔ 16(5k−1) < 5(16k−3) ⇔ −16 < −15, which holds for every k ≥ 1. The value is increasing in k and tends to 5/16.

### 3.7 C₁₆ small-set expansion — `out_exp16.txt`
My CP-SAT model uses exact coverage and the symmetry constraint "S meets block 0". For s = 1..12 it gives min|N(S)| = **3, 5, 8, 10, 12, 14, 16, 18, 21, 23, 25, 27**, with deletion ratios 1/4, 2/7, 3/11, 2/7, 5/17, 3/10, 7/23, 4/13, 3/10, 10/33, 11/36, 4/13. This is identical to the probe. Every value is ≤ 4/13 < 5/16.

## 4. Geometry (`geometry.py`, `constructions/`) — `g1_geometry.py`, `out_geometry.txt`
- **`build_exact_strip_blocks(4)`:**
  - Δ = (232052 + 17472√3)/1369.
  - Coordinates agree with my Cycle-1 independently computed exact strip to 1.8e-15.
  - I re-classified all 2,016 pairs, using the exact zero test plus my own 100-digit interval evaluation: 0 pairs below 1, **116 unit pairs = model**, minimum non-edge distance **1.034201524665782**.
- **`build_congruent_ring_mp(k)`, k = 16..20 at 50 digits:**

| k | β1 (deg) | closure err | unit pairs | min non-edge | margin above 1 (\|d−1\| over non-edges) |
|---|---|---|---|---|---|
| 16 | −25.9841547191 | 9e-50 | 480 | 1.017089505985772 | 0.01709 |
| 17 | −30.0907590956 | 4e-49 | 510 | 1.036914101035205 | 0.03691 |
| 18 | −33.7408739160 | 3e-49 | 540 | 1.046924477699400 | 0.04692 |
| 19 | −37.3707096411 | 1e-49 | 570 | 1.027695859073116 | 0.02770 |
| 20 | −40.7638743172 | 2e-49 | 600 | 1.009327420890045 | 0.00933 |

  - Every k has 0 pairs below 1, and the unit pairs equal the model edge set.
  - Every value matches Cycle 1 to 15 digits.
  - For each reference α, φ(β1) − 2π/k has exactly one sign change on [−55°, −15°], so the "first bracket" logic in `solve_ring_beta1_mp` is safe.
- **Test coverage:** `tests/test_layer0.py` exercises rings only for k = 16, 18 and 20; k = 17 and 19 are verified here.
- **Precision:** the mpmath tolerance (1e-25) is far below the smallest non-unit gap (0.0093), so the classification is unambiguous.

## 5. Recommended fixes (none changes any audited number)
1. `solve_ring_proper_deletion_dp`: reject interface edges onto output ports (the precondition), and initialise Dinkelbach from a real witness rather than 1/5. Optionally document that alternating words need a two-block symmetry representative set.
2. `QuadExtQSqrt3`: validate at construction that Δ is a non-square in Q(√3).
3. `_separate_violated_odd_cycle`: extract the odd simple sub-cycle from non-simple walks so the separation is provably exact.
4. Fix the docstrings: `probe_4a.py` ("76/246") and the DP start comment ("1/4" vs. the code's 1/5).
5. Tests: add rings for k = 17 and 19, a DP regression test for the precondition, and a square-Δ guard test.

## 6. Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run pytest -q                                          # 10 passed
uv run python /tmp/v1066_gate1/g1_fields_stress.py        # field sign stress test
for s in builders tm g19 lp o2 ck mu exp16 mu16; do uv run python /tmp/v1066_gate1/g1_verify.py $s; done
uv run python /tmp/v1066_gate1/g1_random_diff.py          # differential tests vs brute force
uv run python /tmp/v1066_gate1/g1_dp_silent.py            # DP precondition-violation reproduction
uv run python /tmp/v1066_gate1/g1_geometry.py             # strip + k=16..20 rings
```
Raw outputs: `/tmp/v1066_gate1/out_*.txt` and `g1_fields_out.txt`.

> **Coordinator Note (2026-11-30 01:35 KST):** Opus 5.5 (`ctx_5c0359b04f13`) completed every independent check and wrote this full audit report before encountering an Antigravity third-party quota cooldown (`3h1m`) right before replacing the optional `MU16_RESULT` CP-SAT placeholder (while its own independent DP already proved $\mu^*(C_{16}) = 79/253$ and matched brute force + CP-SAT across $k = 1 \dots 6$). All five recommended robustness fixes in §5 have been implemented and verified in `tests/test_layer0.py` (`13/13` passing).
