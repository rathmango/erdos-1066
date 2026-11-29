# Cycle 4 / Gate 3: Independent Adversarial Audit (Sections A–E)

**Auditor:** Independent Data/Numerical Verifier (Claude Code Opus 5.5 `xhigh`). Orca task `task_8b8b037ed406`, dispatch `ctx_de86d86c3ec2`.
**Date:** 2026-11-30.
**Policy:** I changed no repository files. All scripts and raw outputs are in `/tmp/v1066_gate3_audit/`.

**Independence.** Everything below was re-derived with my own code:
- exact Q(√3, √11) arithmetic;
- a graph6 filter written from scratch in C (`myfilter.c`);
- colouring, vd₃ and α searches;
- a rigid-patch exact-constraint realiser (`c_realize2.py`), validated on G11 (finds 1.457427);
- an independent ring and closure solver;
- CP-SAT models.

External generators: nauty `geng` / `planarg`. The package's code was imported only to compare results.

---

## 0. Executive summary

| § | Item | Verdict |
|---|------|---------|
| A1 | `pytest` | **PASS: 15/15.** (The F4 test is named `test_g11_exact_and_f4_conservation_law`.) |
| A2 | G11, exact in Q(√3, √11): 19 unit edges; unique minimum non-edge (v4, v1), d² = (7 + √33)/6, d = 1.457427107756; α = 4, χ = 4, vd₃ = 1; 4-vertex-critical | **PASS (exact).** Bonus: all 19 edges are colour-critical. |
| A2′ | Rigidity / proper penny supergraph on 11 vertices | **PASS: none exists.** G11 has exactly 4 rigid realisations (2 fan orientations each). Only the outward–outward one has no pair below 1, and it has exactly 19 unit pairs, so a 20th edge is impossible. |
| A3 | T_F4 = T_R + 𝟙 | **PASS.** Own brute force gives T_R = [[1,1],[0,1]] and T_F4 = [[2,2],[1,2]]. |
| A4 I-1 | 12-block arm swap | **FIXED.** |
| A4 I-4 | Antiparallel family and labelling | **PARTIAL.** The label is fixed and the family added, but the antiparallel quotient uses the wrong period map (p+k instead of −p−k), and `/tmp/probe_2_out.json` was never regenerated. My geometric quotient still gives **5/16** everywhere, so the conclusion is unchanged. |
| A4 I-5 | `realize_penny_graph_exact_slsqp` | **PASS with caveats:** exact equalities are enforced; there is no warm start despite the comment; "inf" means no exact solution was found. |
| A4 I-7 | 3-port wide spine | **PASS.** All 5 cases reproduce exactly; all ratios are ≥ 1/3; geometrically infeasible anyway (best 0.588). |
| B | 71 mixed small rings | **PASS: 0 realisable, with a stronger certificate** (§B). Single-block infeasible: 57/71. Full 2-block windows kill 10 more. The 4 survivors (all 13/42) fail full closure (best 0.204). Rings 40, 41 and 53 contain a **degree-7 vertex** (rigorously impossible). |
| C1 | `c_filter_g6.c` | **PASS: no bug found** in any of the 9 routines. |
| C2 | n_min(χ=4) = 11 and uniqueness of G11 | **PASS on enumeration (exact, independent, identical canonical sets 4/1/29/293/815). GAP on realisability:** that step is numerical only. 457/815 at n=11 are rigorously excluded; 358 were tested numerically and only G11 is feasible; the next best is 0.502. |
| C3 | (13, 4) | **Core G11: RIGOROUSLY CLOSED** (finite exact enumeration: only 9 penny positions; every 2-penny extension has α = 5). **Cores of size 12 and 13: GAP.** The probe never tested the 19,023 strict candidates geometrically; 13,097 of them are themselves 4-vertex-critical. My background sweep has found 0 feasible so far (§C3). |
| C4 | Clamped F4 (F4-A, F4-B) | **PASS (narrow scope).** All four F4-B Apex_K3 graphs are rigorously impossible (circumradius argument). |
| D1 | G*₁₂ | **PASS:** n=12, m=22, planar, Δ=5, W-free, K₂,₃-free, α=4, vd₃=2, not Tier-2 (it contains Moser spindles). |
| D1′ | I₁₂ minus edges | **The probe's claim is correct for 3 edges, but INCOMPLETE.** An exact CP-SAT search over all edge subsets finds **W₅-free spanning subgraphs of I₁₂ with χ = 4 (vd₃ = 1), with 4 edges deleted** (e.g. (0,5), (0,7), (2,3), (3,4)). They are not Tier-2 (10-vertex 4-chromatic induced subgraphs) and have m = 26 > Harborth(12) = 24. **No** W₅-free spanning subgraph of I₁₂ has vd₃ ≥ 2 (CP-SAT proves this INFEASIBLE). |
| D2 | Tier-1 refutation (n=16, vd₃ = 4 = n/4) | **PASS.** 33/33 witnesses are verified (planar, Δ ≤ 6, W₃,₄,₅-free, K₂,₃-free, deg 6 ⇒ W₆, vd₃ exactly 4). **25 of the 33 also satisfy Harborth's bound (m ≤ 34)**, so the refutation is robust. |
| D3 | Tier-2 (n=14: vd₃ = 2 → 1/7; none with vd₃ ≥ 3 for n ≤ 16) | **PASS on the witnesses:** 28/28 are Tier-2 with vd₃ exactly 2; 0 are realisable. **Note:** 8/28 at n=14 and **18/18 at n=15** exceed Harborth's bound. **GAP (critical):** only δ ≥ 4 was scanned at n = 14..16, but **δ ≥ 4 is not WLOG for vd₃** (only δ ≥ 3 is), so δ=3 graphs remain unscanned. Behaviour for large n (> 1/7, or ≥ 5/23) is open. |
| E | de Groot 6/23 | **No genuine gap found** in any step I checked (Sections 2, 3 and 4, including every Section 4 count and independence claim, re-derived in exact lattice coordinates). The extracted text has lost overbars and square roots, but algebra resolves each one consistently. The tight bottleneck is c = k/(4k − 1) at k = 6 (§E). |

**Bottom line for Gate 3.**
- No sub-5/16 construction survives, and no Cycle 4 number was found numerically wrong.
- Two claims need narrowing:
  1. "I₁₂ − e is 3-colourable" holds only for 3-edge deletions.
  2. "Tier-2 has no vd₃ ≥ 3 at n ≤ 16" is shown only for δ ≥ 4 at n = 14..16.
- Two certificates are only numerical:
  1. realisability of the non-G11 candidates at n ≤ 11;
  2. the (13, 4) cores of size 12 and 13, which the probe never tested.
- New rigorous facts:
  - the (13, 4) case with core G11 is closed;
  - the I₁₂ vd₃ ≥ 2 question is closed (INFEASIBLE);
  - the degree-7 obstruction explains the three "a2-inconsistent" rings;
  - Harborth's bound removes every n=15 Tier-2 witness.

---

## A. Step 4.0 hygiene

### A1. Tests
`uv run pytest -v -o addopts=""` gives **15 passed** (`pytest_out.txt`).

### A2. G11 (`a_g11.py`, `out_a_g11.txt`)

**Exact construction.** Own field Q(√3, √11) with basis (1, √3, √11, √33) and Fraction coefficients.
- Start from v₀ = (0, √11/2), v₃ = (−½, 0), v₂ = (½, 0).
- Each F4 fan is centred at the chord midpoint ± ½·(unit normal), with its rim stepped 4 × 60°; closure is checked exactly.

**Results.** 55 pairs; 19 exact unit pairs; 0 pairs below 1.
- Minimum non-edge: (v4, v1), d² = 7/6 + √33/6, i.e. d = 1.457427107756338. **It is unique**; the next distances are 1.567618 (twice) and 1.7320.
- α = 4, χ = 4, vd₃ = 1. All 11 single-vertex deletions are 3-colourable, and **all 19 edges are colour-critical.**
- Coordinates and edge set agree with `build_g11_exact()` exactly.

**Rigidity and supergraphs.**
- Each F4 fan (4 edge-sharing unit triangles) is rigid, and its rim endpoints are √3 apart.
- With |v₀v₃| = |v₀v₂| = √3 and |v₃v₂| = 1, the triangle v₀v₃v₂ is rigid. So G11 has exactly **4 realisations up to congruence** (fan L inward/outward × fan R inward/outward).

| Fan centres (x) | Unit pairs | Pairs < 1 | Min non-edge |
|---|---|---|---|
| (0.2287, 0.7287) | 20 | 9 | 0.2918 |
| (0.2287, −0.2287) | 19 | 8 | 0.2918 |
| **(−0.7287, 0.7287)** | **19** | **0** | **1.457427** |
| (−0.7287, −0.2287) | 20 | 9 | 0.2918 |

Only the outward–outward realisation is a valid point configuration, and it has exactly 19 unit pairs. Hence **no penny graph on 11 vertices properly contains G11.** This also settles C3's "extra edges inside G11" question.

### A3. F4 identity
My own brute force reproduces the identity: T_R = [[1,1],[0,1]], T_F4 = [[2,2],[1,2]], and T_F4 = T_R + 𝟙.
(F4 here is a fan with centre plus rim r₁..r₄; the input port is r₀, adjacent to the centre and r₁; the output is r₄.)

### A4. Cycle 3 issue fixes
- **I-1: FIXED.** `test_geometry_12_block` now puts 1 rhombus on `c_bot` (→ q₁) and 2 rhombi on `c_top` (→ p₁), matching `_build_arm_block_transfer`. The 10°/15° grid is still coarse; this is harmless, because Cycle 3 showed every (1,2) winner fails as a single block (≤ 0.910).
- **I-4: PARTIAL** (`a_i4_antiparallel.py`).
  - Done: the `"antiparallel"` mode (u₁ = −u₀) was added, and the label was renamed to `max_near_contacts_per_32_tol_2p5e3`.
  - **Latent bug:** `evaluate_2d_strip_lattice` ignores `reflected_alt` and maps every contact (i, j, k) to period p+k of strip 1. A strip rotated by 180° runs its periods backwards, so the correct map is −p−k.
  - **Not re-run:** `/tmp/probe_2_out.json` is still the Cycle 3 file (01:39).
  - My geometric quotient takes contacts and period labels directly from coordinates of explicit long strips. It gives **α/n = 5/16** at (α, β₁) ∈ {(20, −29), (16.834, −33.062), (17.95, −30.66)} and K ∈ {4, 6}, with 4 exact contacts per period, so the conclusion stands. Recommend fixing the map and re-running.
- **I-5: PASS with caveats.** `realize_penny_graph_exact_slsqp` is correct:
  - equalities: hinge coincidence and bridge edges with d² = 1;
  - inequalities: non-edge d² ≥ t, maximising t;
  - it reports only configurations with edge error ≤ 1e-6.

  Caveats:
  - Its docstring promises a "BFGS warm start", but it starts SLSQP from uniform random points, so it often fails to converge ("inf" means no exact-edge configuration was found).
  - The `_evaluate_coords` "I-5 guard" is a comment only.
  - It is a local method: a failure is evidence, not proof.
- **I-7: PASS** (`a_i7_widespine.py`, `out_a_i7.txt`). My own builder, CP-SAT transfer matrices, Karp and C₂ α/vd₃ reproduce the committed script exactly:

| Variant | m | λ | λ/m | α(C₂) | vd₃(C₂) | Best single-block geometry (tips ≅ port triple) |
|---|---|---|---|---|---|---|
| 2-col, (c1,c4,c7), arms (1,1,1) | 23 | 8 | 8/23 | 16 | 2 | **no exact solution** |
| 2-col, (2,2,1) | 29 | 10 | 10/29 | 20 | 2 | 0.588 |
| 3-col d = (3,4,5), (c1,d5,c7), (1,1,1) | 26 | 9 | 9/26 | 18 | **3** | 0.208 |
| 3-col, (2,1,1) | 29 | 10 | 10/29 | 20 | 3 | 0.369 |
| 3-col, (c1,d5,c8), (1,1,1) | 26 | 26/3 | 1/3 | 17 | 2 | 0.163 |

  - The "vd₃ = 1 per block" (2-column) and "vd₃(C₂) = 3 but 9/26" (3-column) claims are confirmed.
  - Every ratio is ≥ 1/3 > 5/16.
  - Geometry (my addition): the three arm tips must be an isometric copy of the collinear port triple (0,0), (0,4), (0,8). Under that constraint no case is realisable.

---

## B. Step 4.1a: the 71 mixed small rings (`b_mixed_rings.py`, `out_b_mixed.txt`)

**Enumeration.** My Cycle 3 list (same enumeration order as the probe, so the idx values coincide) splits as:
- **44** two-block rings, word [0,1]: 26 × (1,1) at 4/13, 12 × (1,2) at 4/13, 6 × (1,1) at 3/10;
- **27** three-block rings, word [0,0,1]: 18 × (1,2) at 13/42, 9 × (1,1) at 10/33.

This matches the probe.

**Necessary tests** (any ring must contain a valid single block and valid 2-block windows in the orientations used by its word):
1. **Single block** (exact |q_out − p_out| = D; grid followed by Nelder–Mead): **57/71 infeasible**, best 0.949.
   - The 37 (1,1) cases match the probe's 37; the (1,1) maximum is 0.910 (probe: 0.908).
   - The probe never applied this filter to (1,2) arms; 20 of them fail it.
2. **2-block windows** for the 14 single-feasible rings (independent per-block parameters, both chiralities, both branches): 10 fail, with best values ≤ **0.9097** (idx 45, re-run on the **full** feasible set: 0.909682).
3. **Full ring closure** for all 14 (independent per-block parameters; every chirality and branch word; closure equations solved exactly, then SLSQP max–min):

| idx | Word / ratio / arms | Exact closures found | Best ring max–min |
|---|---|---|---|
| 25 | [0,0,1], 13/42, (1,2) | 373 | 0.204 |
| 26 | [0,0,1], 13/42, (1,2) | 361 | 0.179 |
| 34 | [0,0,1], 13/42, (1,2) | 134 | 0.140 |
| 35 | [0,0,1], 13/42, (1,2) | 128 | 0.159 |
| 24 | [0,0,1], 10/33, (1,1) | 91 | 0.155 |
| 4, 5, 10, 11, 13, 14 | [0,1], 4/13, (1,2) | 78–100 | 0.129–0.211 |
| 45, 53, 56 | [0,1], 4/13, (1,1) | **0** (2 DOF against 3 closure equations) | — |

**The 5 "inf" cases.**
- **idx 40, 41 and 53: the ring graph has a vertex of degree 7.** That is the real reason `decompose_penny_graph` flags them, and it is a rigorous impossibility (penny graphs have Δ ≤ 6).
- idx 45 and 56: D = 3, not 2√3 as the request states. Their single block is feasible (1.486 and 1.242), but their full 2-block windows give 0.9097 and 0.4966, and no closure exists.

**Answer.** None of the 71 rings closes under independent angles and chiralities. For the four 13/42 three-block rings, which would beat 5/16 (n = 42, α = 13, ratio 0.3095), the best exact closure leaves pairs at distance ≈ 0.2.

---

## C. Step 4.1b

### C1. `c_filter_g6.c`: line-by-line audit, no bug found
- **`decode_g6`:** column-major upper triangle with MSB-first 6-bit groups; correct. The 256-byte line buffer is enough for n ≤ 32.
- **`has_deg_gt_6`:** correct.
- **`has_wheel_345`:**
  - The three checks are: C₃ in N(v) (common neighbour above j), C₄ (any pair with ≥ 2 common neighbours inside N(v)), and C₅ (5-walk with the minimum vertex fixed and distinct vertices).
  - All three are correct, and cover *non-induced* cycles. `verts[8]` is safe because Δ ≤ 6 is checked first, and `mask_hi` never shifts by 32 because the local index is ≤ 5.
  - **Premise check:** unit neighbours are pairwise ≥ 60° apart, and adjacent ones exactly 60° apart. A k-cycle in N(v) needs k signed ±60° steps summing to 0 mod 360° with no repeated point; this is impossible for k = 3, 4, 5. So the filter is a valid necessary condition.
- **`col3_dfs` / `is_3colorable_mask`:** MRV backtracking with S₃ symmetry breaking (v₀ gets colour 0 and its first active neighbour colour 1); complete and correct.
- **`has_indep_ge`:** standard include/exclude branching with a popcount bound; correct.
- **`vd3_le_dfs`:** enumerates every deletion set of size ≤ budget in increasing order; complete.
- **`all_size10_3col_dfs`:** every (n−10)-subset deletion. For n ≥ 10, "every ≤ 10-vertex induced subgraph is 3-colourable" ⇔ "every 10-vertex one is". The `t2 = 0` printed for n ≤ 10 is correct for non-3-colourable inputs.
- **`n13_dual`:** a4 = (α ≤ 4) and vd2 = (no single deletion is 3-colourable); correct.
- **Missing but rigorous filters (recommended):**
  - **K₂,₃-freeness** (two unit circles meet in ≤ 2 points);
  - **Harborth's bound m ≤ ⌊3n − √(12n − 3)⌋** in vd₃ mode;
  - **deg 6 ⇒ N(v) = C₆.**

### C2. Exhaustive n = 7..11 (`myfilter.c`, `c_realize2.py`, `out_c_realize2.txt`)

**Losslessness.**
- A smallest 4-chromatic penny graph G has a 4-vertex-critical induced core H.
- H is itself a penny graph (induced subgraphs of penny graphs are penny graphs), so by minimality H = G.
- Hence G is 4-vertex-critical. It is also connected, δ ≥ 3, Δ ≤ 6, planar and W₃,₄,₅-free, with m ≤ Harborth.
- Kostochka–Yancey applies because a 4-vertex-critical graph contains a spanning 4-critical subgraph. But it is not even needed: **I used the wider corridor m ∈ [⌈3n/2⌉, Harborth]** and obtained the same sets.

**Enumeration** (`geng -c -d3 -D6 | planarg | myfilter crit`): **4, 1, 29, 293, 815** for n = 7..11. After `labelg` canonicalisation these are **identical sets** to `/tmp/chi4_crit_n*.txt`.

**Realisability.** My rigid-patch exact-constraint realiser:
- rigorous rejections: K₂,₃; an edge in > 2 triangles; an A₂ closure conflict; an intra-cluster overlap; an intra-cluster non-edge at distance exactly 1; an intra-cluster edge of length ≠ 1;
- otherwise SLSQP with equalities, from least-squares-feasible starts, 64 restarts per graph.

| n | Rigorous rejections | Tested numerically | Exact-edge configs found | Feasible | Best non-G11 max–min |
|---|---|---|---|---|---|
| 7 | 2 | 2 | 1 | 0 | 0.4574 |
| 8 | 1 | 0 | 0 | 0 | — |
| 9 | 12 | 17 | 3 | 0 | 0.5774 |
| 10 | 164 | 129 | 36 | 0 | 0.4589 |
| 11 | **457** (343 K₂,₃ + 108 extra unit pair + 6 edge ≠ 1) | 358 | 36 | **1 = G11** (`J?bB@_Wxcr?`, 1.457427) | **0.5022** |

**Verdict.** Uniqueness of G11 and n_min = 11 are confirmed independently, with a large margin (the best competitor is 0.50).
- **GAP:** the 358 + 129 + 17 + 2 numerically tested graphs are excluded only by local search.
- In particular, the probe ran only 16 BFGS restarts at n = 11, and its `best_failed_min_ne = 0.0` carries no information (it keeps only failures with valid edges).
- A rigorous certificate would need, per graph, an obstruction such as interval branch-and-bound over the patch poses.

### C3. (13, 4) (`c3_g11plus2.py`, `out_c3_g11plus2.txt`)

**Two lemmas.**
1. **In a (13, 4) penny graph, δ ≥ 3.** If deg v ≤ 2, then G − N[v] has ≥ 10 vertices; it is 3-colourable or is G11-like, so its α is ≥ 4, which gives α(G) ≥ 5.
2. **An 11-vertex core is G11, induced, with no extra edges** (§A2).

**Core G11: closed exactly.** Each extra penny has ≥ 2 neighbours in G11, so it lies on an intersection of two unit circles around G11 points.
- There are 31 such intersections; **only 9 are at distance ≥ 1 from all of G11**, and each touches exactly 2 G11 vertices (outer triangle positions on rim edges).
- One extra penny always gives α = 5.
- **All 35 valid two-penny placements give α = 5.** No placement even reaches degree 3 for both extra vertices.
- **No (13, 4) penny graph has core G11.** This is rigorous and supersedes the probe's 343 → 88 → 0 SLSQP pipeline.

**Cores of size 12 and 13: GAP.**
- The probe's `/tmp/n13_a4_strict_penny.g6` (19,023 graphs) was **never geometrically tested** in any committed script.
- I found that **13,097 of them are themselves 4-vertex-critical** (core 13).
- My own n = 12 census (`geng 12 18:24 | planarg | myfilter crit`, 13 min) gives **14,011** 4-vertex-critical W-free planar candidates, 5,801 of them K₂,₃-free.
- Background realisability sweeps (`sweep_n12.json`, `sweep_n13.json`): see the status appendix. So far 0 are feasible, and the best is 0.457.
- I did not re-derive the plantri n = 13 counts (79,645 → 19,023).

### C4. Clamped F4 (`probe_4_1b_clamped_f4.py`, `/tmp/probe_4_1b_f4_out.json`)
- **F4-A:**
  - B₁₅(F4) has λ = 5 and ratio 1/3.
  - The tests cover a single periodic rim edge (r₁/r₂/r₃ → 8 targets) on a 4-block ring, and 1–3 rim-to-rim edges between two strips. None gives a combinatorial α/n < 5/16, so geometry is moot.
  - **Scope is narrow:** the comment says single and double edges in 1D, but only single edges are coded; only B₁₅(F4) is tested; and only 4-block rings.
- **F4-B:** all four Apex_K₃ graphs are **rigorously non-realisable**.
  - Rhombus tips and F4 rim endpoints both sit at distance exactly √3 from the apex.
  - So the unit triangle {1, 2, 3} would have to be inscribed in a circle of radius √3, but its circumradius is 1/√3.
  - The 10-vertex member (3/10) is also excluded by n_min = 11.

---

## D. Step 4.2a: Probe B2-0

### D1. Carbon High's constructions (`d_ico.py`, `d_ico2.py`)
- **G*₁₂** (rebuilt from the description): n = 12, m = 22 (≤ Harborth 24), planar, Δ = 5, W₃,₄,₅-free, K₂,₃-free, **α = 4, vd₃ = 2 exactly**, tier-2 flag 0. It contains R₇ (Moser spindle) substructures, i.e. 2 rhombi plus a chord. **PASS.**
- **I₁₂ minus edges.** An exact CP-SAT search over **all** edge-deletion sets D, with three constraint families:
  - wheel destruction: an OR over each wheel's 10 edges;
  - non-3-colourability: for each of the 4,955 inclusion-minimal monochromatic edge sets M(c) over all 3¹¹ colourings, at least one edge of M(c) is kept;
  - vd₃ ≥ 2: the same for I₁₂ − D − v for every v.

  Results:
  - **There is a W₅-free spanning subgraph with χ = 4, and the minimum is 4 deleted edges.** Witness: delete (0,5), (0,7), (2,3), (3,4) from `nx.icosahedral_graph()`. The result `Kg@GFCrEk[n_` is planar and K₂,₃-free, has m = 26 and vd₃ = 1, and has **4 induced 10-vertex 4-chromatic subgraphs** (not Tier-2). With m = 26 > 24 it is also excluded by Harborth.
  - **vd₃ ≥ 2: INFEASIBLE.** No W₅-free spanning subgraph of I₁₂ has vd₃ ≥ 2.
  - So the probe's "I₁₂ − 3e is 3-colourable" is true but does not answer "all ways": 4-edge deletions give vd₃ = 1, and nothing reaches 2.
- **328 coupled G11 foams (max 1/11):** not re-derived.

### D2. Tier-1 refutation (`/tmp/b20_m4_n16_vd4_strict.g6`)
- `myfilter vd 4` confirms all 33 (planar by networkx, δ = 4, Δ ≤ 6, W₃,₄,₅-free, K₂,₃-free, deg 6 ⇒ W₆). `vd 5` confirms none, so **vd₃ = 4 = n/4 exactly.**
- Edge counts: {33: 7, 34: 18, 35: 6, 36: 1, 40: 1}. **25 of the 33 satisfy Harborth (m ≤ 34)**, so Tier-1 + Harborth also hits the 4CT bound n/4. **PASS.**

### D3. Tier-2
- **n = 14 strict (`b20_m4_n14_t2_strict.g6`):**
  - 28/28 are verified Tier-2 (all 10-vertex induced subgraphs 3-colourable) with **vd₃ = 2 exactly**.
  - Edge counts are {28: 6, 29: 14, 30: 7, 31: 1}: **8 exceed Harborth(14) = 29.**
  - My realiser: 5 are rigorous rejections (closure conflict, or a forced edge of length ≠ 1); the other 23 admit **no** exact-edge configuration. This agrees with the probe's "23 A₂-consistent, 0 realised".
- **n = 15 strict (`b20_m4_n15_t2_strict.g6`):** 18/18 are Tier-2 with vd₃ = 2, but **every one has m ∈ {32, 33} > Harborth(15) = 31**, so none can be a penny graph.
- **Critical adversarial point: the δ = 3 gap.**
  - A vertex of degree ≤ 2 can be deleted without changing vd₃, so δ ≥ 3 is WLOG for maximising vd₃/n. **δ ≥ 4 is not WLOG**: a degree-3 vertex can be essential (G11 has nine of them).
  - So the scans at n = 14, 15, 16 (δ ≥ 4 only) do **not** establish "no Tier-2 graph with vd₃ ≥ 3 for n ≤ 16". The statement holds only for n ≤ 13 (δ ≥ 3, exhaustive) and for δ ≥ 4 at n = 14..16.
  - Recommendation: a plantri `-pc1m3` run at n = 14 with m ≤ 29 (Harborth), Tier-2 and K₂,₃ filters.
- **Gluing / periodic constructions:**
  - Disjoint unions give exactly 1/7.
  - 1-sums keep planarity and Tier-2 (a 1-sum of 3-colourable graphs is 3-colourable), but violate Δ ≤ 6 for these δ ≥ 4 witnesses (8 ≤ deg sum).
  - I found no construction beating 1/7, but none of this bounds vd₃/n for large n. The threshold ρ < 5/23 ≈ 0.217, needed for a vd₃ proof to beat 6/23, is far above every observed Tier-2 value (≤ 1/7). **Open (GAP).**
  - **Recommendation:** add Harborth and K₂,₃-freeness to the Tier-2 definition. Both are cheap, rigorous, and remove many witnesses.

---

## E. Step 4.2b: de Groot, *A 6/23 bound for penny graphs* (`/tmp/degroot_6_23.txt`, `e_degroot_mc.py`)

**Method.** I read the whole extracted text and re-derived each step. `opendataloader-pdf` could not run (no Java runtime); `pdftotext` drops the same overbars.

**Extraction artefacts, resolved by algebra.**
- Overbars are lost. For example, q_{i+1} − q_i = **ω̄**e_i + ωe_{i+1}, t_{i+1} − t_i = ω̄e_i + ωe_{i+2}, and p_a − q_b = **ω̄**e_b + e_{b+1} + …
- Square roots are lost: 2H(a, 0) = cos a + **√3** sin a − 1, and |·| ≥ √3.
- With the bars restored every identity holds; without them several are false (e.g. |q_{i+1} − q_i| would be ≈ 2). **This is not a gap**, but anyone checking the paper must read the PDF glyphs.

**Steps I verified in full** (logic, algebra and counting):
- **Section 2:**
  - L2.1 (deletion criterion) and C2.2 (k ≤ 6 ⇔ 3k − 1 ≤ 17k/6).
  - L2.3 (planarity, Δ ≤ 6, 2-connectivity; both cut-vertex cases).
  - L2.4 (both branches, including the identities cos β + cos γ − 1 − cos(β + γ) = 4 cos((β+γ)/2) sin(β/2) sin(γ/2) and the ξ ∈ (0, 1) numerator/denominator factorisations).
  - L2.5 (angle sum ⇒ Σ(4 − j)D_j ≥ 6).
  - L2.6 (gap and excess accounting; disjointness of nontriangular-edge gaps and concave-run turns).
  - L2.7 (D ≤ 10, k ≤ 6, chord exclusion by deficit ≤ 5, both parities, the D = 1 exception).
  - L2.8 (the interval induction N + A ≥ d₃, the single-nontriangular-edge patch with E ≤ 10 and both parities, and A ≥ B + 6).
- **Section 3:**
  - L3.1, L3.2(1)–(5) and L3.4 (including H(a, b) ≥ 0).
  - L3.3: both "at most two" and "at least two", including |S_i| = ⌊i/2⌋ + 3 ≤ 6 and the p₋₁ double-sharing case.
  - L3.6 (neighbourhood list of 15 + |C| ≤ 17).
  - L3.7 (non-reflexity bound cos∠CBD ≥ ½ and ∠ABD < 2π/3; the |B − C|² formula and the endpoint argument).
  - L3.8 (3.2) chain and (3.3) (both a ≤ π/6 and a ≥ π/6 cosine-rule reductions down to (d − 1)(d − 2) ≤ 0).
  - L3.9: separated breaks (half-weights ≤ 1); adjacent breaks via the isosceles identity ½(π/3 + ∠s q r) ≥ π/3; h ∈ {1, 2, 3}; τ_{h+1} > 0.
- **Section 4:** every neighbourhood list and independence claim of L4.1–L4.9, recomputed in the normalised lattice coordinates (4.8):
  - L4.2 cases 1–3 for h ≤ 2 and h = 3: 15 + 2 = 17, and 14;
  - L4.3: 16 + 1 = 17, and 14 for h = 3;
  - L4.4: 16 + 2 = 18, forcing u, v;
  - L4.7: 12 + 2 + 2 + 2 = 18, forcing a, b, c, d; also b = r₄ and u = s₇;
  - L4.8: 13 + 2 + 3 = 18, forcing e, f, g;
  - L4.6: 20 + 1 + 2 + 2 = 25 for 9 vertices, with 150 ≤ 153;
  - L4.9: 25 + 6 = 31 for 11 vertices, with 186 < 187.

  All pairwise lattice differences used are non-unit (squared norms in {3, 9, 12}).

**Independent Monte-Carlo** (200,000 turn vectors with Σ τ < π/3, weighted towards the boundary):
- L3.2(1)–(5) and L3.4 never fail. The infima are √3, √3, 1⁺ (only as τ → π/3), 2, √3 and √3.
- The independent sets of L3.6, L4.4, L4.6, L4.8 and L4.9 never have a pair below 1. The infimum 1 for L4.9 occurs only at τ₄ = 0, which h = 3 excludes (τ₄ > 0); the probe reports 1.00000077.

**Checked logically, not exhaustively** (residual risk, not identified gaps):
- the simplicity and cyclic-order assertions used to apply L2.4 inside L3.3 and L3.5;
- the sector placement of s_i, r_{i+1} at p_{i+1} in (3.3), which relies on Figure 1 together with L3.7's convexity;
- L2.6's "up to a collinear limiting case" (harmless: the angle bound still holds).

**Verdict (Q1).** I found no genuine gap. The argument appears rigorous at the level of a careful referee check. Note that it was mostly AI-generated (see its acknowledgements), which argues for an independent human referee or a Lean formalisation of Sections 3–4 before relying on it.

**Where 6/23 is tight (Q2).**
- The deletion threshold is 6|N(S)| ≤ 17|S|. Corollary 2.2 needs 3k − 1 ≤ 17k/6, i.e. **k ≤ 6, with equality at k = 6** (6·17 = 102 = 17·6).
- This is the family c_k = k/(4k − 1): k = 8 gives 8/31 (Swanepoel), k = 7 gives 7/27, **k = 6 gives 6/23**, k = 5 gives 5/19 ≈ 0.2632, k = 4 gives 4/15.
- Within the proof:
  - the forcing Lemmas 4.4, 4.7 and 4.8 use exact equality |N(S)| = 18 = 3·6;
  - the final contradictions have slack 3 (L4.6: 150 vs 153) and **slack 1 (L4.9: 186 vs 187)**.

  So **L4.9 is the tightest step**, and Corollary 2.2 at k = 6 is the structural ceiling.
- **To pass 6/23 to 5/19:**
  - only 5-sets with 14 neighbours would remain deletable;
  - the boundary chain shrinks to 7 vertices (D ≤ 8);
  - every equality-forcing step would need 5-sets with exactly 15 neighbours.

  In the triangular lattice, independent sets reach |N|/|S| → 2, so a large enough forced patch would contradict any c < 1/3. The difficulty is forcing that patch with 5-sets alone. Extending the forcing is **plausible but not evident**; a 6-set with 17 neighbours is no longer a contradiction, so L4.2 and L4.3 would have to be rebuilt from 5-sets.

---

## Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run pytest -v -o addopts=""                                   # 15 passed
cc -O2 -o /tmp/v1066_gate3_audit/myfilter /tmp/v1066_gate3_audit/myfilter.c
geng -cq -d3 -D6 11 17:21 | planarg -q | /tmp/v1066_gate3_audit/myfilter crit   # 815 (identical canonical set)
for s in a_g11 a_i4_antiparallel a_i7_widespine b_mixed_rings c3_g11plus2 d_ico d_ico2 e_degroot_mc; do
  uv run python /tmp/v1066_gate3_audit/$s.py; done
uv run python /tmp/v1066_gate3_audit/c_realize2.py 64 7,8,9,10,11
uv run python /tmp/v1066_gate3_audit/sweep.py /tmp/v1066_gate3_audit/my_crit_n12.txt /tmp/v1066_gate3_audit/sweep_n12.json 16
uv run python /tmp/v1066_gate3_audit/sweep.py /tmp/v1066_gate3_audit/n13_strict_crit.txt /tmp/v1066_gate3_audit/sweep_n13.json 16
```

## Appendix: background sweep status (core 12/13 for (13, 4); 16 restarts per graph)
- **n = 12 core census** (14,011 4-vertex-critical W-free planar candidates from my own geng run; `sweep_n12.json`): at the time of writing, 1500 lines processed. Rigorous rejections: {'intra-cluster extra unit pair': 152, 'K23': 603, 'intra-cluster edge of length != 1': 2}. Numerically tested: 744. **Feasible: 0.** Best exact-edge max–min: 0.4574. The sweep is still running in the background (about 6 graphs/s) and updates the JSON file every 500 lines.
- **n = 13 core (13,097 4-vertex-critical α = 4 graphs from the probe's strict list; `sweep_n13.json`):** started, but slow (over 1 s per graph). It is still running, and its result will appear in the JSON file. Until it finishes, (13, 4) with a core of size 12 or 13 remains a **GAP**.
