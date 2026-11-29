# Cycle 3 — Independent Adversarial Audit (Layer 1 Probes 2, 3, 1 + G17 + R₁₆)

**Auditor:** Independent Data/Numerical Verifier (Claude Code Opus 5.5 fallback). Orca task `task_819844d87153`, dispatch `ctx_f756ec939f0c`.
**Date:** 2026-11-30.
**Policy:** I changed no repository files. All scratch scripts and raw outputs are in `/tmp/v1066_cycle3_audit/`.

**Independence.**
- I wrote my own exact Q(√2,√3) arithmetic, polyiamond enumerator (triangle growth), block builders, brute-force transfer matrices and max-cycle-mean, geometry, stacking analysis, periodic-quotient builder, colouring backtracker and CP-SAT models.
- Package code is used only as follows:
  - the Gate-1-audited `build_param_strip_mp` / `build_combinatorial_chain` give the reference B16 strip geometry and graph;
  - probe functions are imported only to compare against their outputs.

---

## 0. Verdict summary

| # | Item | Verdict |
|---|------|---------|
| A1 | G17 exact geometry: 136 pairs, 0 below 1, **30** unit edges, min non-edge = 2−√(2/3) uniquely at (L_in, R_in) | **PASS (exact)** |
| A2 | G17: α=6, χ=4, vd₃=1, **4-vertex-critical** (17/17 deletions 3-colourable) | **PASS** |
| A3 | G17 is the smallest χ=4 penny graph in the repo (17 < 19); `pytest` 14/14 | **PASS.** **GAP:** global minimality is not established (see D3) |
| B1 | R₃ₖ₊₁ combinatorics (k=3..6): χ=4, vd₃=1, α=k; R₁₆: n=16, m=26, α=5 | **PASS** |
| B2 | **R₁₆ geometric realisability** | **RIGOROUS IMPOSSIBILITY PROOF**, plus a tight bound: the supremum of the min non-edge distance is exactly **δ\* = 0.926708** (§B.2). The same proof covers R₇, R₁₀, R₁₃. |
| B3 | R₁₉ realisable with margin > 1 | **PASS.** Explicit realisation with min non-edge **1.074599** and edge error 5e-51 (§B.3) |
| C1 | Probe 2 topologies: geometric validity and α/n = 5/16 | **PASS, with corrections.** Exact 2-contact topologies are valid (d ≥ 1); every topology gives exactly 5/16 on all quotients. **The "3-contact" topologies are not exact:** the third pair sits at d = 1.00069 / 1.00128, so the probe's supergraph is conservative. |
| C2 | Probe 2 bugs / missed denser packings | No bug in `exact_kissing_sy` or the contact indexing. **GAP found and closed:** the antiparallel (180°-rotated) stacking was never tested. It gives 4 exact contacts per period and is still 5/16. No interlocked packings exist. The "reflected" family duplicates "parallel" through the glide symmetry. |
| D1 | Polyiamond counts {3:1, …, 11:69} | **PASS (exact).** An independent triangle-growth enumerator agrees through n=14. **No** hollow/annular, non-vertex-hereditary or triangle-free-edge polyiamond exists for n ≤ 14. |
| D2a | Probe 3A: 14523 tested, 123 (1,1) and 12 (1,2) winners, 0 realisable; top values 0.727 (D=4) and 0.724 (D=3) | **PASS (exact counts).** "0 realisable" is **strengthened**: 126/135 winners fail even as a single block, and the other 9 fail every 2-block window with independent per-block parameters (best 0.736). **Bug** in the (1,2) geometry: its arms are attached to the swapped anchors. This is harmless here, because the winner set is closed under that swap. |
| D2b | Probe 3A-ext: 74577 tested, (0,1)=12, (0,2)=12, 0 realisable | **PASS (exact counts).** All 24 fail as a single block (best 0.793). |
| D2c | Mixed-orientation words (claimed in the 3A docstring, not implemented) | **GAP, closed.** 71 extra blocks give α/n < 5/16 only on tiny 2-block rings. For every periodic word up to length 6 the asymptotic rate is ≥ 5/16. |
| D2d | Brick-wall L=4 (1,1): 4/13 combinatorial, fails geometrically | **PASS. Combinatorics not a torus artefact:** all 104 quotient tori, twisted ones included, give exactly 4/13. **The geometry is now PROVEN impossible** by a 3-line angle argument (§D2d). The probe's "best_min_dist 0.602" came from a configuration with arm-tip error ≈ 0.30. |
| D2e | **Bonus:** is brick-wall L=4 (1,2) a realisable 2D periodic 5/16 penny lattice? | **NO. PROVEN impossible** by the same argument (the arm tips are forced ≥ 1.5 apart while the inter-edge needs exactly 1). |
| D2f | 3-port wide spine (L=8): "vd₃ = 1/block" and "d=(3,4,5) gives vd₃(C₂)=3, still 9/26" | **GAP. Not reproducible:** no script or specification exists in the repo or `/tmp`. Only the consistency check α ≥ ⌈(n−vd₃)/3⌉ = 17 ≤ 18 = 9·52/26 is possible. |
| D2g | Probe 3C Y-hubs: all ratios ≥ 5/16 | **PASS on logic** (a torus ratio is a rigorous lower bound on the lattice density, so this negative result cannot be a torus artefact). The numbers were **not** re-derived independently. |
| D3 | Probe 1 engines | **PASS within scope, with GAPs.** A fine re-scan of 1A (exact), 1B and 1C (0.05° grids plus refinement) finds no χ=4 penny graph with n ≤ 16 and no near-miss ≥ 0.95. The only feasible configuration is the n=17 G17 topology (best margin 1.2056). **Engine 1D is documented but not implemented.** Several topology classes are not covered (§D3), so "n_min(χ=4) = 17" is only an upper bound. |

**Bottom line for Gate 2.**
- No Cycle 3 claim was found numerically wrong.
- Every "no sub-5/16 realisation" claim survives. The two strongest geometric negatives, R₁₆ and the brick-walls, are now upgraded from optimiser failures to **proofs**.
- The weak spot is coverage, not correctness. The negatives hold only for the specific block or topology classes searched, and Probe 1 does not establish n_min(χ=4).

---

## A. G17 (`a_g17.py`, `out_a_g17.txt`)

**Method.**
- I re-typed the 17 coordinates into my own Q(√2,√3) class (Fraction coefficients on the basis 1, √2, √3, √6).
- Each squared distance is decided by an exact zero test. Signs come from 80-digit evaluation, and every non-zero value is certified |v| > 1e-40.

**Geometry.**
- 136 pairs, **0** pairs below 1, **30** exact unit pairs. The edge set is identical to `build_g17_exact()`, and the coordinates match the package exactly.
- Min non-edge d² = 14/3 − (4/3)√6, exactly, so d = 2 − √(2/3) = 1.18350341907. It is attained **only** by (L_in, R_in).
- The next distances are 1.347775 (twice) and 1.414214.
- Degrees range from 3 to 5.

**Combinatorics** (own brute force and backtracking):
- **α = 6**, with 14 maximum independent sets. α/n = 6/17 = 0.3529, which is above both 5/16 and 1/3.
- **χ = 4.**
- **vd₃ = 1.**
- **4-vertex-critical:** all 17 single-vertex deletions are 3-colourable.
- Bonus: 29 of the 30 edges are colour-critical. Only B2–B3 is not.

**Size.** G17 is the smallest χ=4 penny graph in the repo; the others are G19 (19), R₁₉ (19) and the B16 rings (≥ 256).
- My fine re-scan shows the G17 topology admits an even larger margin, up to min non-edge 1.2056, than the exact construction's 1.1835.
- **Caveat:** neither Probe 1 nor this audit proves that no 4-chromatic penny graph with n ≤ 16 exists (§D3).

`uv run pytest -v`: **14/14 passed** (4.4 s).

---

## B. Rhombus cycles R₃ₖ₊₁ (`b_rhombus_cycles.py`, `b2_r16_bound.py`)

**Definition.**
- R₃ₖ₊₁ has hinges h₀..hₖ. Rhombus i has long diagonal hᵢhᵢ₊₁ and side vertices sᵢ, s′ᵢ.
- Edges: hᵢsᵢ, hᵢs′ᵢ, sᵢs′ᵢ, sᵢhᵢ₊₁, s′ᵢhᵢ₊₁, plus the closing edge h₀hₖ.

### B.1 Combinatorics (own brute force)

| k | n | m | α | χ | vd₃ | α/n |
|---|---|---|---|---|---|---|
| 2 (Moser spindle) | 7 | 11 | 2 | 4 | 1 | 2/7 |
| 3 | 10 | 16 | 3 | 4 | 1 | 3/10 |
| 4 | 13 | 21 | 4 | 4 | 1 | 4/13 |
| **5** | **16** | **26** | **5** | 4 | 1 | **5/16** |
| 6 | 19 | 31 | 6 | 4 | 1 | 6/19 |
| 7 | 22 | 36 | 7 | 4 | 1 | 7/22 |

Proof that α = k:
- Cover V by the k triangles {hᵢ, sᵢ, s′ᵢ} plus hₖ, so α ≤ k+1.
- If hₖ ∈ S, then h₀ ∉ S. The forced choice sᵢ or s′ᵢ then propagates and kills hᵢ₊₁ at every step, so the set cannot reach k+1.
- So α = k. Also k/(3k+1) < 5/16 ⇔ k < 5.

### B.2 Impossibility of R₁₆ (and of R₇, R₁₀, R₁₃): a rigorous proof

Take **any** planar placement in which all 26 edges have length 1 and all distinct points are at distance ≥ 1. No convexity, symmetry or simplicity is assumed. Extra unit contacts are allowed, so the proof also covers any penny graph that contains R₁₆ as a subgraph.

1. *Rhombi are rigid.* sᵢ and s′ᵢ are adjacent, and both are adjacent to hᵢ and to hᵢ₊₁. The two apexes hᵢ ≠ hᵢ₊₁ must therefore lie on opposite sides of sᵢs′ᵢ, which gives |hᵢhᵢ₊₁| = √3. The side vertices sit at hᵢ + e(θᵢ ± 30°), where θᵢ is the direction from hᵢ to hᵢ₊₁.
2. *Hinge lemma.* At each interior hinge hᵢ (i = 1..4), the four side vertices of rhombi i−1 and i lie on the unit circle around hᵢ and must be pairwise ≥ 1 apart, i.e. ≥ 60° apart in angle. So the two diagonals meet at an angle ≥ 120°, and the turning angle satisfies |εᵢ| ≤ 60°.
3. *Projection.* Let ψⱼ be the direction of link j, so ψⱼ₊₁ − ψⱼ = εⱼ₊₁. Project h₅ − h₀ = √3 Σⱼ e(ψⱼ) onto e(ψ₂):
   - |ψ₁−ψ₂|, |ψ₃−ψ₂| ≤ 60°, so those cosines are ≥ 1/2;
   - |ψ₀−ψ₂|, |ψ₄−ψ₂| ≤ 120°, so those cosines are ≥ −1/2;
   - therefore |h₅−h₀| ≥ √3·(1 + ½ + ½ − ½ − ½) = **√3 > 1**.

   This contradicts the closing edge |h₀h₅| = 1. ∎

The same projection argument gives the minimum end-to-end distance of a k-link chain: **2√3** for k = 3, **3** for k = 2 and k = 4, **√3** for k = 5, and 0 for k = 6. So **no penny graph contains R₇, R₁₀, R₁₃ or R₁₆ even as a subgraph.**
- A numerical minimisation (4000 starts per k) reproduces these four minima exactly.
- A one-box `mpmath.iv` certificate over the whole box [−60°, 60°]⁴ gives |h₅−h₀|² ≥ 3.0000000000000036.

**Tight sup-min bound.** Suppose the min non-edge distance is at least δ. Then the hinge gap is σ = 2 arcsin(δ/2), |ε| ≤ 120° − σ, and |h₅−h₀| ≥ √3(1 + 2cos ε + 2cos 2ε).
- Closing the edge then forces cos ε\* = (−1 + √(5 + 4/√3))/4, i.e. ε\* = 64.7925°.
- Hence **every** exact-edge placement of R₁₆ has min non-edge ≤ δ\* = 2 sin(60° − ε\*/2) = **0.926708**.
- 600 SLSQP starts with exact constraints reach **0.926708** exactly, at the symmetric convex hexagon with all four turnings equal to 64.79°. **So the bound is tight.**
- Consequence: the coordinator's "realizer min_ne = 0.93069" is larger than δ\*, so it must come from a configuration with edge errors (see issue I-5).

### B.3 R₁₉ is realisable

I used a symmetric family: h₃ at the origin, turning angles (a, b, c, b, a) with a = b = 55°, and c solved from |h₀h₆| = 1.
- c is found by 70-digit bisection to a bracket of width 9e-72, with a certified sign change, so an exact root exists by the intermediate value theorem.
- c\* = 54.5468808438°.
- Result: max |edge − 1| = 5e-51; the realised unit pairs equal exactly the 31 model edges; **min non-edge = 1.074599 > 1**; α = 6.
- Coordinates are in `out_b_rhombus.txt`. Vertices 0..6 are the hinges, and the closing edge is from (−0.5, −3.68521) to (0.5, −3.68521).

---

## C. Probe 2: lateral coupling of B16 strips (`c_probe2.py`, `c2_phase.py`)

**Reference geometry.** The audited `build_param_strip_mp` at 40 digits, aligned with the 2-block translation τ. I tested (α, β₁) = (20, −29), (16.834, −33.062), (17.95, −30.66) and (15, −34.5).

**Stacking analysis.**
- For each sx (1440-point grid), I build the full union of forbidden sy-intervals over every pair and every period shift k ∈ [−3, 3].
- This yields both the probe's "stack-above" kissing offset and **any interlocked valid gap** below it.
- Three families: **parallel**, **y-mirrored** (the probe's "reflected") and **antiparallel** (rotated by 180°, missing from the probe).

**Results.**
- **No interlocked valid gaps exist** for any family or parameter set. The probe's restriction to the upper branch loses nothing.
- At (20, −29):
  - parallel: densest sy\* = 5.6611646 at sx = 0.23119. Exactly **2** contacts, (7,12,0) and (30,23,0). Min inter-strip distance 1.000000000; intra-strip min 1.02277.
  - y-mirrored: the same sy\* curve (min 5.66199 and max 6.68030 on the grid, identical to parallel). The B16 alternating strip is glide-symmetric, so "reflected" is just "parallel" with relabelled vertices.
  - **antiparallel:** sy\* = 5.6600854, which is denser. It has **4 exact contacts**: (7,28,1), (7,30,1), (28,7,1), (30,7,1).
- **The probe's "3-contact" topologies are not simultaneous exact contacts.** At the best sx, the three listed pairs sit at d = 1.000000, 1.001284 and 1.000687. Treating them as edges builds a *supergraph*, so the α/n = 5/16 conclusion is conservative and still correct. However, `max_exact_contacts_per_32 = 3` is mislabelled: the maximum is 2 for parallel/mirror and 4 for antiparallel.
- My own periodic quotients (S strips × K periods, contacts taken from my geometry) give **α/n = 5/16 exactly** in every case:
  - all four parameter sets;
  - all three families;
  - S×K ∈ {2×4, 3×4 (wrapped), 2×6, 2×8};
  - n = 256, 384 or 512.

  The probe's four highlighted contact sets also reproduce 80/256, 120/384 and 160/512.
- **Why phase-dodging works.** In the alternating B16 ring, **no vertex is in every maximum independent set, and no vertex is in none of them.** Every contact pair (t₁–w, v₂–t₁, …) can be occupied together at full α. Sparse lateral contacts therefore cannot force a drop.

**Bugs.** I found none in `exact_kissing_sy`: my independent computation gives the same minima, 5.66199 on the grid and 5.66116 refined. The (i, j, k) contact indexing is also correct.

**Residual gaps** (minor):
- strips with different (α, β₁) per strip (only commensurate when L₁ is equal);
- non-parallel finite strip arrangements.

---

## D1. Polyiamond enumeration (`d1_polyiamonds.py`, `_n14.py`)

**Independent method.** BFS over edge-connected *cell* sets (lattice triangles), pruned at > N vertices. Each set's vertex set is then kept if its *induced* lattice triangles cover it and are edge-connected, which is exactly the rigid-A₂-patch condition for penny graphs.

**Counts.**
- Triangle growth gives {3:1, 4:1, 5:1, 6:3, 7:4, 8:9, 9:16, **10:35, 11:69**, 12:155, 13:327, 14:734}.
- This is **identical** to the probe's vertex-growth enumerator, with 0 over-counted and 0 missed sets.

**Why vertex growth is complete.** BFS over the triangles of any edge-connected polyiamond adds at most one new vertex per triangle, across an existing edge.

**Edge cases.** For n ≤ 14:
- no set has b₁ > 0, i.e. no hollow or annular sets. A hole needs an enclosed missing lattice point; by a hexagonal-annulus argument the smallest such ring has 18 vertices, though this was only checked computationally up to n = 14;
- no set is non-vertex-hereditary;
- no set has an induced unit edge outside every triangle.

---

## D2. Probe 3 numbers

### D2a. Probe 3A (`d2_probe3a.py`, `d3_*.py`)

**Combinatorics.** My own builder and brute-force transfer matrices reproduce **tested = 14523, (1,1) winners = 123, (1,2) winners = 12** exactly.
- The (1,1) winners split as 117 × 4/13 at n_p = 9 and 6 × 3/10 at n_p = 6.
- The (1,2) winners are 12 × 4/13 at n_p = 6.
- All 135 win in both the same and the opposite orientation.

**Geometry, with stronger necessary tests than the probe's congruent 3-block chain.**
- *Single block* (polyiamond, ports and arms, with |q_out − p_out| = D exact). A 1440-point grid followed by Nelder–Mead refinement shows that **126 of 135 are infeasible even as one block**. The (1,2) maximum is 0.910.
- *2-block window* for the 9 single-block-feasible blocks:
  - Setup: block 2 has its **own** parameter; both chiralities, both orientations and both branches are tried.
  - Results: the best min distances are **0.736** (D=4) and **0.428** (D=3).
  - The borderline D=2√3 block only touches 1.000000 at isolated points, and its 2-block value is 0.170.
  - Positive control: B16 under the same code is 2-block feasible, as expected.
- This refutes the realisability of these blocks in **any** chain or ring, congruent or not.
- The probe's top values agree with my bounds:
  - D=4: probe 0.7271 (3-block congruent) ≤ my 2-block value 0.7363.
  - D=3 (ports [5,8]): probe 0.7239 ≤ my single-block value 0.7365.

**Bug.** `test_geometry_12_block` places the **2-rhombus arm on `c_bot_idx` and the 1-rhombus arm on `c_top_idx`**, while `_build_arm_block_transfer` with arm_type (1,2) does the reverse. The geometry therefore tests the anchor-swapped block.
- This is harmless here: the 12 winners are closed under anchor swap, and every winner wins in both orientations.
- Its 15° coarse grid is also too coarse; it produces the "min_all_3blk 0.0" entries.

### D2b. Probe 3A-ext (`h_probe3a_ext.py`)
- Reproduced exactly: **tested = 74577; winners (0,1) = 12 (3/10) and (0,2) = 12 (4/13)**, all at n_p = 8. No (1,1) winner exists at n_p = 10.
- All 24 are **single-block infeasible**, with best 0.793. The probe used only a multistart realiser on a 2-block graph.

### D2c. Mixed orientation words (`d2b_mixed.py`)
- The 3A docstring promises a mixed-orientation check, but none is implemented.
- I found 71 further blocks whose small **2-block mixed rings** have α/n = 3/10 or 4/13 while both pure rates are ≥ 5/16. One example has pure rates 1/3 and 1/3.
- For periodic words up to length 6 (max-cycle-mean of the products), **every one of them has asymptotic rate ≥ 5/16**. These are small-ring frustration effects only.
- Note for Gate 2: a single finite penny graph with α/n < 5/16 would still beat 5/16, via disjoint unions. So tiny 2- and 3-block rings deserve one dedicated closure test (3 holonomy equations against k DOF). With k = 2 they are generically over-determined.

### D2d/D2e. Brick-walls (`f_brickwall.py`, `g_brickwall_geom.py`, `g2_brickwall_local.py`)

**Combinatorics.** α/n is computed on **104 quotient tori** of the infinite uniform lattice: generators (NC, s) and (0, NR) with NC·NR ≤ 24, including all twists. Every one gives exactly **4/13** for (1,1), **5/16** for (1,2) and **6/19** for (2,2), and every solve is OPTIMAL. The probe's staggered 4×3 torus is one of these twisted quotients.
- Periodic sets lift, so the lattice density is at least the largest torus ratio.
- Since all 104 tori agree, the probe's single-torus 4/13 is **not** an artefact.

**Geometry. Proof of impossibility for (1,1) and (1,2)**, valid for any realisation, periodic or not:
- The block's straight 2-row strip (S₀..S₄, C₀..C₃) is rigid.
- At **C₃** (neighbours S₄ at 150°, S₃ at 210°, C₂ at 270°), the two side vertices of the top-arm rhombus (at θ_t ± 30°) must be ≥ 60° from all three. This forces **θ_t ∈ [0°, 60°]**.
- At **C₀** (neighbours C₁ at 90°, S₁ at 150°, S₀ at 210°) the same reasoning forces **θ_b ∈ [−60°, 0°]**.
- With C₃ − C₀ = (0, 3):
  - **(1,1):** y(tip_top) − y(tip_bot) = 3 + √3(sin θ_t − sin θ_b) ≥ **3**.
  - **(1,2):** the knee hinge lemma (§B.2) gives a second bottom rhombus direction θ_b₂ ≤ θ_b + 60° ≤ 60°. So Δy ≥ 3 − √3·sin 60° = **1.5**. The (2,1) case is symmetric.
- But the two tips are q(c+1, r) and p(c+1, r−1), which are joined by the inter-edge and must be at distance **exactly 1**. Contradiction. ∎

**Numerical corroboration** (exact constraints, SLSQP):

| Model | (1,1) | (1,2) | (2,1) | (2,2) |
|---|---|---|---|---|
| Translation lattice (multistart) | 0.428 | 0.378 | 0.378 | — |
| 2-column domain (multistart) | 0.428 | 0.368 | 0.378 | — |
| Model-free local patch (block B plus freely posed U and Lo strips, all chiralities, 400 starts each) | 0.428 | 0.884 | 0.884 | 0.970 |

- (2,2) is not excluded by the angle argument, and its combinatorial value is 6/19 anyway.
- The probe's `best_min_dist 0.60219` has `best_score 0.70046`, i.e. an arm-tip error of 0.30. It is not a meaningful near-miss.
- **Bonus answer:** L=4, (1,2), inter-edge is **not** realisable as a 2D periodic 5/16 penny lattice.

### D2f. 3-port wide spine (L=8)
**GAP.** There is no construction file, script or specification in the repo or `/tmp`, so the claims cannot be audited. The only possible check is the generic inequality α ≥ ⌈(n − vd₃)/3⌉: for C₂ with m = 26 and vd₃ = 3, it gives α ≥ 17 ≤ 18, consistent with 9/26.
Please commit the builder and I will audit it in Cycle 4.

### D2g. Probe 3C Y-hubs
- I reviewed the code logic. Every torus ratio (9/26 … 5/12, minimum 55/168 = 0.3274) is ≥ 5/16.
- Because any torus ratio is a lower bound on the lattice density, this negative result is robust to torus size.
- I did **not** independently rebuild these graphs.

---

## D3. Probe 1: small-n census (`e_probe1_rescan.py`, `e2_engine1a.py`)

**Logic review.**
- Engine 1A: rhombus at u plus edge p–v, with c(u) = c(v), forcing d² = 3. Two discrete solutions. Correct.
- Engine 1B: rhombi at u and v plus the tip edge, with c(u) = c(v) and d² ∈ {3, 9, 12}. Correct; the d² filter is safe.
- Engine 1C: a Y-stopper touching three colour classes. Correct.
- χ is recomputed on the realised unit-distance graph. Correct.
- `Optional` is not imported, but `from __future__ import annotations` makes this harmless.

**Fine re-scan.**
- 1A exact: 5248 configurations, n_p ≤ 11. **0 feasible**; the best min non-designed distance is 1/√3 = 0.57735.
- 1B (0.05° grid, both branches, bounded refinement), n_p ≤ 11: n = 10..17 with 1, 2, 10, 21, 65, 151, 430 and 1048 configurations.
- 1C (0.1° grid, all four branch combinations), n_p ≤ 9: n = 11..16 with 6, 12, 66, 135, 474 and 1227 configurations.
- **Only one feasible configuration exists in total: n=17, Engine 1B, n_p = 11, the G17 topology, with χ = 4 and margin 1.2056.**
- **No near-miss with max-min ≥ 0.95 exists for any n ≤ 16.** So the coarse grids of Probe 1 did not hide any solution inside its own scope.

**GAPs and blind spots.** "n_min(χ=4) = 17" is an upper bound only.
1. **Engine 1D** (two-patch / 3-rhombus + free-vertex clashes) appears in the docstring but is **not implemented**.
2. Topologies not covered for n ≤ 16:
   - two or more separate polyiamonds joined by rhombi or edges (e.g. two patches of ≥ 5 vertices);
   - rhombus chains in series combined with polyiamond segments. Pure rhombus cycles are now proven impossible for k ≤ 5 (§B.2), but mixed cycles are not;
   - triangle-free C₄/C₅ bridges through free vertices;
   - two or more free vertices, or adjacent free vertices;
   - obstructions that need two or more "colour-transport + edge" cycles;
   - 1C is run only for n_p ≤ 9.
3. **Recommendation:** derive n_min(χ=4) exhaustively. Enumerate 4-critical planar graphs with Δ ≤ 6 and no K₄/W₅ (no odd wheels at all is possible in penny graphs), e.g. with plantri; filter by the hinge lemma; then run an exact-constraint realiser. Also check the literature for known small 4-chromatic penny graphs.

---

## Issues list (for the coordinator)

| ID | Severity | File | Issue |
|---|---|---|---|
| I-1 | Low (harmless here) | `probe_3a_polyiamonds.py::test_geometry_12_block` | The arm assignment is swapped relative to `_build_arm_block_transfer` (2 rhombi on `c_bot` instead of 1). The 15° grid is too coarse. |
| I-2 | Medium (coverage) | `probe_3a_polyiamonds.py` | The mixed-orientation check promised in the docstring is not implemented. Closed by this audit for words ≤ 6; small 2-block rings remain untested geometrically. |
| I-3 | Medium (coverage) | `probe_1_small_n_census.py` | Engine 1D is documented but missing, so n_min(χ=4) is not established. |
| I-4 | Low (labelling) | `probe_2_strip_2d.py` | "Contacts" use a tolerance of 2.5e-3 / 1e-4, so the reported 3-contact topologies are near-contacts. This is conservative for the conclusion, but `max_exact_contacts_per_32` is mislabelled. The antiparallel family is missing (now tested); "reflected" duplicates "parallel". |
| I-5 | Medium (reporting) | `realizer.py`, brick-wall optimiser, R₁₆ run | Failed runs report `min_ne` at configurations that violate the edge or tip constraints (R₁₆ 0.93069 > the provable sup 0.926708; brick-wall 0.602 at tip error 0.30). Report the exact-constraint max-min instead (SLSQP with equality constraints, as here). |
| I-6 | Low | `realizer.py` | `allow_extra_contacts` accepts d ≥ 1 − 1e-4. That is fine for discovery, but a final certificate must be exact or interval-based. |
| I-7 | Info | — | The 3-port wide-spine construction is not in the repo, so it cannot be audited. |

## Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run pytest -v -o addopts=""                          # 14 passed
for s in a_g17 b_rhombus_cycles b2_r16_bound c_probe2 c2_phase d1_polyiamonds d1_polyiamonds_n14 \
         d2_probe3a d2b_mixed d3_geom3a d3b_twoblock d3c_b16_sanity d3d_borderline h_probe3a_ext \
         f_brickwall g_brickwall_geom g2_brickwall_local e_probe1_rescan e2_engine1a; do
  uv run python /tmp/v1066_cycle3_audit/$s.py; done      # raw outputs: /tmp/v1066_cycle3_audit/out_*.txt
```
