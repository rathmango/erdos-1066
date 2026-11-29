# Cycle 1 Independent Numerical / Geometric Audit — Project 1066 (Erdős #1066)

**Auditor:** Independent Data/Numerical Verifier (Opus 5.5), Orca task `task_9aed540bea64`, dispatch `ctx_27f4d1b4f0c6`
**Date:** 2026-11-30 (local)  **Brief:** `docs/verifications/CYCLE1_AUDIT_BRIEF.md`
**Policy:** I modified no repository files. I wrote every script from scratch under `/tmp/v1066_cycle1/`. I did not read, run, or trust any file from the earlier session's `/tmp/v1066/`. I read the primary sources directly: page renders of `Pach-Toth-1996.pdf` (its text layer is font-garbled, so I used rendered pages), `pdftotext` output of `Swanepoel-2002.pdf`, `penny_7_27.pdf` and `penny_6_23.pdf`, and an automatic dot extraction from `figs/fig1_crop.png` and `figs/fig2_crop.png`.

All scripts run with `cd /Users/mingyu/erdos-1066/experiments && uv run python /tmp/v1066_cycle1/<script>.py`. The figure scripts use `uv run --with pillow ...`, an ephemeral environment that leaves the project untouched. Each script's raw output is stored next to it as `*_out.txt`.

---

## 0. Verdict summary

| # | Item | Verdict | Key verified number(s) |
|---|------|---------|------------------------|
| 1a | Lower-bound ordering 1/4<9/35<8/31<7/27<6/23<5/19<2/7<1/3 | **PASS** | Consecutive gaps 1/140, 1/1085, 1/837, 1/621, 1/437, 3/133, 1/21 |
| 1b | Upper-bound ordering 5/16<6/19<1/3 | **PASS** | 6/19−5/16=1/304, 1/3−6/19=1/57 |
| 1c | ⌈n′/3⌉ = ⌈5n′/16⌉ for n′=0..15 | **PASS (no counterexample)** | Holds for all 16 values. Hence 5k+⌈n′/3⌉ = ⌈5n/16⌉ for every n ≥ 16 (checked n ≤ 2000) |
| 1c′ | How Pach–Tóth handle the remainder | **PASS, minor wording note** | Paper: "⌊n′/3⌋ disjoint triangles and an extra edge, if necessary". The remainder contributes α = ⌈n′/3⌉ (for n′≡1 mod 3 the leftover is a single vertex, not an edge) |
| 1d | de Groot 7/27: 7\|N\|≤20\|S\| ⇔ \|S\|/(\|S\|+\|N\|)≥7/27 | **PASS** | Exact equivalence. Certificates (7,20) [equality], (6,17), (10,28) all satisfy it |
| 1d′ | de Groot 6/23: 6\|N\|≤17\|S\|; (11,31) | **PASS** | 186<187; 11/42=0.261905>6/23=0.260870; recount 25+2+2+2=31. Also (6,17) [equality], (5,14), (9,25) |
| 1e | Swanepoel Lemma 9/10 arithmetic, m=8 vs m=7 | **PASS** | ⌊a/2⌋+6≤m ⇔ a≤2m−11. m=8 always yields an unbroken triple with a≤4<6, a contradiction. m=7 fails exactly when the break is at i=3 (then a=4=2m−10) |
| 2.1 | G19: all 171 distances ≥ 1 (exact) | **PASS** | 0 pairs with d<1. Two independent exact engines agree |
| 2.2 | G19 unit edges, minimum non-edge distance | **PASS** | **34** unit edges. Minimum non-edge d = **2−√(2/3) = 1.18350341907227…**, attained only by (L_in, R_in) |
| 2.3 | α(G19), χ(G19) | **PASS (α), NEW FACT (χ)** | α=6 for both the full 34-edge graph and the drawn 31-edge graph. **χ=4** for both (not 3-colorable) |
| 2.4 | Coordinates vs Fig. 1 | **PASS** | Maximum deviation 0.0036 unit (sub-pixel). The drawn figure omits 3 genuine contacts: B2B3, B2C2, B3C3 |
| 3.1a | B1 graph vs Fig. 2 | **PASS** | 50 dots extracted. Model fits B1 with max residual 0.0037. B2 is flipped and B3 is flipped again (max deviation 0.004) |
| 3.1b | 4×4 max-plus transfer matrices | **PASS** | **T_same = T_opp = [[5,5,5,6],[5,5,5,5],[5,5,5,5],[4,4,4,4]]** |
| 3.1c | Maximum cycle mean | **PASS** | **λ = 5**, also for any mix of orientations |
| 3.1d | α(C_k), α(O_k), k=1..10 | **PASS, no exception** | α(C_k)=5k for all k=1..10 and all 2^k orientation words (k=1 included). α(O_k)=5k+1 |
| 3.2a | Alternating straight strip | **PASS, exact algebraic** | The strip is automatically a pure translation (glide-reflection squared). Fig. 2 parameters are valid (min 1.0333). Optimum min = 1.05047. **Exact realization in Q(√3,√Δ)** with min non-edge 1.034201524665782…, exactly 116 unit edges on 64 vertices, CP-SAT α=21 |
| 3.2b | Same-orientation k-fold rings | **PASS with correction** | Valid **only for k ∈ {16,17,18,19,20}**. Smallest valid k=16 (max-min non-edge 1.01709). k=18 gives max-min 1.04692. k=14, 15, 21, 22 (and 12, 24) are invalid |
| 3.2c | Accidental unit distances | **PASS** | None in any verified configuration. Unit-distance graph = combinatorial graph (30k edges for rings, 26k+4(k−1) for strips) |

**Discrepancies and bugs found (details in §4):** (i) χ(G19)=4, not 3. (ii) Fig. 1 draws only 31 of the 34 genuine contacts. (iii) The two transfer matrices are identical, so orientation does not matter combinatorially. (iv) Pure same-orientation congruent rings exist only for k=16..20; the brief's ranges {12..24}/{14..22} are partly invalid. (v) The literature review says p_i,q_i "eliminate 4 spine vertices"; they actually eliminate a, b (spine) and c1, c4 (second column). (vi) I found no all-Q(√3) exact strip up to height 60. The exact strip I did find lives in a degree-4 field.

---

## 1. Audit 1 — Literature constants, fractions, remainder identities (`a1_constants.py`, `a1_out.txt`)

All arithmetic uses exact `fractions.Fraction`; decimals use 30-digit `Decimal`.

### 1a/1b. Values and ordering
| Fraction | Decimal | | Fraction | Decimal |
|---|---|---|---|---|
| 1/4 | 0.250000000000000 | | 5/19 | 0.263157894736842 |
| 9/35 | 0.257142857142857 | | 2/7 | 0.285714285714286 |
| 8/31 | 0.258064516129032 | | 1/3 | 0.333333333333333 |
| 7/27 | 0.259259259259259 | | 5/16 | 0.312500000000000 |
| 6/23 | 0.260869565217391 | | 6/19 | 0.315789473684211 |

- Both chains are strictly increasing (**PASS**).
- Every lower bound on the list is m/(4m−1) for m = 9, 8, 7, 6, 5, 2, 1, plus 1/4 as the m→∞ limit.
- 6/23−7/27 = 1/621, matching de Groot's text. The peer-reviewed gap is 5/16−8/31 = 27/496 ≈ 0.054435.
- Bonus check: the deletion threshold for c=5/16 is |N(S)| ≤ (11/5)|S|. That confirms the literature review's "2.2".

### 1c. Remainder identity — **no counterexample**
⌈n′/3⌉ = ⌈5n′/16⌉ holds for every n′ = 0..15. The pairs are (0,0), (1,1), (1,1), (1,1), (2,2), (2,2), (2,2), (3,3), (3,3), (3,3), (4,4), (4,4), (4,4), (5,5), (5,5), (5,5); the full table is in `a1_out.txt`.

The 6/19 analogue ⌈n′/3⌉ = ⌈6n′/19⌉ also holds for n′ = 0..18.

**What the paper does** (p.3, read from the page render): "If n is not a multiple of 16, then prepare a chain consisting of ⌊n/16⌋ blocks B_i. Arrange the remaining n′ < 16 vertices into ⌊n′/3⌋ disjoint triangles and an extra edge, if necessary." The remainder contributes α = ⌈n′/3⌉. When n′≡1 (mod 3) the leftover is one isolated vertex rather than an edge, so "extra edge" is loose wording that does not change α. Since 5k + ⌈n′/3⌉ = 5k + ⌈5n′/16⌉ = ⌈5n/16⌉ (verified for all n = 16..2000), the bound is tight. The theorem is stated only for sufficiently large n, because it needs ⌊n/16⌋ to be at least the minimum closable ring size (see §3.2b and the remark in §4).

### 1d. de Groot deletion criteria (`penny_7_27.pdf` Lemma 2.1 / Cor 2.2; `penny_6_23.pdf` Lemma 2.1 / Cor 2.2)

**The equivalences are exact.**
- α(G) ≥ |S| + c(n−|S|−|N|) ≥ cn ⇔ |S|(1−c) ≥ c|N|.
- For c = 7/27 this is 20|S| ≥ 7|N|; for c = 6/23 it is 17|S| ≥ 6|N|.
- I checked both equivalences exhaustively on 1≤|S|<40, 0≤|N|<130 (**PASS**).

**Small-set expansion.**
- 7(3k−1) ≤ 20k holds exactly for k ≤ 7, and 6(3k−1) ≤ 17k exactly for k ≤ 6. This matches both Corollaries 2.2.

**Certificates printed in the notes:**
| Note | Lemma | (\|S\|, \|N\|≤) | Test | \|S\|/(\|S\|+\|N\|) |
|---|---|---|---|---|
| 7/27 | 4.2, 4.4 | (7, 20) | 140 ≤ 140 (equality) | 7/27 |
| 7/27 | 4.3, 4.8, p.13 | (6, 17) | 119 ≤ 120 | 6/23 |
| 7/27 | 4.9 | (10, 28) | 196 ≤ 200 | 5/19 |
| 6/23 | 4.2 cases 1–3, 4.3 | (6, 17) | 102 ≤ 102 (equality) | 6/23 |
| 6/23 | 4.2 case 3 (h≤2), 4.3 (h=3) | (5, 14) | 84 ≤ 85 | 5/19 |
| 6/23 | 4.6 | (9, 25) | 150 ≤ 153 | 9/34 |
| 6/23 | 4.9 | **(11, 31)** | **186 < 187** | **11/42 = 0.261905 > 0.260870** |
| 6/23 | 4.4 | (6, 18) | 108 > 102. Correctly used as *forced equality* via Cor 2.2, not as a violation | — |

**Recounts of the listed neighbour sets.**
- (11,31): |S| = 11 distinct labels. The fixed list {p−1,p1,p3,p4,p5,p7,p8,q0,q1,q2,q5,q6,q8,r3,s3,b,t4,t6,x,y,u,c,e,f,g} has 25 elements, and 25+2+2+2 = 31 ✓.
- 7/27 Lemma 4.2: 16 boundary neighbours + {t6,t7} + 2 = 20 ✓.

**Scope:** I verified only the arithmetic and the set counts. The geometric claims in these unverified preprints (independence, neighbourhood containment) are not audited here.

### 1e. Swanepoel (2002) Lemma 9 / Lemma 10 (read from the PDF text)
- **Lemma 9** (p.660): k := ⌊a/2⌋+6 points with at most 3k−1 neighbours. Lemma 1 forces k > m ⇔ a ≥ 2m−10. Contrapositive: k ≤ m ⇔ a ≤ 2m−11. I verified both directions exactly for m = 5..10 and a = 0..99.
- **Lemma 10** (p.661): s_i = r_{i+1} for all i = 1..2m−6 except at most one index.
- **Conclusion of Thm 1** (p.665): "We apply Theorem 4 with m = 8. By Lemma 10 … for some a ≤ 4. However … a ≥ 2m−10 = 6."

I checked exhaustively over the break position b ∈ {none, 1, …, 2m−6}:
- **m=8:** the smallest unbroken-triple start is a = 2, 3, 4 for b = 1, 2, 3 and a = 1 otherwise. The maximum is 4, as Swanepoel states, and 4 ≤ 5 = 2m−11. A contradiction follows in every case ✓.
- **m=7:** if b = 3, the unbroken runs are {1,2} and {4..8}, so the first triple starts at a = 4 = 2m−10. Lemma 9 then gives no contradiction.
- Restricted to the brief's window {1..2m−9}: for m=7 = {1..5}, a break at 3 leaves no unbroken triple at all. For m=8 = {1..7}, every break position leaves one (a ≤ 4).

So exactly one break, at position 3, is what blocks m=7 (c = 7/27) inside Swanepoel's argument (**PASS**).

---

## 2. Audit 2 — G19, the 19-vertex Chung–Graham/Pach graph (`a2_g19.py`, `a2_out.txt`)

**Exact engines.**
- **E1:** my own field Q(√2,√3). Elements are a+b√2+c√3+d√6 with Fraction coefficients, so the zero test is exact. Signs come from 60-digit evaluation with a nonzero guard.
- **E2:** sympy simplification of every d²−1, cross-checked pair by pair (all 171 agree).
- The brief's coordinates were used verbatim, with 1/√6 = √6/6 and 1/(2√3) = √3/6.

**Results.**
1. **All 171 pairwise distances are ≥ 1.** 0 pairs fall below 1 (**PASS**).
2. **Unit-distance edges: exactly 34.**
   - Lattice: 23. These are A1A2, A2A3; A1B1, A1B2, A2B2, A2B3, A3B3, A3B4; B1B2, B2B3, B3B4; B1C1, B1C2, B2C2, B3C3, B4C3, B4C4; C1C2, C3C4; C1D1, C2D1, C3D2, C4D2.
   - Rhombi: 2 × 5 = 10.
   - pq: 1.
3. **Minimum non-edge distance.**
   - d²_min = 14/3 − (4/3)√6 exactly, so d_min = **2 − √(2/3) = 1.183503419072273967…**, attained only by (L_in, R_in).
   - Sympy confirms (2−√(2/3))² = 14/3 − 4√6/3.
   - The next distances are 1.3477747 = √(1+√6/3) for (C2,L_in) and (C3,R_in), then 1.4776682 = √(3−√6/3) for (p,R_in) and (q,L_in).
4. **α and χ** (brute force over all 2^19 subsets, CP-SAT, exhaustive backtracking, and CP-SAT k-colorability):

| Graph | \|E\| | α (brute) | #max indep. sets | α (CP-SAT) | 2-col | 3-col | χ |
|---|---|---|---|---|---|---|---|
| Full unit-distance graph | 34 | **6** | 110 | 6 OPTIMAL | no | **no** | **4** |
| Drawn Fig. 1 subgraph (B2B3, B2C2, B3C3 removed) | 31 | **6** | 190 | 6 OPTIMAL | no | **no** | **4** |

   - Explicit 4-colourings are printed and checked.
   - The paper's certificate also checks out on both graphs: removing q leaves 18 vertices covered by the 6 shaded triangles (Lout,p,Lin), (D1,C1,C2), (B1,B2,A1), (A2,A3,B3), (B4,C3,C4), (Rin,Rout,D2), all present.
   - The straight-line drawing has no edge crossings.
5. **Figure cross-check** (`a3_figcheck.py`): the 19 automatically extracted dots of Fig. 1 (right) match the exact coordinates within 0.0036 unit (unit = 110 px). The dots contain 34 unit-distance pairs, which confirms that the drawing's 31 edges omit 3 real contacts; the left coin picture shows those coins touching.

---

## 3. Audit 3 — Pach–Tóth 16-vertex block B1 (5/16)

### 3.0 Model (`blk.py`)

**Local frame.** The predecessor's outputs sit on the spine: q0=(0,0), b=(0,1), r=(0,2), a=(0,3), p0=(0,4). The second column is c_j = (√3/2, j−½) for j = 1..4. These 9 vertices with 15 edges form a rigid triangulated strip.

**Hinged arms.**
- Top 1-rhombus at c4: t1,2 = c4 + e(α±30°), p1 = c4 + √3·e(α).
- Bottom 2-rhombus arm: u1,2 = c1 + e(β1±30°), w = c1 + √3·e(β1); v1,2 = w + e(β2±30°), q1 = w + √3·e(β2).
- Constraint: ‖p1−q1‖ = 4. That leaves 2 degrees of freedom.

**Edges: 26 internal + 4 interface = 30 ✓.**
- Internal: a–r, r–b; c1c2, c2c3, c3c4; c4a, ac3, c3r, rc2, c2b, bc1; 5 per rhombus × 3 rhombi.
- Interface: p0–a, p0–c4, q0–b, q0–c1.
- Attachment: "same orientation" maps (p_i, q_i) to (p0, q0) of the next block; "opposite" maps (p_i, q_i) to (q0, p0) with a reflected frame.

**Fig. 2 cross-check** (`a3_figcheck.py`, `a3_fig_out.txt`).
- The extraction found 56 dots: 6 ellipsis dots plus **50 graph vertices** (16+16+16 + p_k, q_k) ✓.
- A least-squares fit of B1 gives **α = 17.95°, β1 = −30.66°, β2 = 23.20°**, max residual 0.0037 unit, ‖p1−q1‖ = 4.0005.
- With the *same* parameters, my chain model predicts B2 as **opposite** (reflected) and B3 as opposite again. All 50 dots match within **0.004 unit**. So Fig. 2 is exactly an alternating strip of congruent blocks.
- The dots contain 94 near-unit pairs (within ±8%). These are the 90 model edges plus 4 near-contacts across the two drawn interfaces, both non-edges: v1(i)–a(i+1) at 1.033 and t2(i)–b(i+1) at 1.046.
- The 5 shaded triangles plus r cover the block. When a, b, c1, c4 are killed, {r, c2, c3} is a triangle ✓.

### 3.1 Combinatorics (`a3_comb.py`, `a3_comb_out.txt`)
- The block's 26 internal edges allow 736 independent sets. **α(B1) = 6, attained by a unique set {r, c1, c4, p1, w, q1}** ✓. This matches the paper: r ∈ S, and in each shaded triangle the vertex farthest from r is in S.
- **Max-plus transfer matrices.** Rows are u = (q0∈S, p0∈S) and columns v = (q1∈S, p1∈S), both in the order (0,0), (0,1), (1,0), (1,1):

```
T_same = T_opp =  (0,0): [5, 5, 5, 6]
                  (0,1): [5, 5, 5, 5]
                  (1,0): [5, 5, 5, 5]
                  (1,1): [4, 4, 4, 4]
```

  T_opp[u][v] = T_same[swap(u)][v], and the matrix is symmetric under the swap, so the **two orientations are combinatorially identical**.
- **Maximum cycle mean λ = 5** for T_same, T_opp, and their entrywise max. The entrywise max bounds every mixed-orientation product, so λ = 5 holds for every orientation word. The critical cycles are the self-loop (0,0)→(0,0) of weight 5 and (·)→(1,1)→(·) of weights 6+4.
- **Closed rings C_k:** α(C_k) = **5k for every k = 1..10**, for same-orientation, all-opposite, and **every one of the 2^k orientation words**. The transfer-matrix trace and CP-SAT on explicitly built graphs agree (16k vertices, 30k edges, no multi-edges). **There is no small-k exception, including k = 1.**
- **Open chains O_k:** α(O_k) = **5k + 1** for every k = 1..10 and every orientation word, with TM and CP-SAT agreeing. The extra +1 comes from the free first block.

### 3.2 Euclidean geometry

**Local angle constraints** (derived, then confirmed numerically):
- α ∈ [0°, 60°], from t2 vs c3 and t1 vs p0.
- β1 ∈ [−60°, 0°], from u1 vs c2 and u2 vs q0.
- At the knee w: ∠c1 w q1 ≥ 120°.
- At each interface vertex: ∠c4 p1 q1 ≥ 90° and ∠w q1 p1 ≥ 90°. These separate t2 from the next block's spine vertex, and v1 from the next block's spine vertex.
- Only the β2-branch β2 = θ_D − arccos(·) is ever feasible. The other branch gave 0 feasible points on every grid.

#### 3.2a Straight alternating strip (`a3_strip.py`, `a3_strip_map.py`, `a3_strip_exact.py`)

**Structural fact.** The opposite-orientation step is x ↦ R_φ·diag(1,−1)·x + p1. That is an orientation-reversing isometry, i.e. a glide reflection, and its square is a pure translation τ = Aτ₀ + τ₀. So **every** parameter choice gives a straight, translation-periodic strip B1, B2^flip, B3 = B1 + τ, … (verified to 1e-15; exactly in §3.2a-exact).

**Fig. 2 parameters** (17.95, −30.66, 23.20):
- An 8-block strip is valid with minimum non-edge distance **1.0333**, attained at v1(i)–a(i+1). The next closest pair is t2(i)–b(i+1) at 1.0458.
- τ = (6.3065, 1.1693), |τ| = 6.414.

**Feasible region** (0.25° grid, `a3_strip_map_out.txt`):
- It is a thin diagonal band, roughly α ∈ [10°, 22.75°] and β1 ∈ [−39.5°, −25°], containing 942 of 3477 cells.
- Maximum margin: **min non-edge 1.050468 at α = 16.834°, β1 = −33.062°, β2 = 23.570°** (φ = 20.20°), checked on a 10-block strip.

**Exact algebraic realization (new).** Take e(α) = (35/37, 12/37) (Pythagorean, α = 18.9246°), β1 = −30° (e(β1) = (√3/2, −½)), and β2 from ‖p1−q1‖ = 4 (β2 = 23.7830278950°).
- d² = |p1−w|² = 591/37 + (78/37)√3.
- Δ = 12d² − (d²−13)² = (232052 + 17472√3)/1369. N(Δ) = 52932318352/1874161 is not a rational square, so √Δ ∉ Q(√3).
- **Every coordinate of the block and of the whole strip lies in K = Q(√3)(√Δ), with [K:Q] = 4.** For example:
  - p1 = (107√3/74, 7/2 + 12√3/37)
  - w = (3/2 + √3/2, 1/2 − √3/2)
  - q1 = (57190/36781 + 1967059√3/4082691 + (3248/36781 + 6245√3/441372)√Δ, 31338/36781 − 1109576√3/4082691 + (9109/147124 − 4169√3/110343)√Δ)

**Exact verification** in K, with exact zero tests and signs certified by `mpmath.iv` interval arithmetic at 60 digits:
- All 30 block edges have length exactly 1, |e(β2)| = 1 exactly, ‖p1−q1‖² = 16 exactly, and the glide² linear part is exactly I, with τ = (6.308269176025, 1.180594529677).
- **4-block strip (64 vertices, 2016 pairs):** 0 pairs with d < 1. **Exactly 116 = 26·4 + 4·3 unit pairs, identical to the model edge set.** Minimum non-edge distance **1.03420152466578219…**, at t2(B1)–b(B2), with exact square (2279229/5443588 + 736603√3/8165382) + (2451/294248 + 6983√3/441372)√Δ. **CP-SAT α = 21 = 5·4 + 1 (OPTIMAL)** on the exact unit-distance graph.
- 6-block strip (96 vertices): 176 unit pairs = model, same minimum. Since the strip is translation-periodic with |τ| ≈ 6.42, this certifies the infinite strip.
- Other exact near-contacts: |v1(B1)−a(B2)|² = 60/37 + 39√3/148 − (√3/24)√Δ ≈ 1.03878²; |u1−v1|² ≈ 1.09245².
- Float coordinates: `strip_exact_4blocks.csv`.

**Search for an all-Q(√3) strip** (`a3_q3_search.py`, self-tested by `q3_selftest.py`). I took all hinge directions as R(30°j)·(rational unit vector) with height ≤ 60 (32,236 rational points, 27 rotation classes). Inside the feasible window there are **0 solutions**. Purely Pythagorean triples are impossible near the band, because the √3-part condition sin α − sin β1 − sin β2 = 0 fails there (the value is ≈ 0.4). This is a negative search result, not a proof of nonexistence.

#### 3.2b Same-orientation k-fold closed rings (`a3_ring.py`, `a3_ring2.py`, `a3_ring_hp.py`)

A k-fold symmetric ring of congruent same-orientation blocks closes exactly when the turning angle is φ(α, β1) = 360°/k. The step is a rotation by φ, so its k-th power is the identity.

**Admissible turning angle.**
- Validity of a 3-block same-orientation chain is necessary for every ring. On a 0.25° grid followed by refinement, it confines φ to **[17.596°, 23.521°]**, so 360/φ ∈ [15.305, 20.459].
- Within the valid α range, φ depends mostly on β1. For example, with β1 = −30°, φ ∈ [21.9°, 21.2°] for α ∈ [0°, 18°].

**Fine level-set scans** (α step 0.05°, all β1 roots, full ring with all C(16k,2) pairs):

| k | φ | best (max-min) non-edge distance | valid α interval on the level set | status |
|---|---|---|---|---|
| 14 | 25.714° | 0.9608 | — | invalid |
| 15 | 24.000° | 0.9924 | — | **invalid** |
| **16** | 22.500° | **1.017090** (α=21.36611, β1=−25.98415, β2=23.63389) | [20.20°, 22.45°] | **valid — smallest** |
| 17 | 21.176° | 1.036914 (α=18.71885, β1=−30.09076) | [16.10°, 21.15°] | valid |
| **18** | 20.000° | **1.046924** (α=15.98885, β1=−33.74087, β2=23.12957) | [12.55°, 19.95°] | valid |
| 19 | 18.947° | 1.027696 (α=11.54675, β1=−37.37071) | [9.50°, 14.10°] | valid |
| 20 | 18.000° | 1.009327 (α=7.50629, β1=−40.76387) | [6.80°, 8.45°] | valid — largest |
| 21 | 17.143° | 0.9917 | — | **invalid** |
| 22 | 16.364° | 0.9754 | — | invalid |
| 12 / 24 | 30° / 15° | 0.8626 / 0.9063 | — | invalid, so no "nice-angle" exact ring |

**High-precision confirmation** (`a3_ring_hp_out.txt`):
- Method: mpmath at 40 digits, with β1 solved so that φ − 360/k ≈ 1e-40. Closure error is below 1e-38 for every k. Unit pairs are detected as |d−1| < 1e-25, and every other pair is ≥ 1.009, so the classification is unambiguous.
- **Every k = 16..20 has 0 pairs with d < 1 and exactly 30k unit pairs, equal to the model edge set (no accidental contacts). CP-SAT α(C_k) = 5k** (80, 85, 90, 95, 100; all OPTIMAL).
- Smallest valid k = 16: min non-edge **1.017089505985772104**, at t2(B_i)–a(B_{i+1}).
- k = 18: min non-edge **1.0469244776993996503**, at u1–v1 (the knee).
- Clean alternatives:
  - k=17 with β1 = −30° exactly (α = 19.58165°): min 1.02401.
  - k=18 with β1 = −33.75° (α = 15.92741°): min 1.04609.
  - k=16 with β1 = −26° (α = 21.06241°): min 1.01268.
  - β1 = −30° cannot give k = 18: the only root of φ = 20° on that line is α = 48.07°, which is invalid (36 pairs with d < 1).
- These ring coordinates are certified numerically, not symbolically. They are algebraic, but involve cos(2π/k) and a solved hinge angle.

#### 3.2c Accidental extra unit distances
None occurs in any verified configuration: the Fig. 2 parameters, the exact strip, and the rings for k = 16..20 all have a unit-distance graph equal to the combinatorial graph. An extra contact could only add edges, which can only lower α, so as long as no distance is below 1 the bound α ≤ 5k would survive. It would, however, break the "exactly 30k edges" bookkeeping.

---

## 4. Discrepancies, corrections, and remarks for the Abduction Debate

1. **χ(G19) = 4**, for both the 34-edge and the 31-edge graph. Neither is 3-colourable (backtracking and CP-SAT agree).
2. **Fig. 1 draws 31 edges but the coin configuration has 34 contacts.** The missing ones are B2B3, B2C2, B3C3. α = 6 either way.
3. **T_same ≡ T_opp.** The orientation choice is purely geometric, used for steering the chain.
4. **Literature review wording fix:** "p_i, q_i ∈ S eliminate 4 spine vertices of B_{i+1}" should read "eliminate a, b (spine) and c1, c4 (second column)". The 12 remaining vertices are {r, c2, c3} plus the 3 arm triangles.
5. **Same-orientation congruent k-fold rings exist only for k ∈ {16, …, 20}.** So "closed chain for every sufficiently large k" from *congruent* blocks needs mixed words or non-congruent deformation. The paper's "we can slightly deform the picture" covers this, since the proof only needs the combinatorics.
   - **Constructive remark (useful for Lean):** disjoint unions of rings with k_i ∈ {16..20} give every total block count K ∈ {16..20} ∪ {32..40} ∪ {48..60} ∪ [64, ∞). Together with the remainder triangles, this gives g(n) ≤ ⌈5n/16⌉ for **every n ≥ 1024** without needing a single huge ring.
   - Bookkeeping fact for mixed congruent rings: a same-orientation step that occurs at odd flip parity turns by −φ, since M R_φ M = R_{−φ}. The validity of mixed rings is **not audited** here.
6. **Remainder identity:** no counterexample (n′ = 0..15). The paper's "extra edge" should be "extra edge or vertex", which does not affect α.
7. **Strip exactness:** a valid exact strip exists in the degree-4 field Q(√3)(√Δ), so Lean-checkable finite sign certificates are possible. I found no all-Q(√3) choice up to height 60.

## 5. Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run python /tmp/v1066_cycle1/a1_constants.py           # Audit 1
uv run python /tmp/v1066_cycle1/a2_g19.py                 # Audit 2 (~30 s, 2^19 brute force)
uv run --with pillow python /tmp/v1066_cycle1/a3_figcheck.py   # Fig.1/Fig.2 dot extraction & fit
uv run python /tmp/v1066_cycle1/a3_comb.py                # transfer matrices, alpha(C_k), alpha(O_k)
uv run python /tmp/v1066_cycle1/a3_strip.py               # strip numerics / optimum
uv run python /tmp/v1066_cycle1/a3_strip_map.py           # feasibility band
uv run python /tmp/v1066_cycle1/a3_strip_exact.py         # EXACT Q(sqrt3,sqrtDelta) strip + CP-SAT
uv run python /tmp/v1066_cycle1/a3_q3_search.py 60        # all-Q(sqrt3) search (self-test: q3_selftest.py)
uv run python /tmp/v1066_cycle1/a3_ring.py; uv run python /tmp/v1066_cycle1/a3_ring2.py   # ring scans
uv run python /tmp/v1066_cycle1/a3_ring_hp.py             # 40-digit ring verification + CP-SAT
```
Shared model: `blk.py`; dot extractor: `figdots.py`. The `*_out.txt` files hold the raw outputs quoted above.
