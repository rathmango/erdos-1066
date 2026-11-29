# Cycle 5 / Gate 4: Independent Adversarial Audit (Steps 5.0, 5.1b, 5.1a)

**Auditor:** Independent Data/Numerical Verifier (Claude Code Opus 5.5 `xhigh`). Orca task `task_76d59952687f`, dispatch `ctx_fe497fc35c74`.
**Date:** 2026-11-30.
**Policy:** I changed no repository files. All scripts and raw outputs are in `/tmp/v1066_gate4_audit/`.

**Method for Section C.**
1. I re-ran every one of the 912 leaves through the project's prover, only to capture each leaf's model state and its forcing steps.
2. I then attacked those states with independent tools:
   - a geometric harness that samples real strip geometries;
   - instrumented checks of every forcing step;
   - from-scratch constrained global optimisation for every special lemma (A, B, B-sep, Re-sep, C, D1, D2);
   - from-scratch arithmetic and coverage checks of the certificate;
   - a line-by-line logical re-derivation of the de Groot carry-over at k = 5.

---

## 0. Executive summary

| § | Item | Verdict |
|---|------|---------|
| A1 | I-4 antiparallel period map and `mode` tracking | **PASS.** The map is −p−k; `/tmp/probe_2_out.json` was regenerated (42 topologies, best 5/16, 0 hits). This agrees with my Gate 3 geometric quotient. |
| A2 | Docstring narrowing (I₁₂ 4-edge case; δ ≥ 4 not WLOG) | **PASS** |
| A3 | (13, 4) closure across core sizes n₀ ∈ {11, 12, 13} | **Prefilters are rigorous (PASS).** n₀ = 11 is rigorously closed (Gate 3 finite enumeration). **n₀ = 12, 13: GAP (numerical only).** Both independent n = 12 sweeps find 0 feasible (mine: 4,973 tested, best min non-edge 0.660). For n = 13 the project tested all 13,097 (0 feasible) and my exact-constraint sweep has covered 5,001 of them so far (0 feasible, best 0.584). So "g(n) = ⌈n/3⌉ for n ≤ 15" is strongly supported but not proven. |
| B | IVT brackets, k = 16..20 | **PASS.** An independent recomputation with the audited B16 block reproduces all 5 sign changes, each root t\* inside its bracket, closure ≈ 1e-34, the exact 30k-edge B16 ring (max edge error 1e-34, 0 accidental unit pairs), and min non-edge distances identical to the claims (1.01525, 1.03384, 1.04384, 1.02603, 1.00815). The IVT argument is valid (θ(t\*) = 2π/k ⇒ F^k = id). k = 16 needs only nested square roots (cos π/8 = √(2+√2)/2), as do k = 20 and k = 17; k = 18 and 19 do not. |
| C1 | Carry-over of de Groot §§2–3 to c = 5/19 (k = 5) | **PASS** (re-derived line by line; §C1). |
| C2 | Lemma A (super-Lemma 3.5) | **PASS.** The analytic proof is verified by angle sum. Numerically, the supremum of the min distance with 3 extra neighbours is exactly 1, reached only at the excluded boundary Σ τ = π/3; at Σ ≤ π/3 − 0.02 it is 0.9956 for every t_i. |
| C3 | Lemma B, B-sep, Re-separations of s_h / r_{h+1} | **PASS (numerically).** Lemma B: sup = 1 only at Σ τ → π/3; 0.99891 / 0.99557 / 0.98851 at δ = 0.005 / 0.02 / 0.05. B-sep and every Re-separation rule hold. The only margin that tends to 0 is s_h vs t_{h+1} as τ_{h+1} → 0⁺, which is strict because τ_{h+1} > 0 at a break. |
| C4 | Lemmas C, D1, D2 | **PASS (numerically), with three notes.** Lemma C max is 0.960841 (claim 0.9608). D1 holds over the **full** valid τ₅ ∈ [0, ≈59.9°], **not** only "τ₅ ≤ 26.44°" as documented; r₄–L_{3−L,3} and the r₄ cap tend to 1 only at the excluded boundary. Every D2 cap and pinned position reproduces. **A latent unsound non-adjacency (r90, r95) exists but is never used** (§C4). |
| C5 | Engine soundness (flanks, merges, generalised 4.5, q₆, lattice separations) | **PASS.** The flank scenario never occurs (0 of 68 flank-using forcings). The geometric harness finds 0 separation violations, 0 missing unit pairs and 0 lattice/strip coordinate mismatches over 916 leaf states × 250 geometries. The p₋₁ merge never fires. The generalised Lemma 4.5 and q₆ caps are sound. |
| C5.3 | Certificate replay | **PASS (structure).** 912/912 final sets satisfy 14\|S\| − 5N ≥ 0; 284/284 forcing witnesses satisfy 14\|S\| − 5(N−1) ≥ 0; my independent enumeration reproduces the leaf set exactly (none missing, none extra). **GAP:** I did not rebuild the model from scratch. |
| C6 | pytest | **PASS: 15/15.** |

### Verdict on the candidate g(n) ≥ ⌈5n/19⌉ proof
- **I could not break it.** No unsound step that is actually used was found, and every claimed bound and cap reproduced numerically.
- **It is not yet a rigorous proof**, for three reasons:
  1. Lemma B (the analytic Step 4 was not re-derived here), C, D1 and all D2 caps rest on numerical global optimisation (DE / SLSQP). Several have suprema tending to 1 at the excluded boundary (Lemmas A and B, D1, Re-sep vs t_{h+1}), so a rigorous certificate must handle strictness analytically.
  2. The flat-vs-non-flat separation rules are justified by worst-case Re / reverse-triangle bounds. I spot-checked them analytically and validated all of them numerically, but did not prove every case.
  3. The model was audited by geometric validation, not by an independent from-scratch reimplementation.
- **Recommendation before any public claim:**
  - interval branch-and-bound or exact proofs for each special cap (C, D1, D2, B);
  - a from-scratch second implementation of the model;
  - a written human-readable proof of the case analysis, ideally Lean-formalised.

---

## A. Step 5.0

1. **I-4:** `evaluate_2d_strip_lattice(..., mode)` now maps antiparallel contacts to period (−p − k) mod K. The regenerated output (04:00) reports 42 topologies, max 4 near-contacts, best 5/16, 0 sub-5/16 hits. **PASS.**
2. **Docstrings:**
   - `probe_4_2a_vd3_b20.py` line 8 notes that 4-edge deletions give χ = 4, vd₃ = 1 at m = 26 > Harborth.
   - `probe_4_2a_plantri_b20.py` lines 11–14 state that n = 14..16 used δ ≥ 4 only, and that this is not WLOG.

   **PASS.**
3. **(13, 4).** Prefilter soundness, each proved:
   - `deg_gt_6`: Δ ≤ 6 in a penny graph.
   - `deg6_not_W6`: six unit neighbours are pairwise ≥ 60° apart, so they sit exactly 60° apart and N(v) is a 6-cycle with every neighbour of degree 2 in N(v).
   - `K23`: two unit circles meet in ≤ 2 points.
   - `a2_inconsistent`: these are only real impossibilities (an edge in > 2 triangles, an A₂ closure conflict, an intra-patch overlap, or an intra-patch edge of length ≠ 1).

   The gate is complete as a case split: the core is induced and 4-vertex-critical; δ ≥ 3 holds (Gate 3 lemma); m ≤ Harborth.
   - **n₀ = 11:** rigorous (Gate 3: only 9 admissible pennies, all placements have α = 5).
   - **n₀ = 12:** the project rejects 10,804 rigorously and finds 0 of 3,207 L-BFGS-tested graphs feasible. My exact-constraint sweep (`/tmp/v1066_gate3_audit/sweep_n12.json`, all 14,011 inputs) also finds 0, best min non-edge 0.660.
   - **n₀ = 13:** the project tests 13,097 with 0 feasible (min energy 33.2) and 0 SLSQP escalations. My sweep has covered 5,001 so far (0 feasible, best 0.584); it is still running in `/tmp/v1066_gate4_audit/sweep_n13_rest.json`.
   - **Verdict:** the numerical evidence is overwhelming, but non-realisability of the n₀ = 12/13 cores is **not rigorous** (local optimisation). Note that the 13,097 list comes from the project's plantri pipeline and has not been regenerated independently.

## B. Step 5.1b (`b_ivt.py`, `out_b_ivt.txt`)

My recomputation uses `pach_toth._local_block_mp` (Cycle-1/2-audited) with α₀ from the rational Pythagorean vector and β₁ = 2·atan(t). It solves θ(t) = 2π/k at 50 digits, builds the congruent ring F(x) = R_θ x + q₁, and checks every pair.

| k | sign change | t\* ∈ [t_lo, t_hi] | closure | edges = B16 ring | max \|edge−1\| | min non-edge (mine / claimed) |
|---|---|---|---|---|---|---|
| 16 | −4.25e-6 / +2.00e-6 | ✓ | 8e-35 | 480 | 7e-35 | 1.0152492 / 1.0152492 |
| 17 | −3.84e-6 / +2.69e-6 | ✓ | 3e-34 | 510 | 3e-34 | 1.0338411 / 1.0338411 |
| 18 | −1.99e-6 / +4.68e-6 | ✓ | 5e-34 | 540 | 4e-34 | 1.0438415 / 1.0438415 |
| 19 | −1.58e-6 / +5.02e-6 | ✓ | 3e-34 | 570 | 2e-34 | 1.0260277 / 1.0260277 |
| 20 | −1.87e-6 / +4.69e-6 | ✓ | 2e-34 | 600 | 2e-34 | 1.0081451 / 1.0081451 |

There are no accidental unit pairs, so the graph is exactly C_k(B16) and α = 5k (audited in Cycles 1–2).

**Logic.** θ is continuous on the bracket (disc > 0, no atan2 branch cut), and the IVT gives t\* with θ(t\*) = 2π/k. Then F^k = id (R^k = I and Σ_b R^b q₁ = 0), so the ring closes exactly. The script's interval evaluation with R_{2πb/k} over [t_lo, t_hi] encloses the t\* configuration. The "for every t in the bracket" clearance only matters at t\*, which is enough.

**Lean.** For k = 16 the rotations need cos/sin(π/8) = √(2±√2)/2. At rational t, all block coordinates lie in Q(√3)(√disc(t)). The endpoint signs are therefore decidable in an explicit nested-radical field, and Mathlib's `intermediate_value_Icc` gives t\*. The clearance bound still needs either interval arithmetic or an explicit Lipschitz/polynomial argument in Lean. k = 20 (cos π/10) and k = 17 (Gauss) are also constructible; k = 18 and 19 are not.

## C. Step 5.1a: the candidate 5/19 proof

### C1. Carry-over of de Groot §§2–3 (verified line by line against `/tmp/degroot_6_23.txt`)
- **Lemma 2.1 and Corollary 2.2:** 5(3k − 1) ≤ 14k ⇔ k ≤ 5 ✓. The forcing rule obj ≥ −c is valid for **any** |S| (it is Lemma 2.1 applied to the counterfactual) ✓.
- **Lemma 2.7:** k = ⌈D/2⌉ + 1 ≤ 5 ⇒ D ≤ 8 ⇒ run length ≤ 6, so the hypothesis becomes "no anchored run of length ≥ 7" ✓. Both parity counts give 3k − 1 ✓.
- **Lemma 2.8:** the single-nontriangular-edge patch has E ≤ 8, |S| = E/2 + 1 ≤ 5 (even) or (E + 3)/2 ≤ 5 (odd, E ≤ 7) ✓. Then N + A ≥ d₃ and A ≥ B + 6 give a non-concave anchored run of length ≥ 7 ✓.
- **p₇p₈ triangular and deg p₇ = 4: YES.** The run definition requires both boundary edges adjacent to the run to be triangular ("a ≤ j ≤ a + k"). Taking the first 7 run vertices p₁..p₇, the edge p₇p₈ is either internal (run length ≥ 8) or the right flank edge (length 7). Σ_{i=1}^{7} τ_i < π/3 ✓.
- **p₋₁:** either deg 3, or deg 4 with p₋₁p₀ triangular. In the second case the common neighbour is q₀: p₀'s neighbours are {p₋₁, p₁, q₀} and p₁ ≁ p₋₁ (Lemma 3.1). So N(p₋₁) ⊆ {p₀, q₀} ∪ U, |U| ≤ 2, in both cases.
  - This bound is unconditional on S, so it stays sound with or without p₁ ∈ S and inside forcing witnesses.
  - p₋₁ is never a forcing centre (explicit guard), and no forcing conclusion is drawn about it.
- **Lemma 3.3:**
  - "At most two" for 1 ≤ i ≤ 6 uses q_{i±1}, p_i, p_{i+1}, τ_i + τ_{i+1} < π/3, and q₇ exists ✓.
  - "At least two" for 1 ≤ i ≤ 5: |S_i| = ⌊i/2⌋ + 3 ≤ 5. At i = 5, S₅ = {p₇, p₄, p₂, p₀, q₅} with |N(B₅)| ≤ 13, and q₅'s local neighbours p₅, p₆, q₄, q₆ all lie in N(B₅). That gives ≤ 14 = 3·5 − 1 ✓.
- **Lemmas 3.8 / 3.9 for breaks in {1..4}:**
  - Separated breaks use τ up to j + 2 ≤ 6; adjacent breaks up to i + 3 ≤ 7.
  - (3.2) needs s_{h+1} with h + 1 ≤ 5 ✓.
  - This gives at most one break, h ∈ {none, 1, 2, 3, 4}, with τ_{h+1} > 0 ✓.
  - Lemma 3.6 does **not** carry over (it needs a 6-set), so h = none is handled by the prover ✓.

### C2. Lemma A (`c2_lemmaA*.py`)
- **Analytic proof re-derived:**
  - ∠(r_i, q_i, t_i) ≤ π/3 + τ_i + τ_{i+1}, from Lemma 2.4 on (q_{i−1}, p_i, q_i, r_i) and the rhombus q_i p_{i+1} q_{i+1} t_i;
  - symmetrically, ∠(t_i, q_{i+1}, s_{i+1}) ≤ π/3 + τ_{i+1} + τ_{i+2} (this uses q_{i+2}, which exists for i ≤ 4);
  - whether or not r_i / s_{i+1} are adjacent to t_i, the first "other" neighbour lies ≥ 2π/3 − τ_i − τ_{i+1} from q_i (and symmetrically);
  - three others then force τ_i + τ_{i+1} + τ_{i+2} ≥ π/3 ✓.
- **Numerics:** h = none; r₁ and s₅ are free in their cyclic arcs; interior side enforced. The supremum is exactly 1 at Σ = π/3; at Σ ≤ π/3 − 0.02 the values are 0.99552, 0.99565, 0.99566, 0.99553 for t₁..t₄ ✓.

### C3. Lemma B, B-sep, Re-separations (`c3_lemmaB*.py`, `c3_resep.py`)
- **Lemma B: joint optimisation.**
  - Variables: all of τ, the positions of s_h and r_{h+1}, and three extra neighbours.
  - Constraints: hard cyclic-order arcs, interior side, and break condition (3.2).
  - Result: max min-distance = 1 exactly at Σ τ = π/3 in all four cases (h ∈ {2, 3} × {s, r}). It drops to 0.99891 / 0.99557 / 0.98851 at Σ ≤ π/3 − δ for δ = 0.005 / 0.02 / 0.05 ⇒ **Lemma B holds strictly.**
  - (An earlier, under-constrained run of mine "violated" Lemma B only because it placed r_{h+1} on top of t_{h+1}; that was my error, not theirs.)
  - I did not re-derive the analytic Step 4 (the (a² − 2)(b² − 2) < 2 covering argument); the numerics support its conclusion.
- **B-sep** (1500 random τ × 400 positions):
  - min |s_h − v| for v ∉ {q_h, t_{h−1}}: q_{h+1} → 1⁺ (touching ⇒ s_h = r_{h+1}, contradicting the break), p_{h+1} ≥ 1.029, t_{h+1} ≥ 1.046, the rest ≥ 1.73.
  - The r_{h+1} side is symmetric (≥ 1.029, 1.055).
  - **PASS.**
- **Re-separations** (all flat patches [L, R] used, every rule-separated lattice point, every feasible position): min distance ≥ 1.016 in every case.
  - The tightest is s_h vs (0, 2) = t_{h+1} at L = h + 1.
  - I computed the exact touching locus: for τ_{h+1} > 0 every point touching both q_h and t_{h+1} lies strictly inside q_{h+1}'s unit circle (e.g. 0.99998 at τ_{h+1} = 0.001°).
  - So the separation is strict, with infimum 1 only as τ_{h+1} → 0⁺ (excluded at a break). **PASS.**

### C4. Lemmas C, D1, D2 (my own geometry)
- **Rigid h = 2.**
  - I derive s₂ = i√3·e^{iτ₃} and r₃ = i√3 in the right frame, so |s₂ − r₃| = 1 ⇔ τ₃ = 2·asin(1/(2√3)) = 33.5573° ✓.
  - Directions around r₃: q₃ 300°, t₃ 0°, L₋₁,₃ 60°, s₂ 196.78°, so the forced y ∈ [120°, 136.78°] ✓.
  - |s₂ − L₋₁,₃| = 1.859416 ✓; y(120°) touches L₋₁,₃; y(136.78°) touches s₂ ✓.
- **Lemma C:** max min-distance with 4 distinct further neighbours of t₃ and t₄ is **0.960841** (claim 0.9608), at the boundary τ₅ = 26.443° ✓. The pair saving is sound given the lemma (I worked through the accounting with extra lattice neighbours).
- **D1** (rigid h = 3, `c4_D1*.py`):
  - τ₄(τ₅) has exactly one valid root at all 120 grid points of τ₅ ∈ [0, 59.9°].
  - min |r₄ − L_{3−L,3}| − 1 decreases monotonically: 0.242 at τ₅ = 0 down to 7.6e-7 at τ₅ = 59.9°. **r₄ is never adjacent to L_{3−L,3}**, but the margin tends to 0 at the excluded boundary τ₄ + τ₅ → π/3.
  - Cap |N(r₄) \ {q₄, t₄, s₃}| ≤ 1: max 0.999748 over the full range (boundary-limited).
  - Cap |N(L_{3−L,3}) \ {s₃, L_{2−L,3}, L_{2−L,4}}| ≤ 2: max 0.828131.
  - **Documentation error:** the proof states the D1 check covered "τ₅ ≤ 26.44°", but valid τ₅ reaches ≈ 59.9°. My full-range check shows the claims still hold.
- **D2** (`c4_D2*.py`). All caps hold (max min-distance < 1):

  | Cap | Mine | Claimed |
  |---|---|---|
  | Y1 s₂ ≤ 1 | 0.859 | 0.8706 |
  | Y1 L₋₁,₃ ≤ 1 | 0.767 | 0.7635 |
  | Y2a w\* ≤ 2 / ≤ 1 | 0.893 / 0.934 | 0.8922 / 0.9342 |
  | Y2b t₁ ≤ 1 | 0.9073 | 0.9042 |
  | Y2b x₁ ≤ 3 | 0.864 | 0.8579 |
  | Y2b w\* ≤ 2 / ≤ 1 | 0.828 / 0.846 | — |
  | Z: four distinct extras of s₂, r₃ | 0.917 | — |

  - The Y2b t₁ cap needs r₁ to be modelled as a vertex in its arc; without r₁ the test "fails" at 1.087.
  - In Z, the shared vertex must be w\* (the other apex is 0.737 from the strip). y₁ ∈ (60°, 76.78°] gives max_ext(t₃) = max_ext(r₃) = 0 and y₁ ≁ L₀,₃.
  - x₁ range [136.7787°, 153.5573°], independent of τ₁ ✓; |x₁ − t₁| = 1.242 in Y2b ✓.
  - **Blanket non-adjacency audit:** 7,800 pairs checked. **1 latent unsound pair:** `_add_y1_notouch` explicitly marks r95 (y₁) non-adjacent to r90 (w\*), yet y₁ = 76.78° is admissible and then |y₁ − w\*| = 1 exactly. r95 never appears in any final or witness set of the certificate, so **no proved leaf depends on it**. Fix it anyway: drop `non_adj(r95, r90)`, or restrict to y₁ < 76.78° with a separate branch.

### C5. Engine audit (`c5_flank_check.py`, `c5_geom_harness.py`)
- **The coordinator's flank scenario.**
  - 232 lattice forcings; 68 use symbolic flanks (t₄/s₅: 40, t₁/r₁: 20, t₂/r₂ at h = 1: 8), and every one of them needs the flank count.
  - **In none of the 68 does another witness member list that flank in its known_nb.** The flank-touches-another-member-externally case double-counts and is itself a contradiction, so it is harmless.
  - The flanks used are never selectable, so double labels cannot enter S. The merge rules (r_L at (−1,2), s_R at (R−L,2), r₁ at (0,2), s₅) remove the double label, and the rules are sound by the cyclic-order argument, including h = 1.
  - **Sound.**
- **max_ext of flat t_i:** min(2, 6 − |occ| − n_sf) is always ≥ the Lemma-A-sound bound 2 − |X|, where X is the set of extra lattice neighbours (because flanks ≤ 2) ✓.
- **Generalised Lemma 4.5:**
  - The direction (R−L+1, 1) is adjacent to deg-4 p_{R+1}, so if occupied it must be q_{R+1}. The capacity argument shows −1 is sound for every τ_{R+1} ≥ 0.
  - The direction (−1, 1) is symmetric, for every τ_L ≥ 0.
  - No point can need both (they are ≥ 3 apart).
  - **q₆:** the rule only applies when q₆ is in the patch (R ≥ 6), where every non-p/q known neighbour is an actual lattice neighbour. When R = 5, max_ext(q₆) stays 2. **Sound.**
- **Merge L₋₁,₁ → p₋₁:** it never fires in any leaf.
- **Geometric harness:** 916 final leaf states × 250 consistent strip geometries (free τ ≥ 1e-4, break (3.2), Σ < π/3), lattice points placed exactly. Result: **0** claimed-non-adjacent pairs at distance ≤ 1, **0** unit pairs missing from known_nb, **0** lattice/strip coordinate mismatches.
- **Unused B3-b cascade:** `StripModel.search_best_indep_set(use_cascade=True)` adds cascade vertices without checking non_adj against S. That could be unsound, but it is **not used** by the certificate; `run_k6_validation` uses `use_cascade=False`.

### C5.3. Certificate checks
- All **912/912** final sets satisfy 14|S| − 5N ≥ 0.
- All **284/284** forcing witnesses satisfy 14|S| − 5(N−1) ≥ 0.
- My independent enumeration of the leaf set reproduces the certificate exactly: 128 + 64 + 64 + 5·64 + 4·64 + 56 + 24 = 912, with h = 2 rigid split as 56 direct + 8 D2 z-patterns × 3 sub-branches.
- The sub-branch splits (Y1/Y2a/Y2b and Z_notouch/Zt_a/Zt_b) are exhaustive, because every sub-leaf is proved whether or not the splitting vertex is ever forced.

### C6
`uv run pytest -v`: **15/15 passed.**

## Issues list
| ID | Severity | Location | Issue |
|---|---|---|---|
| G4-1 | Latent (unused) | `probe_5_1a_prove_5_19.py::_add_y1_notouch` | `non_adj(r95, r90)` is unsound at y₁ = 76.78°; never used in any S. |
| G4-2 | Documentation | proof docstring, D1 | The stated DE range "τ₅ ≤ 26.44°" is incomplete (valid τ₅ reaches ≈ 59.9°). The claims still hold on the full range, but only with boundary-limited margins. |
| G4-3 | Rigour | Lemmas B, C, D1, D2 | Numerical global optimisation only; several suprema tend to 1 at excluded boundaries. They need interval or analytic certificates. |
| G4-4 | Rigour | (13, 4), n₀ = 12, 13 | Non-realisability is numerical (local optimisation over 3,207 + 13,097 graphs). |
| G4-5 | Latent (unused) | `StripModel` B3-b cascade | No non_adj check against S; not used. |
| G4-6 | Process | certificate | The replay verifier (`_verify_witness_sound`) re-checks against the same model state; an independent second implementation of the model is still advisable. |

## Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run python /tmp/v1066_gate4_audit/c5_flank_check.py
uv run python /tmp/v1066_gate4_audit/c5_geom_harness.py
uv run python /tmp/v1066_gate4_audit/c3_lemmaB.py ; uv run python /tmp/v1066_gate4_audit/c3_lemmaB_joint.py 1   # + _d0.005/_d0.02/_d0.05 variants
uv run python /tmp/v1066_gate4_audit/c3_resep.py ; uv run python /tmp/v1066_gate4_audit/c2_lemmaA.py ; uv run python /tmp/v1066_gate4_audit/c2_lemmaA_d.py
uv run python /tmp/v1066_gate4_audit/c4_lemmaC.py ; uv run python -u /tmp/v1066_gate4_audit/c4_D1.py ; uv run python /tmp/v1066_gate4_audit/c4_D1b.py
uv run python /tmp/v1066_gate4_audit/c4_D2.py ; uv run python /tmp/v1066_gate4_audit/c4_D2_t1.py ; uv run python /tmp/v1066_gate4_audit/c4_D2_Z.py ; uv run python /tmp/v1066_gate4_audit/c4_D2_blanket.py
uv run python /tmp/v1066_gate4_audit/b_ivt.py
uv run pytest -v -o addopts=""
```
