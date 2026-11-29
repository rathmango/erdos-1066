# Cycle 6A / Gate 5: Final Independent Adversarial Audit of the `g(n) ≥ ⌈5n/19⌉` Proof Package

- **Auditor:** Independent Data/Numerical Verifier (Claude Code Opus 5.5, `xhigh`). Orca task `task_7081c71aa913`, dispatch `ctx_602d2f636826`.
- **Date:** 2026-11-30.
- **Policy:** I modified no repository files; `git status` shows the same 17 entries before and after the audit. All my scripts and outputs are in `/tmp/v1066_gate5_audit/`.

**Method.**
1. I re-derived by hand every analytic proof in `docs/PROOF_5_19.md` §§2–4, and checked the de Groot statements against `/tmp/degroot_6_23.txt`.
2. I audited every line of `certify_5_19_intervals.py`, including the mpmath primitives it calls.
3. I ran three instrumented attacks on the certifier:
   - a log of every interval comparison;
   - a log of which decision path `pair_arcs_collide` takes;
   - a 1e-40 adverse-perturbation attempt. It was abandoned, because it showed that `.a`/`.b` are interval points, so the attempt was moot.
4. I diffed the standalone verifier's model against the original prover's model on every leaf.
5. I recorded the provenance of every separation and cap that a witness or final set actually uses, and mapped each one to a proof.
6. I ran a new geometric harness on the standalone verifier's own states. It solves the rigid closures and places s_h, r_{h+1}, p₋₁ and the D2 special vertices.
7. I ran targeted numerical checks on the manuscript errors and latent issues found.

---

## 0. Executive summary

| # | Item | Verdict |
|---|------|---------|
| 1a | G4-1 fix (`non_adj(r95, r90)` removed) | **PASS** for separations. **Incomplete** for counting: see G5-5 (latent, unused). |
| 1b | G4-2 fix (D1 docstring covers the full τ₅ ∈ [0, π/3) range, now analytic) | **PASS** |
| 1c | G4-5 fix (the cascade now checks `non_adj` against every selected vertex) | **PASS** (the cascade is still unused by the proof) |
| 1d | Certificate `experiments/certificates/cert_5_19.json` (sha256 `c0261dbe…3242`) | **PASS** for content. **Process note:** it is untracked in git, not "committed" (G5-9). |
| 2.1 | §2 carry-over of de Groot (Prop. 2.3) | **PASS**. Erratum G5-1: Lemma 2.4 is restated without its "simple quadrilateral" hypothesis. |
| 2.2 | Lemma 3.1 (Lemma A) | **PASS** |
| 2.3 | Lemma 3.2 (Lemma B), all 4 steps | **PASS**. Every corner, endpoint, cancellation and the semicircle argument was re-derived. Wording erratum G5-3 in Step 3. |
| 2.4 | Lemma 3.3 (B-sep, Re-sep, flat-vs-nonflat) | **PASS** for the critical `s_h ≁ t_{h+1}` proof and for every `_flat_sep_nonflat` bound. **FAIL (argument only)** in one bullet: "Re(s_h) > ½" is false (G5-2); the conclusion is still true, a repair is given, and the affected pair is never used. Coverage gaps in G5-4. |
| 2.5 | Lemma 3.4 (Lemma D1), Parts 1–3, all τ₅ ∈ [0, π/3) | **PASS** (fully analytic and correct) |
| 2.6 | §4 Lemmas 4.1 and 4.2 versus the certificates | **PASS**. Overclaim: Cert 12 does not cover every D2 separation the verifier asserts (G5-4c). The uncovered pairs that are used are 3.75–5.31 apart. |
| 3 | Interval certifier (12 certificates) | **PASS (rigorous).** 66,655 interval comparisons at 49 sites: **0 ambiguous**. All endpoint arithmetic is outward-rounded (`.a`/`.b` return `ivmpf` points). The algorithm is sound and every certificate encodes its lemma correctly. Latent logic gap G5-7: never exercised. |
| 4a | Standalone verifier: zero shared code | **PASS** (imports `json`, `math`, `collections`, `pathlib`, `typing` only) |
| 4b | Standalone model equals the prover model | **PASS.** On all 912 leaves the final vertices, edges, caps, separations, selectable sets and lattice coordinates are identical. |
| 4c | Every used axiom traced to a proof | **PASS.** Every separation and cap used by any of the 272 forcing witnesses or 912 final sets traces to Prop. 2.3, Lemmas 3.1–3.4, or Certs 1–12. |
| 4d | Geometric harness on the standalone states | **PASS.** 1,064 states and 3,480,120 sampled pair checks: **0** violated separations, **0** missing unit edges, **0** coordinate mismatches. |
| 4e | Partition, forcing replay, finals | **PASS.** 912 leaves over the 384 valid (h, z) states, with none missing and none extra. 860 leaves close at round 0 and 52 need forcing. 272 forcing steps; at most 4 rounds; largest \|S\| = 11; 0 final failures. |
| 4f | `uv run --directory experiments pytest -v` | **PASS: 17/17** |
| 5 | Independence from (13, 4) | **PASS.** The minimal-counterexample argument needs no base case, and de Groot §§2–3 uses no computer search. |

### Bottom line on Theorem 1.1
- **I found no gap that breaks the proof of `g(n) ≥ ⌈5n/19⌉`.**
  - Every inference the 912-leaf certificate actually uses is backed by a correct analytic proof (Lemmas 3.1–3.4, which I re-derived) or by a rigorous interval certificate (Certs 1–12, audited).
  - The case tree is exhaustive, and the verifier replays it from scratch.
  - Many leaves are tight at exactly 5/19 (for example the h=3 rigid leaves, at 5·14 = 14·5). Every cap they use is proved.
- **Verdict: PASS for the mathematics of Theorem 1.1**, with three conditions:
  1. **Inherited dependency (G5-10).** De Groot's §§2–3 lemmas (2.3–2.8, 3.1–3.4, 3.7–3.9) are taken as given; they come from an unrefereed preprint. I checked their statements, the k = 5 carry-over and their use, but did not re-prove de Groot's own lemmas from scratch.
  2. **Manuscript errata to fix before release** (G5-1 to G5-4). None of them affects a step the certificate uses.
  3. **Trusted computing base.** The Python verifier and the mpmath interval primitives are trusted. There is no Lean formalisation yet.
- **Latent model defects** (G5-5 to G5-7) are unsound or under-hypothesised in principle, but provably unused. They should still be fixed so the verifier's axiom set is sound everywhere, not just where it is used.

---

## 1. Hygiene fixes and the certificate

- **G4-1.** `_add_y1_notouch` (prover, around line 443) and `commit_round_actions` (standalone, line 597) no longer separate r95 from r90. The `r9*` exclusion in the separation loop leaves (r95, r90) non-separated. **PASS.** The count consequence is not fixed: see G5-5.
- **G4-2.** The prover docstring (lines 32–37) now states D1 over the full range τ₅ ∈ [0, π/3), with the closed form sin ψ = −2 sin²D/√3. **PASS.**
- **G4-5.** `probe_5_1a_b1_0_strip.py` lines 368–380: a cascade vertex is admitted only if `(w, u) ∈ non_adj` for every vertex u already selected, including earlier cascade additions. **PASS.** It is still unused: `run_k6_validation` and the 5/19 proof both run with `use_cascade=False`.
- **Certificate.** It has the 19 expected buckets, every leaf has `proved: true`, and the standalone verifier accepts it.
  - Re-running the prover reproduces the identical final model on all 912 leaves.
  - On 43 leaves, CP-SAT tie-breaking picks a different but equally valid final witness, so the JSON is not bit-reproducible from the prover (G5-9).

## 2. Manuscript: line-by-line audit

### 2.1 Section 2 (Lemma 2.1, Corollary 2.2, Proposition 2.3)
- **Lemma 2.1** is correct: (5n + 14|S| − 5|N(S)|)/19 ≥ 5n/19. Equality forcing is valid for any |S|.
- **Corollary 2.2** is correct.
- **Lemma 2.3's cut-vertex argument** works for any constant c (checked against de Groot's text).
- **Proposition 2.3:**
  - Lemma 2.7 gives D ≤ 8, so k ≤ 5.
  - The Lemma 2.8 merged-interval case gives E ≤ 8, so |S| ≤ 5. In the odd case (E+3)/2 ≤ 5 because E ≤ 7.
  - The run definition makes p₇p₈ triangular.
  - The bound N(p₋₁) ⊆ {p₀, q₀} ∪ U with |U| ≤ 2 holds in both anchor cases.
  - Lemma 3.3: "exactly two" holds for i ≤ 5 (S₅ = {p₇, p₄, p₂, p₀, q₅}, S₄ = {p₆, p₃, p₁, p₋₁, q₄}); "at most two" holds for i ≤ 6.
  - There is at most one break, h ∈ {none, 1, …, 4}, with τ_{h+1} > 0.
  - The base separations in item 4 are correct, including the three projection notes (the e_{b+1} term contributes more than −½).
  - I found no small-n or computer dependency (I searched de Groot's text). **PASS.**
- **G5-1 (erratum).** The manuscript restates de Groot Lemma 2.4 as "for a simple unit 3-edge path a, b, c, d with |a−c|, |a−d|, |b−d| ≥ 1, ∠abc + ∠bcd ≥ π". **As stated this is false.** Counterexample: b = 0, c = 1, a = e^{iπ/3}, d = 1 + e^{−i2π/3}, where β = γ = 60° and |a−d| = √3.
  - De Groot requires that a, b, c, d occur in this order on a **simple quadrilateral**; equivalently, a and d lie on the same side of bc.
  - Every application in Lemmas 3.1 and 3.2 does satisfy the same-side condition. I checked this for (q_{i−1}, p_i, q_i, r_i), (r_i, q_i, t_i, z), (s_h, q_h, p_{h+1}, q_{h+1}) and (t_{h−1}, q_h, s_h, x₁) in the case α_L < π.
  - **Repair:** restate the lemma with the simple-quadrilateral hypothesis and note the same-side check in each use.

### 2.2 Lemma 3.1 (Lemma A): PASS
- The rhombus angles are right: π/3 + τ_{i+1} and 2π/3 − τ_{i+1}.
- The bound ∠r_i q_i t_i ≤ π/3 + τ_i + τ_{i+1} holds, using 2π = ∠(t_i, r_i) + ∠r_i q_i p_i + π/3 + (2π/3 − τ_{i+1}).
- λ + ρ ≤ π − τ_{i+1}.
- Both Lemma 2.4 applications are same-side.
- The contradiction τ_i + τ_{i+1} + τ_{i+2} ≥ π/3 needs q_{i+2}, which exists for i ≤ 4.

### 2.3 Lemma 3.2 (Lemma B): PASS (every line re-derived)
- **Frame:** p_h = −ω, p_{h+1} = e^{−iπ/3}, t_{h−1} = ω²e^{iτ_h}, q_{h+1} = e^{−iπ/3} + e^{i(π/3−τ_{h+1})} = 2cos(π/3 − τ_{h+1}/2)·e^{−iτ_{h+1}/2}, t_{h+1} as stated.

- **Step 1.**
  - The cyclic order around q_h (CCW: q_{h+1}, s_h, r_h = t_{h−1}, q_{h−1}, p_h, p_{h+1}) places s_h between q_{h+1} and t_{h−1}. Hence θ_s ≤ π/3 + τ_h.
  - Lemma 2.4 is strict because |s_h − q_{h+1}| > 1: equality in Lemma 2.4 forces a − b = d − c, so |a − d| = 1. This gives θ_s > π/3 − τ_{h+1}.
  - The mirrored range for θ_r is right.

- **Step 2.**
  - α_L + α_R ≤ 4π/3.
  - Lemma 2.4 on (t_{h−1}, q_h, s_h, x₁) is same-side when α_L < π, and trivial otherwise.
  - ψ ∈ [θ_s − 2π/3, τ_h]: θ_s cancels in the upper endpoint, and both endpoints lie in the open semicircle (θ_s − π, θ_s).

- **Step 3** (every case checked by hand):
  - *Item 1.* Im r_{h+1} ≥ sin(π/3 − τ_{h+1}) > sin τ_h.
  - *Item 2.* Im(q_{h+1} − x\*) ≤ −√3/2. In the second case this uses concavity of sin on [0, π] and the identity sin(π/3 + τ_h) + sin τ_h = √3·sin(π/6 + τ_h) ≥ √3/2.
  - *No interior maximum.* The antipodal directions arg(c₁ − r_{h+1}) and arg(q_{h+1} − x\*) lie in the lower half-plane, and the parameter arcs lie in the upper half-plane.
  - *Corner (1,0).* Here r_{h+1} = e^{i(π/3−τ_{h+1})}, because e^{−iπ/3} + e^{i2π/3} = 0. The value is 4 sin(δ/2)·[sin(δ/2) + cos(5π/6 − δ/2)] < 0, since π/2 + δ/2 < 5π/6 − δ/2 < π.
  - *Corner (0,1).* φ₂ = 7π/6 − τ_h − δ_r/2. The condition |φ₂ − π| < π/2 − δ_r/2 is equivalent to τ_h + δ_r < 2π/3, which holds.
  - *Corner (1,1), τ_{h+2} = 0.* R = 2√3·sin(π/6 − σ/2) and α ∈ [π/6 − σ/2, π/6 + σ/2). The identity 2√3·sin(π/6 − u) − 2 sin(π/3 − u) = −2 sin u holds, so the value is ≤ −2R sin(σ/2) < 0.
  - *Corner (1,1), τ_{h+2} at its maximum.* The cancellation is right, L = 2cos(π/3 − τ_h/2), and L < 2cos β is equivalent to τ_h + τ_{h+1} < π/3, which holds.

- **G5-3 (wording).** Step 3 says "the supremum is therefore strictly less than the maximum over the four corners". Read literally this is wrong: the closed-box maximum is 1, attained at the excluded corner (0,0). The correct argument is short:
  - each one-variable section e^{iθ} ↦ |e^{iθ} − P| (P ≠ 0) on an arc avoiding arg(−P) is strictly below the larger of its two endpoint values at every interior point;
  - (0,0) is the only corner equal to 1;
  - so every point of the half-open box has value < 1.

  The conclusion "|x\* − r_{h+1}| < 1 on the whole box" is correct.

- **Step 4.**
  - *4.1.* x_bot = e^{i(θ_s−π/3)}. The endpoint values are 2 sin(τ_{h+1}/2) and the Corner (1,1) expression, both < 1.
  - *4.2.* a < 2 because a ≤ 2 sin(σ/2) + 1. For b < √3, the four corners give:
    - (0,0): b = 0;
    - (1,0): b = 2 sin(σ/2);
    - (0,1): b = 2 sin(δ_r/2);
    - (1,1): b = |q_{h+1}| = 2cos(π/3 − τ_{h+1}/2) < √3, and b² = 3 + L₁(L₁ − 2√3 cos η) < 3.

    The exact cancellation 2√3·cos(π/3 − v) − 2cos(π/6 − v) = 2 sin v holds.
  - *4.3.* (a² − 2)(b² − 2) < 2 holds in all three sign cases, so cos γ₀ > ab/4 ≥ cos(h_q + h_r) and γ₀ < h_q + h_r.
  - *Semicircle.* De Groot Lemma 3.7 (I checked its statement and its use in de Groot Lemma 3.8 at a break) makes q_h, s_h, r_{h+1}, q_{h+1} convex. So φ_q and φ_r lie in the open right semicircle, |φ_q − φ_r| = γ₀, and the arcs overlap on the real line, which covers [ψ_bot, ψ_top]. Numerically: 300,000 feasible samples, 0 violations, minimum margin 0.43 (`a5_latent_checks.py`, item c).
  - The reflection to r_{h+1} is valid: the setup is symmetric and needs t_{h±1}, which holds for h ∈ {2, 3}.

### 2.4 Lemma 3.3
- **s_h ≁ t_{h+1} (all τ_{h+1} ∈ (0, π/3)): PASS.**
  - Re q_h = cos(2π/3 + τ_{h+1}) < −½ strictly.
  - φ_s = θ_s + τ_{h+1} ∈ (π/3, 2π/3), which is strict by Step 1, so Re(s_h) < 0.
  - Re t_{h+1} = ½ + cos(π/3 − τ_{h+2}) ≥ 1.
  - The lattice extension (any lattice x ≥ 1 in a patch with L = h+1) is also right.
- **`_flat_sep_nonflat` (standalone lines 277–307): PASS, every bound.** I checked p_a for a < L and a > R+1, p₋₁ (L = 0 and L ≥ 1), q_a for a < L and a > R, t_a for a < L and a ≥ R, and the three reverse-triangle bounds (norm ≥ 5 gives distance ≥ √5 − 1 > 1).
  - Several "<" signs in the manuscript are really "≤" when the flat run is not maximal (e_{L−1} = 1). The code's 0.001 slack plus half-integer lattice coordinates absorb this in every case.
- **G5-2: FAIL of the written argument; repairable; unused.**
  - The bullet "for k ≤ h − 2, in frame p_h = 0, e_h = 1, Re(s_h) > ½" is **false**. Re(s_h) = ½ + cos θ_s, and θ_s can exceed π/2. A concrete admissible case: τ_h = 50°, τ_{h+1} = 5°, τ_{h+2} = 1° (sum 56° < 60°; break 61° ≥ 60°) gives θ_s = 110° and Re(s_h) = 0.158.
  - **Repair:** t_{h−2} = ω²(e_{h−2} + e_{h−1}), so Re t_{h−2} ≤ −1 (sampled maximum −1.0013), while Re s_h > 0. The separation |s_h − t_{h−2}| > 1 is true.
  - The affected pair (s₃, t₁), and its mirror (r₄, t₂), appears in **no** witness or final set.
- **Minor.** "Re(s_h) > Re(q₂) − 1 > 1.5" is not strict at τ = 0, where Re(q₂) = 2.5. The B-sep conclusion is unaffected; in Gate 4 those distances were all ≥ 1.73.
- **G5-4: coverage of the claim "every non-adjacency asserted in the verifier holds" is incomplete in writing.**
  - **(a) The L > h+1 and R < h formula rules** (standalone lines 406 and 413) are not proved in the manuscript. They are sound:
    - (s_h − p_{h+1}) has negative real part and positive imaginary part in the e_{h+1} frame;
    - rotating to e_L by Δ ∈ [0, π/3) keeps the real part negative, so Re s_h < −(L−h−1)/2;
    - the code's threshold 2.001 − (L−h)/2 has 0.5 of slack;
    - the R < h rule is the mirror image.

    They appear in the provenance of 64 used pairs, but every such pair is also proved by B-sep: **no used pair depends only on them**.
  - **(b) The rigid special clauses** (s_h versus (−1,3) when L = h+1; r_{h+1} versus (R−L−1,3) and (R−L,3) when R = h) are **never used**.
    - Numerically they are true, with minimum distances 1.732 / 1.732, and a limit of 1.000022 approached only at the excluded boundary (`a7_rigid_special.py`).
    - The (R−L,3) case is exactly D1 Part 1's algebra, which carries over verbatim to h = 2.
  - **(c) Cert 12's lists** omit some vertices that the verifier's blanket D2 separations cover (q₆, q₇, p₇, p₈, r₁, s₅ and further lattice points). The uncovered pairs that are used are w\* versus L_0_5, L_3_2, p₇ and q₆, at distances 3.753, 4.778, 5.311 and 4.504.

### 2.5 Lemma 3.4 (D1): PASS (fully analytic, all τ₅ ∈ [0, π/3))
- **Setup.** s₃ = −1 + 2ω = i√3, because the other apex of q₃t₂ is q₂. r₄ = q₄ + ω(t₄ − q₄) is the outward apex; the inner apex q₄ + e₅ lies within 2 sin(τ₅/2) < 1 of q₅. Then r₄ = 2cos D·e^{iM} with D = (π/3 − τ₅)/2.
- **Part 1.** cos D·sin M = (2cos²D + 1)/(2√3), so Im r₄ = √3 − 2 sin²D/√3. Also Re r₄ > 0. So ψ ∈ [−16.7787°, 0), and |r₄ − L\*| = 2 sin(π/6 − ψ/2) > 1.
- **Part 2.**
  - The directions π + ψ, 5π/3 − Φ and −Φ are verified, and their circular order is right.
  - The inward gap 2π/3 − (Φ + ψ) < 2π/3 holds because Φ ≥ π/6 (break condition with τ₃ = 0) and |ψ| ≤ 16.78°.
  - Outward arc: 0 < δ ≤ π/3 + ψ. The identity |u₂ − L\*|² = 1 + 4 sin(δ/2)·[sin(δ/2) − sin(π/3 + δ/2 − ψ)] holds. With 0 < x < y and x + y = π/3 + δ − ψ ≤ 2π/3 < π, we get sin x < sin y, so the value is < 1. L\* is not a neighbor of r₄ (Part 1), so u₂ ≠ L\*.
- **Part 3.** The free closed arc [300°, 420°] is exactly 120°, so three extra neighbors are forced to 300°, 0° and 60°. Then w₁ = s₃ + 1, and |w₁ − r₄| = 2 sin(|ψ|/2) < 0.292.
- **Used in the certificate:** only Part 2 (ext(r₄) ≤ 1), in the 12 forced h=3 rigid leaves. These are tight: S = {p₀, p₂, p₅, q₃, r₄} with N = 14, so 5·14 = 14·5. I recounted N = 14 by hand.

### 2.6 Sections 4 and 5
- **Rigid h=2 frame:** cos τ₃ = 5/6, sin τ₃ = √11/6.
- **Directions of y:** [120°, 136.7787°] around r₃.
- **Range of x₁:** [136.7787°, 153.5573°] around s₂, independent of τ₁. Around s₂, t₁ is at 213.56°, q₂ at 273.56°, r₃ at 16.78° and w\* at 76.78°; every other gap is under 120°.
- **y₁:** [60°, 76.7787°]; |y₁ − L₀,₃|² = 4 − 2√3·cos(α − 30°) > 1 for α > 60°.
- **w_other:** 0.7366 from q₂.

All verified. The Section 5 table numbers are reproduced: 912 = 860 + 52, 272 steps, at most 4 rounds, largest |S| = 11.

## 3. Interval certifier (`certify_5_19_intervals.py`): PASS (rigorous)

- **Primitives.**
  - `iv_acos(x) = iv.atan2(√(1 − x²), x)` is a valid enclosure of arccos.
  - `mpi_atan2` (mpmath 1.3.0) uses correctly directed rounding in every quadrant branch. I read its source.
  - `iv_atan2` sends boxes with x.b < 0 and 0 ∈ y to π + atan2(−y, −x), which lands in the right half-plane, so the branch cut is avoided.
  - Boxes that contain the origin never reach `atan2`, because `d2.a ≤ 0` skips them.

- **`outer_admissible_arcs`.**
  - The inner forbidden arc (φ.b − h_min, φ.a + h_min), with h_min = acos(d.b/2).a, is contained in the true forbidden set of every parameter point in the box. This holds because acos is decreasing and φ(p) ∈ [φ.a, φ.b].
  - The ±2π and −4π copies use the correct shifts for an inner subset: (+2π_hi, +2π_lo) and (−2π_lo, −2π_hi).
  - Blockers with d.b ≥ 2 are skipped, which is conservative.
  - The wrap-merge is outer.
  - I checked every blocker list: blockers outside K are never adjacent to the center. Lm13 is 1.859 from s₂; L₋₂,₄ is 1.276 from w\*; x₁ is 1.242 from t₁; t₃ and t₄ are non-adjacent when τ₅ > 0. Within a branch, y, x₁ and y₁ are non-adjacent by the branch hypothesis.

- **`max_pack_upper_bound`.** WLOG some point of an optimal packing sits at the left end of an arc: rotate the configuration rigidly clockwise inside the outer set. From there the greedy earliest-feasible packing is optimal. step = (π/3).a and 2π_hi are both permissive, and the wrap check is correct. **It gives a rigorous upper bound.**

- **`pair_arcs_collide`.** If both centers hold exactly 2, the lower-angle neighbor of c₁ lies in [l₁, u₁ − π/3] ⊆ [l₁, u₁ − step_lo], and the higher-angle neighbor of c₂ lies in [l₂ + π/3, u₂]. If every pair is at distance < 1, those two neighbors are one vertex, so the union has at most 3. The wrap assertions are correct.
  - The subdivision has no gaps: `iv.mpf([ivmpf, ivmpf])` takes the hull (I tested this), and consecutive pieces share an identical computed endpoint.

- **No floating-point shortcut.**
  - `.a`/`.b` return **`ivmpf` point intervals**, so every endpoint expression (for example `phi.b − half_min` and `target = cur_p + step`) is itself interval arithmetic.
  - **I instrumented all 49 comparison sites. Of 66,655 interval comparisons, 0 were ambiguous** (`a3_ambiguity.py`). So every branch decision was certain, and the run is equivalent to the exact-real algorithm.
  - **Fragility note:** the code relies on Python reading an undecided comparison (`None`) as False. Asserting that each comparison is decided would make this self-checking.

- **The 12 certificates** each encode their lemma correctly:
  - **Cert 7:** r₁ ∈ [τ₃ + 2π/3, τ₃ + 2π/3 + τ₁] around q₁. The lower end comes from |r₁ − t₁| ≥ 1. The upper end comes from Lemma 2.4 on (q₀, p₁, q₁, r₁): ∠(r₁, q₁, p₁) ≥ 2π/3 − τ₁, with p₁ at 240° + τ₃.
  - **Cert 8:** both arcs are 76.78° wide; the shared vertex is a common unit neighbor, so it is w\* or w_other, and w_other is 0.7366 from q₂.
  - **Cert 10:** s₅ ∈ [π/3 − τ₅ − τ₆, π/3] in the e₄ = 1 frame. The lower end comes from Lemma 2.4 on (s₅, q₅, p₆, q₆): ∠(q₅, p₆, q₆) = π/3 + τ₆. The upper end comes from |s₅ − t₄| ≥ 1, with t₄ at 120°. Including τ₅ = 0 and pruning boxes with (τ₅ + τ₆).a > rem are both sound, since the covered domain is a superset. t₃'s arc is [π/3 − τ₅, 2π/3], narrower than 120°.
  - **Cert 12b:** a_{p₋₁} ∈ [2π/3, 5π/3] is the full range at least 60° from q₀ and p₁.

- **G5-7 (latent).** The early-True paths in `pair_arcs_collide` (one arc narrower than π/3, or the multi-arc case with one pack ≤ 1) do not check that the other center holds at most 2, so 1 + 3 = 4 would slip through. Instrumented: **never taken.** All 118 True outcomes came from the full collision test with both packs equal to 2 (`a6_pair_paths.py`).

## 4. Standalone verifier and test suite

- **Imports** are stdlib only. It shares no code with `probe_5_1a_*`, and neither does the certifier, which imports only mpmath and stdlib.
- **Identical model.** On all 912 leaves the final state equals the prover's: vertices, nb, ext, non_adj, sel and v2c (`a1_model_diff.py`; diff counters empty). This makes it an independent re-implementation of the same axiom set. Its soundness therefore rests on those axioms, which I audited.
- **Provenance of every used fact** (`a2_provenance.py`):
  - **Separations:**
    - base de Groot separations: 13,968 uses;
    - lattice distances: 4,154;
    - B-sep: 3,050;
    - flat-vs-nonflat: 552;
    - Re-sep L = h+1 (rx ≥ 1, the analytic clause): 264;
    - Re-sep R = h (rx ≤ R−L): 170;
    - branch definitions: 296;
    - Clean rules: 16;
    - D2 w\* separations: 252.

    The rigid special clauses are used 0 times.
  - **Caps:**
    - p₋₁, p, q₁–q₅ (Prop. 2.3);
    - t (Lemma A);
    - s_h, r_{h+1} (Lemma B);
    - lattice 6 − occ − extra (generalised Lemma 4.5);
    - flat t, q₆, the Clean caps for pinned vertices (Lemma B);
    - D1 ext(r₄) ≤ 1: 12 uses;
    - D2 caps from Certs 1, 2, 3, 4, 6, 7 and 9, plus Lemma B for s₂;
    - Lemma C savings (Cert 10): 8 uses.

    Every one traces to a proved statement.
- **Geometric harness** (`a4_geom_harness.py`). For each of the 1,064 states (every pre-round state and every final state), it sampled 60 geometries per leaf × 3 placements of the special vertices. Each sample:
  - places s_h and r_{h+1} on their Step-1 arcs, honouring eL, eR and sr_adj, with exact root-solving;
  - solves the rigid closure for τ₃ (h=2) or τ₄ (h=3);
  - places y, w\*, x₁ and y₁ on their admissible arcs and p₋₁ on its arc.

  Results: **0** violated S-pair separations out of 3,480,120 checks, **0** missing unit edges at ext = 0 S-members, **0** lattice/strip mismatches, and every leaf had feasible samples.
- **Forcing logic.**
  - Phase A checks every forcing step against the state from before that round.
  - Each lattice forcing step requires: the target in wS; s ≥ 2; occ + sf + ext = 6; and **no symbolic flank listed in another wS member's nb**.
  - The flank-forcing argument is sound: equality forcing makes every counted slot real, so a flank adjacent only through another member's ext slot would be counted twice, which is a contradiction.
  - Forced flank positions are always removed by the r_L, r₁, s_R and s₅ merge rules (all four checked by cyclic-order arguments).
  - The generalised Lemma 4.5 extra caps make occ + sf + ext = 5 for any vertex with a missing (−1,1) or (R−L+1,1) direction, so no duplicate q is ever created.
  - The D2 preconditions (ext(r₃) = 1 with L₋₁,₃ present; ext(s₂) = 1 with w\*; ext(s₂) = ext(r₃) = 2 for Z) match Lemma 4.2.
- **Partition.** 912 leaves over 384 states, including 56 direct plus 8 × 3 D2 sub-leaves. The sub-branches are exhaustive: Y1/Y2 split on y ~ s₂; Y2a/Y2b and Zt_a/Zt_b split on x₁ ~ w\*; Z_notouch/Z_touch split on y₁ ~ t₃.
- **pytest:** 17/17 passed in 3.3 s.

## 5. Issues found

| ID | Class | Location | Finding | Effect on Theorem 1.1 |
|---|---|---|---|---|
| G5-1 | Manuscript statement error | PROOF_5_19.md §3 preamble | Lemma 2.4 is stated without the simple-quadrilateral (same-side) hypothesis, which makes it false. Counterexample: β = γ = 60° zig-zag. | None; every use is same-side. Fix the statement. |
| G5-2 | Manuscript argument error | Lemma 3.3(1), bullet on t_k with k ≤ h−2 | "Re(s_h) > ½" is false (gives 0.158 at τ = (50°, 5°, 1°)). Correct proof: Re t_{h−2} ≤ −1 and Re s_h > 0. | None; the pair is never used and the conclusion is true. |
| G5-3 | Manuscript wording | Lemma 3.2 Step 3 | "Supremum strictly less than the corner maximum" is wrong when read literally. Replace with the edge-wise strict-unimodality argument (§2.3). | None. |
| G5-4 | Manuscript coverage | Lemma 3.3 / Lemma 4.2(3) | Missing written proofs for: the L > h+1 and R < h Re-sep formulas (sound; proof sketch in §2.4); the rigid special clauses (unused; numerically true); D2 blanket separations outside Cert 12's lists (the used ones are 3.75–5.31 apart). | None. |
| G5-5 | **Latent unsound cap** | Z_notouch: `_install_wstar` plus D2 refresh (both codes) | ext(r90) = 3 with nb = {s₂, r₃} undercounts by 1. When y₁ = 76.7787°, w\* is adjacent to y₁ and can still have three more neighbors at 60° spacing, all ≥ 1 from every modeled vertex (`a5_latent_checks.py`). The G4-1 fix restored soundness for separations but not for counting. | None: r90 is in no Z_notouch witness or final set. Fix by setting ext(r90) = 4 in Z_notouch, or by adding a pessimistic r90–r95 edge. |
| G5-6 | Latent, weaker precondition | standalone lines 396 and 426–431 (and the prover) | The D1 Part 3 cap ext(L\*) ≤ 2 is applied after checking only (2−L,4); the lemma also needs L_{2−L,3}. The D2 cap ext(L₋₁,₃) ≤ 1 does not check that (0,3) is present. The base caps of r99, r91, r95 and r90 (3/3/4/3) are not certified. | None: L\* is never in any S; (0,3) is always present; r99, r91 and r95 are never in any S; r90 is used only with certified caps. |
| G5-7 | Latent certifier logic | `pair_arcs_collide` early-True paths | One center capped at 1 plus the other capped at 3 would wrongly return True. | None: the path is never taken. |
| G5-8 | Fragility | certifier comparisons | Correctness depends on 0 ambiguous comparisons (true today: 66,655 decided). Add assertions that each comparison is decided. | None today. |
| G5-9 | Process | repository | PROOF_5_19.md, cert_5_19.json and every script and test are **untracked** (no commit contains them). The prover re-run differs on 43 leaves through CP-SAT ties, so the frozen JSON (sha256 `c0261dbe…3242`) is the artifact of record. | None mathematically. Commit and tag before any claim. |
| G5-10 | Inherited dependency | de Groot §§2–3 | The proof uses de Groot Lemmas 2.3–2.8, 3.1–3.4, 3.7 and 3.8–3.9 verbatim. I audited their statements and the k = 5 carry-over, but not every proof inside the preprint. | This is a dependency, not a defect. |

## 6. What still stands between this package and an unconditional public PASS

1. **Fix the manuscript errata G5-1 to G5-4** and write out the per-rule justification table. §4c above gives it in compressed form, so a reader can match each verifier axiom to its lemma.
2. **Fix the latent model defects G5-5 to G5-7**, so the axiom set is sound everywhere and not only on the paths that are used. Then re-run the certificate and pytest.
3. **Commit and tag** the frozen certificate, the manuscript and the scripts (G5-9).
4. **Accept or independently audit de Groot §§2–3** (G5-10). Optionally, formalise in Lean the finite replay and the two analytic lemmas the certificate leans on most (B and D1).

**Subject to items 1–4, I found no mathematical gap in the proof of Theorem 1.1, g(n) ≥ ⌈5n/19⌉.**

## 7. Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run python scripts/certify_5_19_intervals.py
uv run python scripts/verify_cert_5_19_standalone.py
uv run pytest -v
uv run python /tmp/v1066_gate5_audit/a1_model_diff.py        # standalone vs prover model, all 912 leaves
uv run python /tmp/v1066_gate5_audit/a2_provenance.py        # provenance of every used separation and cap
uv run python /tmp/v1066_gate5_audit/a3_ambiguity.py         # 66,655 interval comparisons, 0 ambiguous
uv run python /tmp/v1066_gate5_audit/a4_geom_harness.py      # geometric harness on standalone states
uv run python /tmp/v1066_gate5_audit/a5_latent_checks.py     # G5-5 (r90), G5-2 counterexample, convexity, far pairs
uv run python /tmp/v1066_gate5_audit/a6_pair_paths.py        # pair_arcs_collide decision paths
uv run python /tmp/v1066_gate5_audit/a7_rigid_special.py     # unused rigid-special Re-sep clauses
```
