# Cycle 6A-bis / Gate 5b: Final Independent Sign-Off Audit, `g(n) ≥ ⌈5n/19⌉`

**Auditor:** Independent Data/Numerical Verifier (Claude Code Opus 5.5 `xhigh`). Orca task `task_0d14c808b21b`, dispatch `ctx_d9b1d6992bf3`. 2026-11-30.

**Policy:** I modified no repository files. `git status` shows the same 18 entries before and after this audit. All scripts and outputs are in `/tmp/v1066_gate5b_audit/` (scripts prefixed `a*` are reruns of my Gate 5 tools; `b*` are new).

**Artifacts audited:**
- `docs/PROOF_5_19.md` (378 lines, including Appendices A and B);
- `certify_5_19_intervals.py`, `verify_cert_5_19_standalone.py`, `probe_5_1a_prove_5_19.py` and `test_proof_5_19.py`;
- `cert_5_19.json` (sha256 `c86579204c23d2fb1453a9420be16fb5c4e679745c2fa65dd3b54955252c9545`).

---

## 0. Verdict summary

| Item | Verdict |
|---|---|
| **G5-1:** directed Lemma A.2, plus all 11 citations | **PASS.** The lemma is correct as stated and has no zig-zag loophole. All 11 uses are correctly instantiated. |
| **G5-2:** Lemma 3.3(1), t_k with k ≤ h−2; strict p₋₁/q₀ bound; non-strict `_flat_sep_nonflat` | **PASS** |
| **G5-3:** Lemma 3.2 Step 3 one-variable chain on the half-open box 𝓑 | **PASS** |
| **G5-4a:** rotation proofs for the L > h+1 and R < h Re-sep rules | **PASS** |
| **G5-4b:** rigid-special Re-sep clauses deleted | **PASS.** Gone from both codes; only the proved generic clauses remain. |
| **G5-4c:** Cert 12 extension | **PASS.** I scanned 2,342 special-vertex separation instances across all D2 states: **0 uncovered** (each is covered by Cert 12, a branch hypothesis, or a written analytic bound). The 16 listed lattice coordinates are exactly the coordinates reachable in D2. |
| **Appendix B** (axiom → proof table) | **PASS**, with one wording nit (N-1). |
| **G5-10:** Appendix A, Lemmas A.1–A.12, every line | **PASS.** Every lemma re-derived independently; 4 cosmetic nits (N-2 to N-5). No step depends on de Groot's preprint. |
| **New Lemma 4.2(1):** deg(L₋₁,₃) ≤ 5 when w\* and L₀,₃ exist | **PASS.** The 3-line proof is correct; Cert 8 bounds \|L₋₂,₃ − w\*\| by 0.29180 (exact value √(2 − √(11/3))). L₋₂,₃ is never created in D2. |
| **G5-5** (Z_notouch ext(r90)) and **G5-6** (D2 base caps and preconditions) | **PASS.** r90 and r95 caps are sound by Δ ≤ 6. The r99 and r91 caps are true (rigorously at most 3 against a cap of 4), but the "Δ ≤ 6" justification given for them is not valid as written (N-1). |
| **G5-7:** `pair_arcs_collide` | **PASS.** The `p1_ub + p2_ub ≤ 3` guard is sound. Every True outcome comes from the single-arc collision test with both packs equal to 2. |
| **G5-8:** decided comparisons | **PASS.** 70,579 asserted-decided comparisons in my run (the manuscript says 70,576). An independent wrapper counts 70,762 raw comparisons, 0 ambiguous. |
| **Prover = standalone model** on the new certificate | **PASS.** All 912 leaves are identical (vertices, nb, ext, non_adj, sel, v2c). |
| **Geometric harness** | **PASS** on both scopes, with **0** violations, **0** missing unit edges and **0** coordinate mismatches: <ul><li>witness and final pairs: 1,056 states, 3,404,520 sampled checks;</li><li>all pairs in every D2 state: 116 states, 18,581,040 checks.</li></ul> |
| **Certificate** | **PASS.** 912 leaves (860 close at round 0, 52 need forcing), 256 forcing steps, at most 4 rounds, 0 final failures. The four Zt `*101110` leaves now close at round 1 with S = {L₋₁,₃, p₅, q₃, q₆, t₄} and N = 14, exactly at 5/19 (recounted by hand). |
| **pytest** | **PASS: 17/17** |
| **G5-9:** commit and tag | **OPEN.** Every artifact is still untracked (no commit contains them). |

### Final verdict (item 4 of the checklist)
I found **no mathematical gap** and **no remaining dependence on an unrefereed preprint**.
- Appendix A re-proves everything previously taken from de Groot §§2–3, and the §5 forcing rule is now justified in place.
- Every verifier axiom that the 912-leaf certificate uses traces to a correct written proof (Lemmas 2.1, 3.1–3.4, 4.2(1), A.1–A.12) or to a rigorous interval certificate (Certs 1–10, 12).

**Once the frozen artifacts are committed and tagged (G5-9), my sign-off is: unconditional, self-contained PASS on Theorem 1.1, g(n) ≥ ⌈5n/19⌉.** This rests on the standard trust for any computer-assisted proof: correct execution of CPython, of the stdlib verifier and of mpmath 1.3.0's interval primitives (whose directed-rounding `atan2` I read in Gate 5). There is no Lean formalisation.

The nits N-1 to N-5 are cosmetic. None changes any inference the certificate uses. They are worth fixing in the next manuscript revision.

---

## 1. Lemma A.2 and every citation (G5-1)

**Lemma A.2 re-derived.**
- |x − v|² = 2 − 2cos α_u ≥ 1 gives α_u ∈ [π/3, 5π/3]; the same holds for α_v.
- If either angle is ≥ π, then the sum is ≥ 4π/3.
- Otherwise x = e^{iα_u} and y = 1 − cos α_v + i sin α_v. Then
  - |x − y|² = 3 − 2cos α_u − 2cos α_v + 2cos(α_u + α_v), and
  - with A = α_u/2, B = α_v/2: 8cos(A+B)·sin A·sin B = 2(cos 2A + cos 2B) − 2(1 + cos 2(A+B)), which gives the product form 1 − 8cos(A+B)·sin A·sin B.
  - Since sin A, sin B > 0, |x − y| ≥ 1 if and only if A + B ≥ π/2, with strictness preserved.
- The directed definition makes the zig-zag configuration harmless: there α_v = 5π/3 and the sum is 2π.

**Every citation, checked for vertex roles, the CCW/CW direction, and the five distance hypotheses:**
- **Lemma 3.1:**
  - (p_i, q_i; q_{i−1}, r_i), with α_u = π/3 + τ_i;
  - (q_i, t_i; r_i, z), with α_v = ρ;
  - (t_i, q_{i+1}; x, s_{i+1}), with α_u = λ;
  - the mirror at q_{i+1}, using q_{i+2}.
- **Lemma 3.2:**
  - Step 1, strict form: (q_h, p_{h+1}; s_h, q_{h+1}). Here α_v = π/3 + τ_{h+1}, and θ_s ∈ (−30°, 180°) makes α_u = θ_s + π/3 unambiguous.
  - The mirror of Step 1 for θ_r.
  - Step 2: (q_h, s_h; t_{h−1}, x₁), with α_u = 2π/3 + τ_h − θ_s and α_v = α_L.
- **Lemma A.4:** x ≠ y because the edge is nontriangular. The two gaps used are distinct because δ ≥ 3.
- **Lemma A.8:** (p_i, q_i; q_{i−1}, a₃) and (q_i, p_{i+1}; a₁, q_{i+1}).
- **Lemma A.11:** α′ + β′ ≥ π and α″ + ε′ ≥ π, where ε′ is the CCW angle at q_{i+1} from p_{i+2} to s_{i+1}.

## 2. Sections 3–4 errata fixes (G5-2, G5-3, G5-4) and Lemma 4.2(1)

**G5-2 (Lemma 3.3(1)).**
- t_{h−2} = ω²(e_{h−2} + e_{h−1}), so Re t_{h−2} ≤ −1; and Re s_h = ½ + cos θ_s > 0.
- For p₋₁ and q₀: Re q_h > 1.5 + (h−1)/2 ≥ 2. The direction of s_h − q_h is θ_s − Σ_{1}^{h} τ_j, which lies in (0, π/3], so Re s_h > 5/2.
- For q₆, q₇, p₈: Re q_j > 3/2 and Re p₈ > 2 in the e_{h+1} frame.
- In the flat-vs-nonflat bounds, Re(ω²e_j) ≤ −½ and Re(ωe_j) ≤ ½ for j < L, and Re(ωe_j) ≥ ½ for j > R. Every threshold keeps at least 0.001 of slack. I re-checked all 8 bullets.

**G5-3 (Lemma 3.2 Step 3).** The chain is f(θ_s, θ_r) ≤ max over the θ_s endpoints, where:
- f(θ_s^max, ·) < 1 from corners (1,0) and (1,1);
- f(θ_s^min, θ_r) < 1, either at θ_r^min (corner (0,1)) or by strict interior unimodality against f(0,0) = 1.

This is correct.

**G5-4a.**
- Im_{e_{h+1}}(s_h − p_{h+1}) = sin(2π/3 + τ_{h+1}) + sin φ_s > 0. Rotating by Δ ∈ [0, π/3) gives Re = cos Δ·Re − sin Δ·Im < 0.
- Re_{e_L}(p_L − p_{h+1}) > (L−h−1)/2. Hence the code's threshold 2.001 − (L−h)/2 leaves 1.501 of slack.
- The mirror gives Re r_{h+1} > (R+1−L) + (h+1−R)/2 − ½, which matches the R < h rule with the same 1.501 slack.

**Lemma 4.2(1), new.**
- Around L₋₁,₃ the occupied neighbors r₃, t₃ and L₀,₃ sit at 240°, 300° and 0°. Every other gap is 60°, so three extra neighbors are forced to 60°, 120° and 180°.
- The 180° site is (−2,3) = r₃ + e^{i2π/3}, while w\* = r₃ + e^{i(2π/3 + τ₃/2)}. So |L₋₂,₃ − w\*| = 2 sin(τ₃/4) = √(2 − √(11/3)) = 0.29180.
- The code cap ext = max(0, 5 − occ) is sound, since every occupied lattice neighbor is a real neighbor.
- This cap is used 12 times: 8 in Y2a, with value 1, matching the old Cert 2 value; and 4 in the Zt finals, with value 2, which carry the tight 5/19 closures.

**§5 forcing rule.** The site (−1,1) lies 2 sin(τ_L/2) < 1 from q_{L−1}, because q_{L−1} = ω²e^{iτ_L}. Together with "degree 6 forces the 6 lattice sites", this justifies the extra-cap and pessimistic-edge rule.

## 3. Appendix A, line by line (G5-10)

- **A.1:** crossing argument (strict unless collinear), Δ ≤ 6, components, and both cut-vertex cases. **PASS.**
- **A.3:** (t−2)π ≥ (π/3)·Σ(j−1)D_j, which gives Σ(4−j)D_j ≥ 6. **PASS.** Nit **N-2**: H should be the plane subgraph drawn in the closed disk of Q, not the induced subgraph, because an induced chord could be drawn outside Q. In every use (Q = C, or a chord plus a boundary path) these coincide, since internal path vertices cannot reach outside Q without crossing it.
- **A.4:** excess bookkeeping and gap disjointness (deg ≥ 3), giving d₃ ≥ d₅ + 2d₆ + b + B + 6. **PASS.**
- **A.5:**
  - x₂ … x_{D−1} form a right-anchored run, so D ≤ 8 and k ≤ 5.
  - d₃ ≥ 6 rules out wrap-around.
  - In the odd case, x_{D−1} and x_{D+1} are both apexes of v·q, so they are √3 apart (a common neighbor x_{D+1} is impossible at the degree-3 vertex v).
  - Chord deficit: ≤ 2 + 2 + 1 = 5 < 6.
  - Neighborhood counts: 4k−2−(k−1) and 4k−1−k, both equal to 3k−1.

  **PASS.**
- **A.6:**
  - The induction and its strengthening hold.
  - The merged-interval exclusion: E ≤ 8, |S| = E/2+1 or (E+3)/2 ≤ 5 (odd E ≤ 7), a triangle obstruction for y_{E−1}u_{j+1}, a chord deficit ≤ 5, degree sum 4|S|−2 with |S|−1 shared vertices, so N ≤ 3|S|−1.
  - M_s = N + A ≥ d₃ ≥ N + d₆ + B + 6, so A > B.
  - p₇p₈ is triangular by the run definition.

  **PASS.** Nit **N-3**: "reversing orientation" must be paired with a reflection of the plane to keep the interior on the left. This is a harmless WLOG.
- **A.7:** Re p₋₁ < ½ (both equality cases excluded) and all six families of projection and length bounds. I recomputed each vector identity, for example q_a − t_b = (1−ω)(e_b + e_{b+1}) + Σe_j + ωe_a. **PASS.** Nit **N-4**: "Re q_j > 3/2", "Re t_j > 2" and "Re(q_b − p_a) > 3/2" should be "≥" when τ = 0. Every conclusion still holds because Re p₋₁ < ½ strictly or the margin is ≥ ½.
- **A.8:**
  - At most two (needs q₇).
  - At least two: |S_i| = ⌊i/2⌋ + 3 ≤ 5. The shared-vertex count is |B_i| − 2, or one more through q₀ when deg p₋₁ = 4. The four reference vertices lie in N(B_i).
  - The outward neighbors lie in the q_{i+1} → q_{i−1} sector, because the other sectors are narrower than 2π/3 next to unit neighbors.

  **PASS.**
- **A.9:** the rhombus formula, the angles 2π/3 − τ, H(a,b) increasing in b, and H(a,0) = cos(a − π/3) − ½ ≥ 0. **PASS.**
- **A.10:** a reflex B would give ∠DBC ≤ π/3 and ∠ABD < 2π/3. For the angle bound, |B−C|² = d² + 4cos²u − 4d·cos u·cos v is maximized at |v| = u − L, which forces an angular gap < π/3. **PASS.**
- **A.11:**
  - **First inequality.** The chain through the convex quadrilateral and the simple pentagon gives π/3, so τ_{i+1} > 0. s_i ∈ 𝓗⁺ because β > (π − α)/2.
  - **Second inequality** (the 4-line chord-alternation argument, verified):
    - in coordinates the ray p_{i+1}s_i sits a = 90° − β/2 clockwise from p_{i+1}q_i, which is inside the angle since a < α;
    - X ≠ Y, because otherwise one of the two segments would have length ≥ 2;
    - if a + b > α, the alternating chords would cross inside the convex quadrilateral, but their lines meet only at p_{i+1} ∉ 𝓗⁺;
    - so τ_{i+1} = a + h + b − π/3.
  - **Both cosine-rule cases verified:**
    - a ≤ π/6: (d−1)(d+1) ≤ (d−1)·4cos²a;
    - a ≥ π/6: d² − 3d/2 + 2 ≤ 3d/2 ≤ √3·d·sin 2a, which rearranges exactly to cos h ≤ cos(π/3 − a).

  **PASS.** Nit **N-5**: the 𝓗⁺ membership and the "ray inside the angle" steps are stated tersely. They follow from the cyclic order as shown above.
- **A.12:**
  - Separated breaks: every coefficient in the averaged sum is ≤ 1 (j+2 ≤ 6).
  - Adjacent breaks: the second inequality plus its mirror, with b′ + c′ = ½(π/3 + ∠s_{i+1}q_{i+1}r_{i+1}) ≥ π/3 (i+3 ≤ 7).

  **PASS.**

## 4. Code changes

- **Certifier.**
  - `iv_cmp` asserts that every comparison is decided. Sorting and wrap-merge both go through it.
  - The only remaining raw comparison picks which dimension the B&B splits. That choice affects efficiency only, never soundness.
  - The new `pair_arcs_collide` logic is sound.
  - Cert 8 adds an upper bound on |L₋₂,₃ − w\*|: 0.29180.
  - Cert 12 additions:
    - **12a:** 15 strip vertices plus 16 lattice points for w\*, pinned x₁, the x₁ interval, y and y₁, each with the correct exclusions.
    - **12b:** the left end {p₋₁, p₀, q₀} over τ₁, a_{p₋₁} ∈ [2π/3, 5π/3] and f_{r₁}, with r₁ ∈ [τ₃ + 2π/3, τ₃ + 2π/3 + τ₁].
    - **12c:** the right end {p₇, p₈, q₆, q₇, s₅} over τ₆, τ₇ and f_{s₅}, with s₅ ∈ [π/3 − τ₆, π/3] (τ₅ = 0).
  - Every frame formula re-derived. **PASS.**
- **Standalone verifier and prover.**
  - The deleted clauses and the D1 Part 3 cap are gone.
  - The preconditions `(0,3) ∈ c2v` (Y1 cap on L₋₁,₃) and `(−1,3) ∈ c2v` (w\* ≤ 1) are present.
  - The guards (r90 vs (−2,3); r99 vs (−2,3), (−2,4); r95 vs (−1,3), (−1,4), (−2,3), (−2,4)) are present.
  - The universal base caps are 4/4/5/4.
  - Both codes produce identical models on all 912 leaves (`a1_model_diff.py`). **PASS.**
- **N-1 (Appendix B wording).** "Δ ≤ 6 ⟹ ext ≤ 6 − |nb|" holds only when every nb member is a real neighbor. For r99, nb contains the pessimistic edge y–L₋₁,₃ (real only at 120°). For r91 in Y2a/Zt_a, nb contains the pessimistic edge x₁–t₁ (real only at 153.56°).
  - The caps are nonetheless true: a rigorous interval B&B gives at most **3** neighbors outside nb against a cap of 4 (`b3_base_caps.py`).
  - r99 and r91 appear in no witness or final set.
  - **Fix:** cite this bound, or use 6 − |real nb|.

## 5. Usage provenance on the new certificate (`a2_provenance.py`)
- **Separations** in witness and final sets come only from: base strip; branch definitions; B-sep; lattice distances; Clean rules; Re-sep for L = h+1 (rx ≥ 1), L > h+1, R = h and R < h; flat-vs-nonflat; and the D2 w\* rules (Cert 12).
- **Caps** come only from: Prop. 2.3 and A.6/A.8; Lemma A (A.1); Lemma B; the lattice, flat-t and q₆ caps; the Clean caps; D1 ext(r₄) ≤ 1 (12 uses); Cert 1 (s₂, Y1); Lemma B with w\* (s₂); Lemma 4.2(1) (12 uses); Certs 3, 4 and 6 (r90); Cert 7 (t₁); and Cert 9 (t₃).
- **Lemma C savings** (Cert 10) are used 8 times.
- The only D2 special vertex in any witness or final set is r90: 16 times in Y2a and 2 in Zt_a, always under a certified cap.

## 6. Remaining items
1. **G5-9 (process, blocking for the sign-off claim):** commit and tag the manuscript, `cert_5_19.json` (sha256 `c8657920…c9545`), the three scripts and the tests. Today none of them is tracked.
2. **Nits N-1 to N-5:** cosmetic manuscript fixes, recommended.
3. **Wording:** "`L_-2_3` is never created in any of the 912 leaves" is true only for D2. It is legitimately forced in the four h=1 `*011101`/`*011100` leaves, in the [2,5] patch frame where no w\* exists, and my harness validated those states.
4. **Optional:** formalise the stdlib replay and Lemmas A.2, 3.2 and 3.4 in Lean.

## 7. Reproduction
```
cd /Users/mingyu/erdos-1066/experiments
uv run pytest -v ; uv run python scripts/certify_5_19_intervals.py ; uv run python scripts/verify_cert_5_19_standalone.py
uv run python /tmp/v1066_gate5b_audit/a1_model_diff.py        # prover = standalone, 912 leaves
uv run python /tmp/v1066_gate5b_audit/a2_provenance.py        # provenance of every used fact
uv run python /tmp/v1066_gate5b_audit/a3_ambiguity.py         # 70,762 raw comparisons, 0 ambiguous
uv run python /tmp/v1066_gate5b_audit/a4_geom_harness.py      # witness/final pairs, 1,056 states
uv run python /tmp/v1066_gate5b_audit/a6_pair_paths.py        # pair_arcs_collide decision paths
uv run python /tmp/v1066_gate5b_audit/b1_cert12_coverage.py   # Cert 12 coverage of every D2 special separation
uv run python /tmp/v1066_gate5b_audit/b2_d2_allpairs.py       # all-pairs geometric check, every D2 state
uv run python /tmp/v1066_gate5b_audit/b3_base_caps.py         # rigorous r99/r91 base caps (<= 3)
```
