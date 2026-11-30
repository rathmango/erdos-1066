# Cycle 8B Abduction Debate — Pillar II (`Lower5_19_StripBreak`, `Lower5_19_ClassI`, `Lower5_19_ClassII`)

- **Date:** 2026-11-30
- **Participants:** Lead Researcher + Abduction Debate Partner (`gemini-4-carbon-high`, Dispatch `ctx_ce808dade8be`, Task `task_0b5eabb68158`)
- **Baseline:** `927afbb` (`v4.0-layer2-pillar1-and-arxiv`, Gate 8A Opus PASS)
- **Full Partner Analysis:** `/tmp/cycle8b_abduction_r1.md` (incorporated below)

## 1. Raw Observations & Questions Debated
1. **Gate 8A M-3 (`OuterBoundary` interior containment not exported):** Does any proof in Lemmas A.7–A.12 or Sections 3–4 need global `inPoly` containment, or do `(O2)`, `(O3)`, `outer_vertex_angle_ge_deg`, `directed_lemma_A_2_plane(_strict)`, and `penny_edges_disjoint_aux` suffice 100%?
2. **Gate 8A M-4 & n-8 (`StripGeoContext` & 0-based vs 1-based indexing):** How to specify `StripBreakData M` with zero off-by-one risk and complete spec fields for Pillars II & III?
3. **Lemma 3.2 / 3.3 Ordering & Reflection Symmetry:** Zero circularity between Lemma 3.2 Step 1, Lemma 3.3 (`B-sep`/`Re-sep`/`flatSepNonflat`), and Lemma 3.2 Steps 2–4; exact `reflectX` symmetry lifting `s_h` proofs to `r_{h+1}`.
4. **Class II Frame Bridge to `Lower5_19_Intervals.lean`:** Exact rigid `h = 2` pinning (`s_2, r_3, τ_3`), numerical precision guards for all 8 `memIv` angle domains (`Certs 1–10`, `12a/b/c`), analytic `y_1` separation, and Cert 8 `w*` extraction.

## 2. Converged Abductive Decisions & Traps Neutralized
1. **Zero Global Interior Containment & Zero Pentagon/Crossing Machinery (`~500 lines saved`):**
   - Global interior containment is NEVER needed in Pillars II or III.
   - **Uniform outward ordering (`Lemma A.8`):** Order $q_i$'s outward neighbors by $\phi_i(w) = \mathrm{ccwAngle}(\mathrm{dirVec}\; q_i\; p_{i+1}, \mathrm{dirVec}\; q_i\; w) \in [\frac{2\pi}{3}-\tau_{i+1}, \pi+\tau_i]$ with $\phi_i(s_i) < \phi_i(r_i)$.
   - **Lemma A.11 Part 1 (Hypothesis H1):** In the $(q_i = (0,0), q_{i+1} = (d, 0))$ frame, $x = \beta - L$ and $y = \varepsilon - L$ satisfy $x + y \ge 2L + \frac{\pi}{3}$ (`|s_i - r_{i+1}|^2 ≤ 4 sin^2(u - L) < 1`), directly yielding $\tau_i + 2\tau_{i+1} + \tau_{i+2} \ge \frac{\pi}{3}$ without quadrilateral convexity or pentagon angle sums.
   - **Lemma A.11 Part 2 (`a + b < α` in 1 line):** For a break $s_i \neq r_{i+1}$, the non-break rhombus apex $T = q_i + q_{i+1} - p_{i+1}$ has maximum possible $\phi_{i+1}(T) = \pi + \tau_{i+1}$, forcing $T \notin X$, hence $|s_i - q_{i+1}| > 1$ and $|r_{i+1} - q_i| > 1$ strictly. `directed_lemma_A_2_plane_strict` gives $\beta + \alpha > \pi$ and $\varepsilon + \alpha > \pi$, i.e., $a < \alpha/2$ and $b < \alpha/2$, so $a + b < \alpha$ by `linarith`!
   - **Lemma 3.2 Step 4.3 (`cross2 > 0` in 3 lines):** In the $(q_h, q_{h+1})$ frame, `cross2 (q_{h+1} - s_h) (r_{h+1} - s_h) = d sin y - sin(x + y) > sin(2L) - sin(τ_{h+1}) > √3/2 - √3/2 = 0` (since $L < y < \pi - L$ and $x + y \in [\pi - \tau_{h+1}, \pi)$), and similarly `cross2 (q_h - s_h) (q_{h+1} - s_h) = d sin x > 0` and `cross2 (q_h - s_h) (r_{h+1} - s_h) = d sin x - sin(x + y) > 0`!
2. **Two Numerical Precision Guards for `Lower5_19_Intervals.lean`:**
   - **Guard 1 (`tau3_bounds_8d`):** Prove `58568554 / 10^8 < τ_3 < 58568555 / 10^8` via 5 rational double-angle halvings (`x / 32`) + `Real.cos_bound` + `Real.strictAntiOn_cos` so `2π/3 + τ_3 < 2.680081 = x1Hi` passes cleanly.
   - **Guard 2 (`Real.pi_gt_d20`):** Use `Real.pi_gt_d20` / `Real.pi_lt_d20` so `2π/3 > 2.094395 = yLo` passes cleanly.
3. **Modular Pillar II File Split (3 fast-compiling `sorry`-free files):**
   - `Erdos1066/Lower5_19_StripBreak.lean`: `RigidIso`, Lemmas A.7–A.12, fully specified paper-indexed `StripBreakData M` & `exists_strip_break_data`.
   - `Erdos1066/Lower5_19_ClassI.lean`: Lemma 3.1, Lemma 3.3 (`B-sep`, `Re-sep`, `flatSepNonflat` + `reflectX`), deriv-free `cos`-quasiconvexity + Lemma 3.2 (`s_h` + `reflectX` lift to `r_{h+1}`), Lemma 3.4 (D1).
   - `Erdos1066/Lower5_19_ClassII.lean`: Rigid `h = 2` pinning, `tau3_bounds_8d`, all 8 `memIv` bridges, analytic `y_1` sep, Cert 8 `w*` extraction, arbitrary-frame lifts of Lemma 4.1 (`Cert 10`) & Lemma 4.2 (`Certs 1–9`, `12a/b/c`).
