# Gate 5 Abduction Debate Log — Self-Containment (`G5-1..G5-10`), Cycle 6A-bis Polish, and Cycle 6B Lean 4 Architecture

- **Date:** 2026-11-30
- **Participants:** Lead Researcher (`gemini-4-neon-xhigh`) & Abduction Debate Partner (`gemini-4-carbon-high`, dispatches `ctx_250311348ba5` & `ctx_031569658cdb`)
- **Trigger:** Gate 5 Independent Adversarial Audit by Claude Code Opus `xhigh` (`docs/verifications/CYCLE6A_GATE5_OPUS_AUDIT.md`, dispatch `ctx_602d2f636826`), which returned **PASS for the mathematics of Theorem 1.1 (`g(n) >= ceil(5n/19)`)** with zero gaps in any used proof step and 10 non-breaking polish/dependency items (`G5-1..G5-10`).

---

## 1. Competing Hypotheses Debated (Round 1)

1. **Axis 1 (`G5-1..G5-10` Scope):**
   - `H1A`: Fix only `G5-1..G5-9` and leave `G5-10` (de Groot §§2–3) as a citation to an unrefereed preprint.
   - `H1B`: Close **`G5-1..G5-10` together** in Cycle 6A-bis by patching `G5-1..G5-8`, minimizing the verifier TCB (deleting unused rules + using universal $\Delta \le 6$ base caps `6 - |nb|` so `cert_5_19.json` remains bit-for-bit unchanged), AND writing a complete, self-contained **Appendix A** in `docs/PROOF_5_19.md` re-proving §§2–3 directly at $k = 5$ so our proof has **zero dependence on any unrefereed preprint**.
2. **Axis 2 (Cycle 6B `sorry`-Free Lean 4 Suite):**
   - Exact 7-module architecture under `Erdos1066/` matching DeepMind `FormalConjectures/ErdosProblems/1066.lean`:
     1. `Pollack.lean` (`Real.arcsin` leftmost-vertex $\deg \le 3$, zero topology)
     2. `G11.lean` (Pfender's 11-vertex $\chi = 4$ penny graph)
     3. `Upper6_19.lean` ($g(n) \le \lceil 6n/19 \rceil$ via $G_{19}$)
     4. `RhombusImpossibility.lean` (projection lemma excluding $R_7, R_{10}, R_{13}, R_{16}$)
     5. `PachToth.lean` (DeepMind's exact `pach_toth` via $k=16$ constructible $\cos(\pi/8)$, 1-D IVT, single-midpoint Lipschitz bound, and $C_{16}$ rotational symmetry + bounding-ball reduction from 32,640 to 376 local pairs)
     6. `Lower5_19_Cert.lean` (compact kernel-pure `decide` replay of all 912 leaves, zero `native_decide`)
     7. `Lower5_19_Analytic.lean` (core Euclidean analytic lemmas in Mathlib: Lemma 2.1, Directed Lemma 2.4', Lemma 3.1, Lemma 3.3 `Re-sep`, Lemma 3.4 D1 all 3 parts; Lemma 3.2 as stretch).
3. **Axis 3 (Post-`5/19` Horizon):**
   - Confirmed `5/19` is an exact mathematical zero-slack barrier of the $k = 5$ expansion regime ($|N(S)| \ge 3|S|$ holds iff $c \le k/(4k-1)$: $9/35 \to 8/31 \to 7/27 \to 6/23 \to 5/19$), and 12 rigid $h=3$ leaves hit $5/19$ identically ($5 \cdot 14 = 14 \cdot 5$). Lock in and formalize `5/19` completely rather than chasing `4/15` blindly.

---

## 2. Key Algebraic Pushbacks & Refinements (Round 2 — Converged)

1. **Directed Half-Plane Lemma 2.4' (Exact Factor of `8` Verified):**
   $$|x - y|^2 = 3 - 2(\cos\alpha_u + \cos\alpha_v) + 2\cos(\alpha_u + \alpha_v) = 1 - 8\cos\frac{\alpha_u+\alpha_v}{2}\sin\frac{\alpha_u}{2}\sin\frac{\alpha_v}{2}.$$
   For $\alpha_u, \alpha_v \in [\pi/3, 5\pi/3]$, if either $\ge \pi$ then $\alpha_u + \alpha_v \ge 4\pi/3 > \pi$; if both in $[\pi/3, \pi)$, then $|x-y| \ge 1 \implies \alpha_u + \alpha_v \ge \pi$ and strict $|x-y| > 1 \implies \alpha_u + \alpha_v > \pi$. Eliminates `G5-1` and simple-quadrilateral crossing checks simultaneously.
2. **Lemma 2.7 & 2.8 Cleaner Chord Exclusion ($2 + 2 + 1 = 5 < 6$):**
   Every chord between selected vertices of $S$ (outside the adjacent $v$-flanking pairs handled directly by $\sqrt{3}$ / nontriangularity of $u_j u_{j+1}$) closes a simple cycle $Q$ whose internal boundary vertices contain at most one degree-3 vertex ($v$ or $u_j$), giving $\sum_{z \in Q}(4 - \deg_H z) \le 2 + 2 + 1 = 5 < 6$, contradicting Lemma 2.5 directly.
3. **Lemma 3.8 `(3.4)` Chord-Alternation Proof of Ray Order Around $p_{i+1}$:**
   $\beta, \varepsilon < \pi$ gives $0 < a, b \le \pi/3 < \alpha = \pi/3 + \tau_{i+1}$ and $|p_{i+1} - s_i|, |p_{i+1} - r_{i+1}| < 2$, so $p_{i+1}, s_i, r_{i+1}$ cannot be collinear on a ray ($1 + 1 = 2$ contradiction, proving $X \ne Y$), and $a + b > \alpha$ forces chords $Y r_{i+1}$ and $X s_i$ to alternate on convex $q_i q_{i+1} r_{i+1} s_i$ and cross inside $\mathcal{H}^+$, contradicting uniqueness of ray intersection at $p_{i+1}$.

---

## 3. Converged Execution Contract

1. **Cycle 6A-bis (`H1B`):**
   - Fix `G5-1..G5-8` across `docs/PROOF_5_19.md`, `certify_5_19_intervals.py`, `verify_cert_5_19_standalone.py`, and `probe_5_1a_prove_5_19.py` (keeping frozen `cert_5_19.json` `sha256 c0261dbe...3242` bit-for-bit valid).
   - Write self-contained **Appendix A** in `docs/PROOF_5_19.md` closing `G5-10`, plus an explicit **Appendix B / Provenance Table** mapping every verifier rule to its proved theorem/cert.
   - Run **Gate 5b Final Opus `xhigh` Audit** over `G5-1..G5-8` + Appendix A $\to$ clean git commit & tag (`G5-9`).
2. **Cycle 6B (`Erdos1066/`):**
   - Build & `lake build`-verify all 7 kernel-pure `sorry`-free Lean 4 modules $\to$ **Gate 6 Opus Lean Audit**.
