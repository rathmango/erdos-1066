# Gate 2 Abduction Debate & Converged Cycle 4 Plan — Erdős Problem #1066

- **Date:** 2026-11-30
- **Orchestration Run ID:** `run_17fd6cbbc1d7`
- **Participants:**
  - **Lead Researcher (Coordinator):** Gemini 4 Neon (XHigh)
  - **Abduction Debate Partner:** Carbon High (`gemini-4-carbon`, `high`, Round 1 `ctx_98dce6068e09`, Round 2 `ctx_4f4af04b3cf6`)
  - **Audited Evidence:** [`CYCLE2_GATE1_OPUS_AUDIT.md`](../verifications/CYCLE2_GATE1_OPUS_AUDIT.md) (`ctx_5c0359b04f13` + Claude Code Opus patch sign-off `ctx_d1ed64466a60`), [`CYCLE3_OPUS_AUDIT.md`](../verifications/CYCLE3_OPUS_AUDIT.md) (Claude Code Opus `xhigh`, `ctx_f756ec939f0c`), and primary-source verification of Pfender (2012) / Wollan / Eppstein (2017) $G_{11}$.
- **Debate Language:** English (strictly per `AGENTS.md` Rule 3). All newly derived Round 1/2 identities and counterexamples are tagged **`[UNVERIFIED — QUEUED FOR OPUS AUDIT]`** per `AGENTS.md` Rule 2.

---

## 1. Audited Starting Evidence & Literature Correction

1. **Three Proved Obstruction Theorems (Cycle 2–3 Opus Audits):**
   - **Proper-Subset Deletion Ceiling (`CYCLE2_GATE1_OPUS_AUDIT.md`):** $\mu^*(C_k(B_{16})) = \frac{5k-1}{16k-3} < \frac{5}{16}$ for all $k \ge 1$ ($79/253$ at $k=16$), and $\alpha_{\text{clique}}^* = \alpha_{\text{all-odd-cycle}}^* = 256/3 = n/3$ on $C_{16}(B_{16})$ (every odd-cycle cut is satisfied at $x \equiv 1/3$). Thus single proper-subset deletion (Swanepoel/de Groot paradigm) cannot reach $5/16$, and rank-1 odd-cycle LP cannot break $1/3$.
   - **Rhombus-Cycle Projection Theorem (`CYCLE3_OPUS_AUDIT.md` §B.2):** The Hinge Lemma ($|\varepsilon_i| \le 60^\circ$) proves **no penny graph contains $R_7, R_{10}, R_{13}, R_{16}$ even as a subgraph** (tight sup-min for $R_{16}$ is $\delta^* = 0.926708$; $R_{19}$ realizes with margin $1.074599$).
   - **Staggered Brick-Wall Impossibility (`CYCLE3_OPUS_AUDIT.md` §D2d/e):** Both `(1,1)` (`4/13` across all 104 quotient tori) and `(1,2)` (`5/16`) staggered 2D brick-walls with inter-spine unit edge are proved geometrically impossible ($\Delta y \ge 3$ and $\ge 1.5 > 1$).
   - **Exhaustive Negatives:** Probe 2 (parallel, mirror, AND 180°-antiparallel 4-contact $B_{16}$ stackings, zero interlocked gaps) stays locked at $5/16$; Probe 3A/3A-ext (`89,100` polyiamond blocks up to $n_p \le 10$, polyiamond counts verified through $n=14$) has `0` realizable sub-$5/16$ blocks even under single/2-block non-congruent tests; Probe 3C Y-hubs stay $\ge 55/168$.
2. **Critical Literature Correction — Pfender (2012) / Wollan / Eppstein (2017) $G_{11}$:**
   - $n_{\min}(\chi=4) = \mathbf{11}$ ($11$ vertices, $19$ edges, $\alpha = 4$, two 4-triangle fans $F_4$ flipped outward on a $(\sqrt{3},\sqrt{3},1)$ Moser triangle, exact in $\mathbb{Q}(\sqrt{3},\sqrt{11})$). Our exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ 4-vertex-critical $G_{17}$ is minimal only within the 1-polyiamond + 2-rhombus + 1-edge family.
   - **Two remaining upper-bound loopholes exposed:** (i) Opus §D2c's **71 tiny 2-block mixed rings** (`3/10`, `4/13`) untested geometrically; (ii) **non-rhombus / $F_4$ fan** constructions and non-template small-$n$ graphs.

---

## 2. Key Structural Insights Emerged in Gate 2 Debate

1. **Exact $F_4$ Conservation Law (`[UNVERIFIED — QUEUED FOR OPUS AUDIT]`):**
   $$T_{F_4} = \begin{pmatrix} 2 & 2 \\ 1 & 2 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} + \mathbf{1}_{2\times 2} = T_R + \mathbf{1}_{2\times 2}.$$
   Replacing $s$ rhombi by $s$ unclamped $F_4$ fans shifts $(n, \alpha) \mapsto (n + 2s, \alpha + s)$, hence $\Delta(3\alpha - n) = +s$, **killing every 1-defect gadget** ($3\alpha - n = -1 \mapsto \ge 0$). Only two viable $F_4$ loopholes exist below $5/16$: **Loophole F4-A** (2D inter-gadget rim clamping on $\{r_1, r_2, r_3\}$) and **Loophole F4-B** (spending $F_4$ on a multi-defect $3\alpha - n \le -2$ core).
2. **Exact Reduction of Small-$n$ Extremal Values ($1 \le n \le 19$):**
   Assuming $n_{\min}(\chi=4) = 11$ (to be self-containedly verified in Step 4.0/4.1), $g(n) = \lceil n/3 \rceil$ automatically holds for all $1 \le n \le 12$, and determining $g(n)$ for ALL $1 \le n \le 19$ reduces to **just two finite questions: does a $(13, 4)$ or $(16, 5)$ penny graph exist?** Any $(13, 4)$ penny graph has a 4-vertex-critical induced core $H$ of size $n_0 \in \{11, 12, 13\}$ inside the narrow `[Kostochka–Yancey, Harborth]` edge corridor ($18..21$ at $n_0=11$, $20..24$ at $n_0=12$, $21..26$ at $n_0=13$).
3. **New $\operatorname{vd}_3(G) \le \rho n$ Lower-Bound Paradigm & Tier-1 vs. Tier-2 Stress Test:**
   - Proving $\operatorname{vd}_3(G) \le \frac{1}{5} n$ immediately yields **$g(n) \ge \lceil \frac{4}{15}n \rceil \approx 0.26667n$**, leapfrogging both Swanepoel's $8/31$ ($0.2581$) and de Groot's unverified $6/23$ ($0.2609$). (Theoretical ceiling of unmodified $\operatorname{vd}_3$ is $\frac{10}{33} \approx 0.3030$ due to $G_{11}$.)
   - **Exact $(b-1)$-Boundary Cut Reduction Lemma (`[UNVERIFIED — QUEUED FOR OPUS AUDIT]`):** Any $H$ with external boundary $B = N(H)$ ($|B|=b$) and $\chi(G[H \cup \{b^*\}]) \le 3$ (unconditional for $|H| \le 9$ and for arbitrary $A_2$-polyiamonds) forces $|H| < (\frac{1}{\rho}-1)(b-1)$ in a minimal counterexample.
   - **Mandatory `{W3, W4, W5}`-Freeness & Two Explicit Tier-1 Counterexamples (`[UNVERIFIED — QUEUED FOR OPUS AUDIT]`):** Penny graphs forbid $W_3 = K_4$, $W_4$ ($240^\circ \ne 360^\circ$), and $W_5$ ($300^\circ \ne 360^\circ$), forcing every $\deg \le 5$ vertex onto a face of length $\ge 4$. However, Carbon High constructed two 12-vertex $\{W_3, W_4, W_5\}$-free $\Delta \le 6$ planar graphs — the **4-diamond two-chord necklace $G^*_{12}$** ($\operatorname{vd}_3/n = 2/12 = 1/6 > 1/7$) and the **3-edge-deleted icosahedron $I_{12} - 3e$** — both relying on $\le 9$-vertex 4-critical subgraphs illegal in $\mathbb{R}^2$. Hence **`Probe B2-0`** must separate:
     - **Tier 1:** Planar + $\Delta \le 6$ + $\{W_3, W_4, W_5\}$-free; vs.
     - **Tier 2:** Tier 1 + every $\le 10$-vertex subgraph is 3-colorable (+ $R_{13}, R_{16}$-free).

---

## 3. Updated Hypothesis Portfolio & Converged Cycle 4 Plan (**Gated Branch D**)

- **H2 (`5/16` optimality):** Co-lead, substantially strengthened by Cycle 2–3 impossibility theorems.
- **H1 / H3 (Sub-`5/16` construction):** Narrowed to exactly 3 surviving channels (71 mixed 2-block rings, clamped-$F_4$ / multi-defect $F_4$, and standalone $(13,4)$ / multi-polyiamond cores).
- **H4 / Branch B2 (Lower-Bound Frontier):** Live leapfrog opportunity via Tier-2 $\operatorname{vd}_3(G) \le \rho n$ discharging (`4/15` or `5/18`).

### Strict Execution Sequence for Cycle 4
1. **Step 4.0 — Hygiene, Exact $G_{11}$ ($\mathbb{Q}(\sqrt{3},\sqrt{11})$), & $F_4$ Identity:**
   - Patch Cycle 3 Opus issues (`I-1`, `I-4`, `I-5`, `I-7`).
   - Add exact `QuadExtQSqrt3(delta=11)` construction of Pfender's $G_{11}$ (`constructions/g11.py`) + unit test for $T_{F_4} = T_R + \mathbf{1}_{2\times 2}$.
2. **Step 4.1 — Time-Boxed Upper-Bound Loophole Closure:**
   - **4.1a:** Exact-constraint SLSQP closure test on all **71 mixed 2-block rings** (`3/10`, `4/13`) across all 4 chirality words (congruent & independent per-block parameters).
   - **4.1b:** Self-contained $n \le 10$ verification of $n_{\min}(\chi=4)=11$, clamped-$F_4$ (`F4-A`/`F4-B`) tests, and $(13, 4)$ check across all three 4-critical core sizes $n_0 \in \{11, 12, 13\}$ (starting with $G_{11}+2$ pennies + dual planar/multi-polyiamond enumeration).
   - *Immediate Pivot U:* Any verified $d_{\min} > 1$ penny graph with $\alpha/n < 5/16$ halts downstream steps for Opus certification.
3. **Step 4.2 — Lower-Bound Diagnostic Gates (`Probe B2-0` + Automated `B1` SLSQP):**
   - **4.2a (`Probe B2-0`):** Measure $\max \operatorname{vd}_3(G)/n$ on Tier 1 (seeded with $G^*_{12}$ and $I_{12}-3e$) vs. Tier 2 ($\le 10$v 3-colorable + $\{W_3,W_4,W_5\}$-free $\Delta \le 6$ planar) + coupled $G_{11}$ foams.
   - **4.2b (`Automated B1`):** Exact-constraint SLSQP feasibility tests on de Groot's key forbidden local break-$i=3$ configurations in `penny_7_27.pdf` and `penny_6_23.pdf`.
4. **Gate 3 — Opus Independent Audit + Abduction Convergence:**
   - Claude Code Opus audits all `4.0–4.2` outputs; reconvene Abduction Debate to choose between **Pivot L-B2** (full $\operatorname{vd}_3 \le \rho n$ discharging proof), **Pivot L-B1** (boundary-peeling refinement), or **Step 4.3** (`Probe 5` stadium closure + `sorry`-free Lean 4 formalization of `pollack`, `G11/G17/G19`, and `R7..R16` impossibility).
