# Cycle 1 Abduction Debate & Converged Research Plan — Erdős Problem #1066

- **Date:** 2026-11-30
- **Orchestration Run ID:** `run_17fd6cbbc1d7`
- **Participants:**
  - **Lead Researcher (Coordinator):** Gemini 4 Neon (XHigh)
  - **Abduction Debate Partner:** Carbon High (`gemini-4-carbon`, `high`, persistent kept-open session: initial `ctx_c6a45ef6537b`, Round 1 `ctx_938ce3f04015`, Round 2 `ctx_559a5096dd6e`)
  - **Independent Data/Numerical Verifier (Audited Input):** Opus 5.5 (`claude-opus-5-5`, `high`, `ctx_27f4d1b4f0c6`) — audit logged in [`docs/verifications/CYCLE1_OPUS_AUDIT.md`](../verifications/CYCLE1_OPUS_AUDIT.md)
- **Debate Language:** English (strictly per `AGENTS.md` Rule 3)
- **Protocol Compliance:** Conducted strictly **after** Opus 5.5 completed Cycle 1 Audit and strictly **before** selecting working hypotheses or designing the `experiments/` Pach–Tóth `5/16` Python/OR-Tools codebase. All newly derived Round 1/2 combinatorial claims are explicitly marked **`[UNVERIFIED — QUEUED FOR OPUS 5.5 AUDIT]`** per `AGENTS.md` Rule 2.

---

## 1. Audited Starting Evidence (Opus 5.5 Ground Truth)

All quantitative inputs entering the debate came from [`docs/verifications/CYCLE1_OPUS_AUDIT.md`](../verifications/CYCLE1_OPUS_AUDIT.md):
1. **Bounds & Arithmetic (PASS):**
   - Peer-reviewed bounds $\frac{8}{31} n \approx 0.25806n \le g(n) \le \lceil \frac{5}{16} n \rceil = 0.31250n$ (gap $\frac{27}{496} \approx 0.05444$).
   - $\lceil n'/3 \rceil = \lceil 5n'/16 \rceil$ holds for all $n' \in \{0, \dots, 15\}$ (no counterexample).
   - Swanepoel (2002) `Lemma 9/10` exact break-at-$i=3$ obstruction blocks $m=7$ ($7/27$) by 1 index ($a = 4 = 2m-10$).
   - Tom de Groot's Jul 2026 `7/27` and `6/23` arithmetic/set-count certificates (including $(11, 31)$) pass arithmetically; geometric lemmas remain **unaudited**.
2. **$G_{19}$ (`6/19`, PASS + New Fact):**
   - Exact in $\mathbb{Q}(\sqrt{2},\sqrt{3})$: 0 pairs $<1$, **34** exact unit edges (Fig. 1 draws 31, omitting 3 real contacts), minimum non-edge distance $2 - \sqrt{2/3} \approx 1.18350$ at $(L_{\text{in}}, R_{\text{in}})$, $\alpha = 6$, and **$\chi(G_{19}) = 4$** (both 34-edge and 31-edge graphs are non-3-colorable).
3. **Pach–Tóth 16-Vertex Block $B_1$ (`5/16`, PASS with Corrections):**
   - Exact transfer matrix identity: $T_{\text{same}} = T_{\text{opp}} = \begin{pmatrix}5&5&5&6\\5&5&5&5\\5&5&5&5\\4&4&4&4\end{pmatrix}$, max cycle mean $\lambda = 5$; $\alpha(C_k) = 5k$ for all $k=1..10$ and all $2^k$ orientation words (no small-$k$ exception); $\alpha(O_k) = 5k+1$.
   - Alternating straight strip is automatically a pure translation (glide-reflection squared), optimal clearance $1.05047$, and admits an **exact algebraic realization in degree-4 field $\mathbb{Q}(\sqrt{3})(\sqrt{\Delta})$** (min non-edge $1.03420$, 64-vertex 4-block strip has exact 116 edges, CP-SAT $\alpha = 21$; no all-$\mathbb{Q}(\sqrt{3})$ strip found up to height 60).
   - Pure same-orientation congruent closed rings $C_k$ are valid **only for $k \in \{16, 17, 18, 19, 20\}$** (admissible turning angle $\phi \in [17.596^\circ, 23.521^\circ]$; smallest $k=16$ margin $1.01709$, best $k=18$ margin $1.04692$). Disjoint unions of $k \in \{16..20\}$ cover all $K \ge 64$, giving $g(n) \le \lceil 5n/16 \rceil$ for all $n \ge 1024$.

---

## 2. Key Structural Insights Emerged During Rounds 1 & 2

1. **Universal Fractional Floor ($\alpha^*(G) \ge n/3$):**
   Every penny graph is $K_4$-free ($\omega \le 3$), so $x_v \equiv 1/3$ is feasible for the clique-LP relaxation on every penny graph. Hence **100% of any drop below $n/3$ is integrality-driven** (odd-parity / non-3-colorable holonomy obstructions).
2. **Exact $\mathbb{Z}_3$ Color-Holonomy Defect Bound ($\operatorname{vd}_3$):**
   Defining $\operatorname{vd}_3(G) := \min\{|D| : \chi(G-D) \le 3\}$ and $\rho_3(G) := \operatorname{vd}_3(G)/n$, every graph satisfies
   $$\frac{\alpha(G)}{n} \ge \frac{1 - \rho_3(G)}{3}.$$
   - Rigid $A_2$-patches are uniquely 3-colorable ($A_2/\sqrt{3}A_2 \cong \mathbb{Z}_3$); hinged $60^\circ$ rhombi teleport color ($c(w) = c(x)$) continuously across arbitrary angles.
   - Any penny graph beating $5/16$ **must** achieve $\rho_3(G) > 1/16$ (with near-equicardinal color classes in $G - D$).
   - Specific $\operatorname{vd}_3$ values derived for $G_{19}$ ($\operatorname{vd}_3 = 1$), $C_k(B_{16})$ ($k \ge 2 \implies \operatorname{vd}_3 = k$; $k=1 \implies \operatorname{vd}_3 = 2$), and $\chi(O_2)=4$ are tagged **`[UNVERIFIED — QUEUED FOR OPUS 5.5 AUDIT]`**.
3. **Anatomy of Pach–Tóth $B_{16}$ — "Frustrated $4/13$ + 3-Vertex Euclidean Knee Tax":**
   - Contracting the second bottom rhombus of $B_{16}$ yields a 13-vertex combinatorial inverter $B_{13}$ whose predicted transfer matrix $T^{(13)}$ has $\lambda = 4 \implies 4/13 \approx 0.30769 < 5/16$ **`[UNVERIFIED — QUEUED FOR OPUS 5.5 AUDIT]`**.
   - $B_{13}$ fails geometrically on a straight spine because the $90^\circ$ clearance conditions ($\angle c_4 p_1 q_1 \ge 90^\circ$, $\angle c_1 q_1 p_1 \ge 90^\circ$) force $\|c_4 - c_1\| \ge \|p_1 - q_1\|$, contradicting $3 < 4$. Adding a single 3-vertex knee rhombus fixes this with only 3–5% Euclidean slack, shifting $\frac{4}{13} \to \frac{4+1}{13+3} = \frac{5}{16}$ while keeping $B_{16} - p_1$ equicardinal $(5,5,5)$ (unlike $L=3$ block $B_{14}$, whose $(4,4,5)$ imbalance degrades to predicted $9/28 \approx 0.32143$ **`[UNVERIFIED — QUEUED FOR OPUS 5.5 AUDIT]`**).
4. **Lossless Canonical Penny-Graph Decomposition (Refined via Round 2 Counter-Pushback):**
   Naive "polyiamonds + $K_2$ bridges" misses 4-critical penny graphs containing **degree-$\ge 3$ non-triangle "Y-stopper" vertices**. The **100% lossless** canonical decomposition of every penny graph $G = (V, E)$ is:
   - Edge-maximal triangle-connected **$A_2$-polyiamonds** $P_1, \dots, P_r$ (3 continuous DoFs $(x_a, y_a, \theta_a)$ each),
   - **Singleton non-triangle vertices ("free pennies")** $U = V \setminus \bigcup_a V(P_a)$ (2 continuous DoFs each; $\deg \ge 3$ in 4-critical cores), and
   - **Triangle-free bridge edges** $E_{\text{tf}} = E \setminus \bigcup_a E(P_a)$ (allowing stars, $C_4$, $C_5$ through $U$).
5. **Sharp Proper-Subset Deletion Ceiling Prediction (`Probe 4a`):**
   On $C_{16}(B_{16})$ ($256$ vertices), proper-subset deletion ratio $\mu^*(G) := \max_{\emptyset \ne S,\; S \cup N(S) \subsetneq V} \frac{|S|}{|S \cup N(S)|}$ is predicted to satisfy $\mu^*(C_{16}(B_{16})) \le \frac{76}{246} \approx 0.30894 < \frac{5}{16}$ **`[UNVERIFIED — QUEUED FOR OPUS 5.5 AUDIT]`**. If confirmed by Opus 5.5, this proves mathematically that **no single proper-subset deletion lemma** (Swanepoel/de Groot paradigm) can ever reach $c = 5/16$.

---

## 3. Converged Portfolio of Competing Hypotheses (Held Open — No Premature Lock-In)

| ID | Working Hypothesis | Predicted $\lim g(n)/n$ | Core Explanatory Mechanism | Explicit Falsification / Survival Criterion |
| :--- | :--- | :---: | :--- | :--- |
| **H1** | **Knee-Tax Bypass / Shared-Core Coupling** | $[0.295,\; 0.311)$ *(strictly $< 5/16$)* | Amortizing 3 core/knee vertices across 2 defects in **2D bilateral shared-spine / shared-knee brick-wall blocks** ($m=29 \implies 9/29 \approx 0.31034$) or asymmetric bent-$A_2$-polyiamond blocks beats $5/16$. *(Passive lateral kissing of unmodified $B_{16}$ strips is predicted to phase-dodge via internal rhombus choices $t_1 \leftrightarrow t_2, v_1 \leftrightarrow v_2$ unless spines merge.)* | Falsified if Probes 2 & 3 find no realizable $d_{\min} \ge 1$ construction with $\alpha/n < 5/16$ across lateral kissing, all $<100$ $m=13$ polyiamonds, and $m \in \{26..31\}$ 2D shared-core wallpaper blocks. |
| **H2** | **Exact $5/16$ Optimality (Irreducible $\mathbb{Z}_3$ Dislocation Core)** | $5/16 = 0.31250$ *(Dumitrescu–Lángi Conj. 18)* | In flat $\mathbb{R}^2$ ($W_5$-free), every non-3-colorable hard-disk dislocation requires $\ge 16$ amortized disks; phase slack defeats sparse lateral edges; lower bounds stalled at $\sim 0.26$ because local proper-subset peeling ($\mu^*(C_{16}) < 5/16$) ignores global $A_2$-patch 3-colorability. | Falsified immediately by **any** verified penny family with asymptotic $\alpha/n < 5/16$; strengthened if $n_{\min}(\chi=4) \ge 16$ and Probes 2–3 hit clean geometric collision walls. |
| **H3** | **2D Higher-Valence Frustrated Linkage / $\exists\mathbb{R}$ Limit** | $(0.285,\; 0.310)$ | 3-regular (hexagonal $120^\circ$ Y-hub) or 4-regular 2D networks of $A_2$-islands achieve $1.5\times$–$2\times$ clashing interfaces per hub at rigid high-degree algebraic realizations. | Tested directly against $120^\circ$ hub-crowding geometry in Probe 3. |
| **H4** | **Lower-Regime Gap (Boundary-Foam / Lower-Bound Stress Test)** | $[0.265,\; 0.290)$ | Bulk $A_2$ interiors dilute $\alpha/n$ toward $1/3$, collapsing upper-bound constructions toward zero-interior dislocation foams (merging with H3), while lower bounds remain open to patch-holonomy discharging above $0.29$. | Remains open on the lower-bound side until a non-peeling lower bound passes $0.29$. |

---

## 4. Converged Architectural Decision & Execution Roadmap

Both debaters rejected:
- **Arch 1 (Minimal Lean-Bridge First):** Rejected due to the **Obsolete-Theorem Formalization Trap** (spending weeks certifying $51{,}040$ cyclotomic pairs for $k \in \{16..20\}$ rings before Probes 1–3 test whether $5/16$ is even optimal or whether a cleaner stadium closure exists).
- **Arch 2 (Pure Discovery Framework Upfront):** Rejected due to **Framework Vaporware** and **asymmetric confirmation bias against H2** (discarding dual/collision obstructions if $5/16$ is tight).
- **Arch 3 (Upfront Kitchen-Sink Monolith):** Rejected due to **scope creep** stalling Opus audit velocity.

### Selected Architecture: Two-Stage Gated Micro-Core (`Cycle 2: Layer 0` $\to$ `Cycle 3: Layer 1 Probes`)

#### **Cycle 2 — `Layer 0` Verified Reproduction Micro-Core + `Probe 4a` (`experiments/`)**
1. **Packaging (`experiments/pyproject.toml`):** Add explicit `mpmath>=1.3`, `[build-system]` (`hatchling`), and `[tool.pytest.ini_options]` for clean `src/erdos1066/` imports under `uv run pytest`.
2. **Five Compact, 100% Audited Core Modules (`experiments/src/erdos1066/`):**
   - `fields.py`: Exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ and quadratic-extension $\mathbb{Q}(\sqrt{3})(\sqrt{\Delta})$ arithmetic + `mpmath.iv` interval sign certification.
   - `geometry.py`: Exact & high-precision `verify_penny_graph` ($d < 1$ violation detection, unit-edge extraction, $d_{\min,\text{non-edge}}$ witness, zero-accidental-contact verification).
   - `combinatorics.py`: OR-Tools CP-SAT exact solvers for $\alpha(G)$, $\chi(G)$, $\operatorname{vd}_3(G)$, small-set expansion profile $\min_{|S|\le m} |N(S)|/|S|$ & proper-subset deletion ceiling $\mu^*(G)$, clique + odd-cycle LP relaxation (`scipy.optimize.linprog`), and general $p$-port max-plus transfer matrix + Karp's exact maximum cycle mean $\lambda(T)$.
   - `constructions/g19.py`: Exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ Chung–Graham/Pach $G_{19}$ (34-edge & 31-edge).
   - `constructions/pach_toth.py`: Parameterized $B_{16}$ block, arbitrary orientation-word chains/rings ($O_k, C_k$), exact $\mathbb{Q}(\sqrt{3},\sqrt{\Delta})$ alternating straight strip, 40-digit $k \in \{16..20\}$ congruent closed rings, plus combinatorial models of $B_{13}$ and $B_{14}$.
3. **Deterministic Test Suite + `Probe 4a` Fast Diagnostics (`experiments/tests/` & `experiments/scripts/probe_4a.py`):**
   - Reproduce every Cycle 1 audited benchmark (`G19`, `B16` strip/rings, $T_{\text{same}}=T_{\text{opp}}$).
   - Compute & verify all Round 1/2 predictions: $T^{(13)}$ ($4/13$), $T^{(14)}$ ($9/28$), $\operatorname{vd}_3(G_{19})$, $\operatorname{vd}_3(C_{1..6}(B_{16}))$, $\chi(O_2)$, $\mu^*(C_{16}(B_{16})) < 5/16$, small-set expansion profile, and CG rank-1 LP gap.
4. **Gate 1 (Mandatory Opus 5.5 Independent Audit):** Opus 5.5 (`ctx_27f4d1b4f0c6`) independently reviews and verifies `Layer 0` code, `pytest` results, and `Probe 4a` numbers before Cycle 3 begins.

#### **Cycle 3 — `Layer 1` Discriminating Probes (`realizer.py` + Ordered Probes `2 -> 3 -> 1`)**
1. **Build `realizer.py`:** Lossless canonical **`A2-polyiamonds + free vertices U + triangle-free bridges`** multi-start nonlinear (`scipy.optimize`) + interval (`mpmath.iv`) penny realizer.
2. **Ordered Discriminating Probes:**
   - **Step 3.1 (`Probe 2`, <15 min):** 2D lateral strip sliding of $B_{16}$ across $(\sigma_x, \sigma_y, \alpha, \beta_1)$ + cylindrical CP-SAT / row transfer matrix (tests passive phase-dodging prediction immediately).
   - **Step 3.2 (`Probe 3`, Highest Sub-$5/16$ Survival Odds):** Combinatorial-first ($\lambda(T)/m < 5/16$) then geometric realization on:
     1. Exhaustive (<5s) scan of all $<100$ 9-vertex $A_2$-polyiamond $m=13$ ($4/13$) blocks;
     2. **2D shared-spine / shared-knee 2-defect brick-wall & wallpaper blocks** ($m = 29 \implies 9/29$, $m \in \{26..31\}$) — **Rank 1 sub-$5/16$ candidate**;
     3. **3-port $120^\circ$ hexagonal Y-hub networks** (H3) — **Rank 2 sub-$5/16$ candidate**.
   - **Step 3.3 (`Probe 1`, Small-$n$ Extremal Census, $n = 7 \dots 18$):** Determine exact $n_{\min}(\chi=4)$ and $n_{\min}(\alpha < \lceil n/3 \rceil)$ over 4-critical planar $\{K_4, W_5\}$-free graphs using the lossless polyiamond + $U$ + bridge realizer.
3. **Gate 2 (Post-Probe Abduction Debate & Explicit Pivot Rule):**
   - **Pivot U (if any probe verifies asymptotic $\alpha/n < 5/16$):** Opus 5.5 audits exact algebraic/interval certificate $\implies$ optimize the new record construction and target the **new** upper bound for Lean 4 formalization.
   - **Pivot L (if $5/16$ survives all probes & $n_{\min}(\chi=4)$ floor is established):** Reconvene Abduction Debate on the empirical geometric walls $\implies$ launch **Probe 4b** (patch-holonomy discharging lower-bound proof + adversarial geometric audit of de Groot's `7/27`, `6/23`) and **Probe 5** (stadium/mixed-word low-degree algebraic closure for clean Lean 4 formalization of `pach_toth`).
