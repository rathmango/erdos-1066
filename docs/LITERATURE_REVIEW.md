# Deep Research Report — Erdős Problem #1066 (Primary-Source Literature Synthesis)

**Top-Line Summary:** As of 29 November 2026, Erdős Problem #1066 remains open with peer-reviewed bounds $\frac{8}{31}n \approx 0.2581n \le g(n) \le \lceil \frac{5}{16}n \rceil = 0.3125n$, re-confirmed in [Dumitrescu & Lángi (Nov 2026)](https://arxiv.org/abs/2610.24803); unverified July 2026 forum notes claim lower bounds $7/27$ and $6/23$ using Swanepoel's minimal-counterexample peeling paradigm, while no construction has beaten Pach & Tóth's 1996 upper bound of $5/16$. Direct vector analysis of [Pach & Tóth (1996)](http://www.cs.bme.hu/~geza/coin.pdf) reveals that the $5/16$ record is not a standalone 16-vertex graph with $\alpha=5$, but a flexible 16-vertex block $B_1$ (2 continuous hinge degrees of freedom) whose transfer matrix enforces a "6 forces 4" averaging invariant across chains and closed rings.

---

## 1. Live Landscape & Published Bounds (Verified 2026-11-29)

| Source / Author | Year | Bound on $g(n)$ (or $g_d(n)$) | Decimal | Verification Status | Primary Source |
| :--- | :---: | :--- | :---: | :--- | :--- |
| Pollack / Pach | 1985 | $g(n) \ge \lceil n/4 \rceil$ | $0.25000$ | Peer-reviewed (3-degeneracy / 4CT) | [DOI:10.1016/0097-3165(85)90106-2](https://doi.org/10.1016/0097-3165(85)90106-2) |
| Csizmadia | 1998 | $g(n) \ge \lceil 9n/35 \rceil$ | $0.25714$ | Peer-reviewed (full PDF verified) | [DCG 20 (1998)](https://link.springer.com/content/pdf/10.1007/PL00009381.pdf) |
| Swanepoel | 2002 | $g(n) \ge \lceil 8n/31 \rceil$ | $0.25806$ | Peer-reviewed (full PDF verified) | [DCG 28 (2002)](https://link.springer.com/content/pdf/10.1007/s00454-002-2897-y.pdf) |
| Tom de Groot (`Tomodovodoo`) | Jul 2026 | $g(n) \ge \lceil 7n/27 \rceil$ | $0.25926$ | **Unverified** GitHub preprint | [penny_7_27.pdf](https://github.com/Tomodovodoo/Erdosproblems/blob/main/1066/In_works/penny_7_27.pdf) |
| Tom de Groot (`Tomodovodoo`) | Jul 2026 | $g(n) \ge \lceil 6n/23 \rceil$ | $0.26087$ | **Unverified** GitHub preprint | [penny_6_23.pdf](https://github.com/Tomodovodoo/Erdosproblems/blob/main/1066/In_works/penny_6_23.pdf) |
| **Pach & Tóth** | **1996** | **$g(n) \le \lceil 5n/16 \rceil$** (large $n$) | **$0.31250$** | **Peer-reviewed (full PDF verified)** | [Geombinatorics 6 (1996)](http://www.cs.bme.hu/~geza/coin.pdf) |
| Chung–Graham / Pach | 1985–95 | $g(n) \le \lceil 6n/19 \rceil$ | $0.31579$ | Peer-reviewed (Fig. 1 of PaTo96) | [Pach & Tóth (1996)](https://www.renyi.hu/~pach/publications/coincikk.pdf) |
| Ismailescu, Lee, Lee ($d$-dim) | Nov 2026 | $g_d(n) \le \frac{n}{2d} + O(1)$ ($d=q^2-q+1$) | $0.5/d$ | arXiv preprint (Nov 18, 2026) | [arXiv:2611.23767](https://arxiv.org/abs/2611.23767) |

- **Live trackers (verified 2026-11-29):** [erdosproblems.com/1066](https://www.erdosproblems.com/1066) still displays $\frac{8}{31}n \le g(n) \le \frac{5}{16}n$; [erdosproblems.ai/problems/1066](https://erdosproblems.ai/problems/1066) lists **Open** with 0 proof claims; DeepMind [`FormalConjectures/ErdosProblems/1066.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1066.lean) (`v4.33.1`) marks `erdos_1066` and `higher_dim` as `research open` and leaves `pollack`, `swanepoel`, and `pach_toth` as `sorry`.
- **Recent survey confirmation:** [Dumitrescu & Lángi (23 Nov 2026, arXiv:2610.24803v2)](https://arxiv.org/abs/2610.24803) explicitly cite $8n/31 \le g(n) \le 5n/16$ as the current record and conjecture $g(n) = 5n/16 - O(1)$ (Conjecture 18).

---

## 2. Upper-Bound Constructions (Exact Geometry & Mechanisms)

### 2.1 Chung–Graham / Pach $6/19$ Construction (19 Vertices)
Extracted directly from Figure 1 of [Pach & Tóth (1996)](http://www.cs.bme.hu/~geza/coin.pdf) (p. 2):
- **Structure:** 13 triangular-lattice base vertices forming a U-shaped strip, closed at the top by a unit edge $p q$ and two tilted unit $60^\circ$ rhombi (each of long diagonal $\sqrt{3}$), yielding an exact algebraic realization in $\mathbb{Q}(\sqrt{2}, \sqrt{3})$.
- **Proof of $\alpha(G_{19}) \le 6$:** Since $pq \in E$, any independent set $S$ omits at least one of $p, q$ (WLOG $q \notin S$). The remaining 18 vertices decompose into **6 pairwise vertex-disjoint equilateral triangles**, forcing $|S| \le 6$.
- *(Exact coordinates, 34 vs. 31 unit-distance edges, minimum non-edge distance $2-\sqrt{2/3} \approx 1.1835$, and exact $\alpha = 6$ queued for independent Opus 5.5 symbolic/OR-Tools audit.)*

### 2.2 Pach & Tóth (1996) $5/16$ Construction (16-Vertex Flexible Block $B_1$)
Extracted directly from Figure 2 of [Pach & Tóth (1996)](http://www.cs.bme.hu/~geza/coin.pdf) (pp. 2–3):
- **Core correction:** $B_1$ is **not** a standalone 16-vertex graph with $\alpha = 5$; it is a **16-vertex, 30-edge block** (26 internal edges + 4 interface edges from the previous block's output pair $\{q_{i-1}, p_{i-1}\}$ at distance $4$) that has $\alpha(B_1) = 6$:
  1. **Rigid spine core (7 vertices in $B_1$):** 3 spine vertices $s_1=(0,1), r_1=(0,2), s_3=(0,3)$ and 4 second-column vertices $c_1, c_2, c_3, c_4$ at $x = \sqrt{3}/2, y \in \{1/2, 3/2, 5/2, 7/2\}$.
  2. **Top 1-rhombus arm (3 new vertices):** Hinged at $c_4$ (angle $\alpha$), ending at $p_1$.
  3. **Bottom 2-rhombus articulated arm (6 new vertices):** Two hinged unit $60^\circ$ rhombi from $c_1$ through knee $w_1$ to $q_1$ (angles $\beta_1, \beta_2$).
  4. **Interface constraint:** $\|p_1 - q_1\| = 4$, leaving **2 continuous degrees of freedom**.
- **Chaining & closure:** Successive congruent copies $B_{i+1}$ attach onto $q_i p_i$ with either the **same** orientation (accumulating turn $+\theta$) or **opposite** orientation (canceling turn: $+\theta - \theta = 0$, as in $B_1, B_2, B_3$ of Fig. 2). Combining orientations and slight continuous hinge flex produces closed rings $C_k$ of $16k$ vertices for sufficiently large $k$.
- **Exact "6 forces 4" proof:**
  - $B_i$ splits into $\{r_i\}$ plus 5 disjoint triangles $\implies |S \cap B_i| \le 6$.
  - Achieving $|S \cap B_i| = 6$ uniquely forces $r_i, c_1, c_4, w_i, p_i, q_i \in S$.
  - Under either orientation of $B_{i+1}$, $p_i, q_i \in S$ eliminate $a, b$ (spine) and $c_1, c_4$ (second column) of $B_{i+1}$, leaving 12 vertices covered by **4 disjoint triangles** ($\{r, c_2, c_3\}$ plus 3 arm triangles) $\implies |S \cap B_{i+1}| \le 4$.
  - Cyclic pairing around $C_k$ yields $\alpha(C_k) \le 5k = \frac{5}{16}|V(C_k)|$. *(For $n = 16k + n'$ with $0 \le n' < 16$, leftover vertices form disjoint triangles/edge giving $\lceil n'/3 \rceil = \lceil 5n'/16 \rceil$.)*
- *(Exact $4 \times 4$ max-plus transfer matrix, valid turning angle interval $\theta$, finite closed-ring threshold $k$, and straight alternating-strip algebraic realization queued for independent Opus 5.5 audit.)*

---

## 3. Lower-Bound Proofs, Structural Bottlenecks, & 2026 Forum Claims

### 3.1 Csizmadia (1998) $9/35$ and Swanepoel (2002) $8/31$
- **Shared paradigm (NOT discharging, NOT LP, NOT 4CT):** Minimal counterexample to $\alpha(G) \ge \frac{m}{4m-1} n$ forces small-set expansion $|N(S)| \ge 3|S|$ for every independent set $S$ with $|S| \le m$, $\delta(G) \ge 3$, and 2-connectivity ([Swanepoel 2002](https://link.springer.com/content/pdf/10.1007/s00454-002-2897-y.pdf), Lemmas 1–3).
- **Boundary curvature & broken lattice:** Outer-face turn-angle accounting forces a flat (nonconcave, $\sum \tau_j < \pi/3$) degree-4 boundary arc of length $2m - 3$ anchored by a degree-3 vertex. Second-layer degree constraints (`Lemma 8`) force local triangular-lattice structure up to "breaks" ($s_i \ne r_{i+1}$).
- **Exact $8/31$ bottleneck:** `Lemma 9` forbids 3 consecutive unbroken indices starting at $a \le 2m - 11$, while `Lemma 10` proves at most 1 break in $\{1, \dots, 2m-6\}$ in $\mathbb{R}^2$.
  - At $m = 8$ ($8/31$), deleting 1 break from $\{1,\dots,7\}$ always leaves 3 consecutive unbroken indices ($a \le 4 < 6$), giving a contradiction.
  - At $m = 7$ ($7/27$), a single break at $i^* = 3$ splits $\{1,\dots,5\}$ into $\{1,2\}$ and $\{4,5\}$ — missing the contradiction by 1 vertex.
- **Structural ceiling of the paradigm:** Any proof built solely on $|N(S)| \ge 3|S|$ for $|S| \le m$ stays inside $c = \frac{m}{4m-1} = \frac{1}{4} + \frac{1}{4(4m-1)}$. Closing the gap to $5/16 = 0.3125$ requires average neighborhood expansion below $\frac{11}{5} = 2.2$, fundamentally outside the $3|S| - 1$ peeling regime.

### 3.2 Unverified July 2026 Forum Notes (`Tomodovodoo` / Tom de Groot)
Verified directly from [forum thread #1066](https://www.erdosproblems.com/forum/thread/1066) and linked GitHub PDFs:
- [penny_7_27.pdf](https://github.com/Tomodovodoo/Erdosproblems/blob/main/1066/In_works/penny_7_27.pdf) (15 pp., Jul 10, 2026) and [penny_6_23.pdf](https://github.com/Tomodovodoo/Erdosproblems/blob/main/1066/In_works/penny_6_23.pdf) (14 pp., Jul 12, 2026) push Swanepoel's minimal-counterexample method to $m=7$ ($7|N(S)| \le 20|S|$) and $m=6$ ($6|N(S)| \le 17|S|$), with the $6/23$ note exploiting equality $|N(S)|=18$ for $|S|=6$ to force extra lattice layers and an $(11, \le 31)$ certificate.
- **No LP solver, exhaustive computer certificate, or completed Lean proof** appears in these PDFs (comment #6507 mentions an unfinished 200k-line Lean attempt on older bounds).
- Comment #7461 explicitly notes that expecting $\lim g(n)/n = 5/16$ is a **personal conjecture** without computational or structural proof, and expresses doubt that the $m/(4m-1)$ boundary-peeling methodology can reach the true limit.

---

## 4. Structural Constraints & Computational Complexity of Penny Graphs

- **Triangles are mandatory for $< 1/3$:** [Eppstein (2018, arXiv:1708.05152)](https://arxiv.org/abs/1708.05152) proved every triangle-free penny graph is 2-degenerate and 3-choosable, hence $\alpha(G) \ge \lceil n/3 \rceil > 5n/16$. Any construction beating $1/3$ (let alone $5/16$) must be triangle-rich, yet cannot be a rigid triangular-lattice patch (which is 3-colorable, $\alpha \ge n/3$). Thus **non-lattice geometric defects/hinges joining dense triangular-lattice motifs** are structurally forced!
- **Realizability & rigidity hardness:** [Lubiw & Schaefer (2025/2026, arXiv:2508.10136)](https://arxiv.org/abs/2508.10136) proved penny-graph recognition is **$\exists\mathbb{R}$-complete** (even with a fixed planar embedding) and rigidity testing is **$\forall\mathbb{R}$-complete**, meaning valid realizations can require high-degree algebraic coordinates.
- **MIS hardness:** [Cerioli et al. (2011)](https://www.numdam.org/item/ITA_2011__45_3_331_0.pdf) proved MIS and Minimum Clique Partition are NP-complete on penny graphs (though planar PTAS exists).
- **Small-$n$ census & related edge density:** [OEIS A085632](https://oeis.org/A085632) enumerates connected penny graphs only through $n=8$ (`1, 1, 2, 5, 13, 46, 162, 715`). The **minimum 4-chromatic penny graph** has **$n = 11$ vertices and $19$ edges** ($G_{11}$: two 4-triangle fans $F_4$ hinged at one shared vertex and closed by a unit edge, realizing a Moser-spindle-style $(\sqrt{3},\sqrt{3},1)$ triangle with the fans flipped outward; attributed to Flo Pfender 2012, minimality argued by Paul Wollan, and photographed/popularized by David Eppstein in Aug 2017 via [Wikimedia Commons `File:Penny_graph.jpg`](https://commons.wikimedia.org/wiki/File:Penny_graph.jpg); $\alpha(G_{11}) = 4$, ratio $4/11 \approx 0.3636 > 1/3$). Related recent work includes [Sagdeev (2025, arXiv:2402.09131)](https://arxiv.org/abs/2402.09131) ($43n/18$ max edges for general-position penny graphs via discharging) and [Karabegov & Khovanova (Feb 2026, arXiv:2602.01287)](https://arxiv.org/abs/2602.01287) (minimal 3-regular penny graph has 16 vertices).
- **Higher-dimensional variant $g_d(n)$:** Still open whether $g_d(n) = \Omega(n/d)$; degeneracy fails because [Alon (1997)](https://doi.org/10.1016/S0012-365X(97)00071-X) showed $\delta(\mathbb{E}^d) \ge 2^{\sqrt{d/2}}$, while [Ismailescu, Lee, & Lee (Nov 2026, arXiv:2611.23767)](https://arxiv.org/abs/2611.23767) just proved $\chi_m(\mathbb{E}^d) \ge 2d$ and $g_d(n) \le \frac{n}{2d} + O(1)$ for $d = q^2 - q + 1$.

---

## 5. Unresolved Gaps & Pending Audits

1. **Pending independent Opus 5.5 numerical/symbolic audit:** All extracted coordinates, minimum non-edge distances, $4 \times 4$ transfer matrix entries, finite closed-ring $C_k$ realizability ($k=16\dots 20$), straight alternating-strip realizability, and key fractions/inequalities from Tracks A–C are awaiting independent verification by the Opus 5.5 verifier session (`ctx_b571d28e1657`).
2. **Paywalled/inaccessible sources:** Pollack (1985) 1-page PDF, Brass–Moser–Pach (2005) p. 228 prose, Alon (1997) full text, and the 7 login-gated ChatGPT share links in forum comment #6507 were not read directly.
3. **Unpublished small-$n$ extremal values:** No published exact table of $g(n)$ for small $n$ (e.g., $9 \le n \le 32$, or whether any $< 19$-vertex penny graph breaks $1/3$) was found.
4. **Unverified 2026 lower-bound PDFs:** Neither `penny_7_27.pdf` nor `penny_6_23.pdf` has undergone independent mathematical or formal verification.
