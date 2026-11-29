# Cycle 1 Independent Numerical & Data Verification Audit Request

Please perform an independent, adversarial mathematical & computational verification of ALL quantitative claims extracted by our Deep Research tracks before we enter our Cycle 1 Abduction Debate with Carbon High.

Communicate strictly in **English**. Do NOT modify production files in `erdos-1066/` (you may run read-only Python scripts via `cd erdos-1066/experiments && uv run python -c ...` or temporary scripts in `/tmp`).

## Items to Independently Verify

### Audit 1 — Literature Constants, Fractions & Remainder Identities
1. Verify exact decimal values and strict ordering:
   - Lower bounds: $1/4 < 9/35 < 8/31 < 7/27 < 6/23 < 5/19 < 2/7 < 1/3$
   - Upper bounds: $5/16 < 6/19 < 1/3$
   - Check the Pach–Tóth remainder claim: does $\lceil n'/3 \rceil = \lceil 5n'/16 \rceil$ hold for EVERY integer $0 \le n' \le 15$? (Check every single $n' \in \{0, \dots, 15\}$! Report any counterexamples!)
   - Check Tom de Groot's arithmetic inequalities from `erdos-1066/papers_local/penny_7_27.pdf` and `penny_6_23.pdf`:
     - Does deleting $(S, N(S))$ with $7|N(S)| \le 20|S|$ preserve $\alpha \ge \frac{7}{27} n$? (Check $\frac{|S|}{|S| + |N(S)|} \ge \frac{7}{27}$.)
     - Does $6|N(S)| \le 17|S|$ preserve $\alpha \ge \frac{6}{23} n$? Does $(|S|, |N(S)|) = (11, 31)$ satisfy $6 \cdot 31 < 17 \cdot 11$ and $\frac{11}{11+31} > \frac{6}{23}$?
     - Check Swanepoel's $m=8$ vs $m=7$ arithmetic: in `Lemma 9`, $k = \lfloor a/2 \rfloor + 6$, check $k \le m \iff a \le 2m - 11$ for $m = 8$ and $m = 7$, and verify how 1 break in $\{1, \dots, 2m-9\}$ affects 3 consecutive unbroken indices.

### Audit 2 — Chung–Graham / Pach 19-Vertex Graph $G_{19}$ (`6/19`)
Using **exact symbolic arithmetic (`sympy`)** AND **OR-Tools CP-SAT / exact brute-force MIS**, verify the proposed coordinates in $\mathbb{Q}(\sqrt{2}, \sqrt{3})$:
- 13 lattice vertices:
  - $y = -\sqrt{3}$: $(-1,-\sqrt{3}), (0,-\sqrt{3}), (1,-\sqrt{3})$
  - $y = -\sqrt{3}/2$: $(-3/2,-\sqrt{3}/2), (-1/2,-\sqrt{3}/2), (1/2,-\sqrt{3}/2), (3/2,-\sqrt{3}/2)$
  - $y = 0$: $(-2,0), (-1,0), (1,0), (2,0)$
  - $y = +\sqrt{3}/2$: $(-3/2,\sqrt{3}/2), (3/2,\sqrt{3}/2)$
- Top edge: $p = (-1/2, \sqrt{3}/2 + \sqrt{2})$, $q = (+1/2, \sqrt{3}/2 + \sqrt{2})$
- Four rhombus vertices:
  - $L_{\text{out}} = (-1 - 1/\sqrt{6},\; (\sqrt{3}+\sqrt{2})/2 + 1/(2\sqrt{3}))$
  - $L_{\text{in}}  = (-1 + 1/\sqrt{6},\; (\sqrt{3}+\sqrt{2})/2 - 1/(2\sqrt{3}))$
  - $R_{\text{out}} = (+1 + 1/\sqrt{6},\; (\sqrt{3}+\sqrt{2})/2 + 1/(2\sqrt{3}))$
  - $R_{\text{in}}  = (+1 - 1/\sqrt{6},\; (\sqrt{3}+\sqrt{2})/2 - 1/(2\sqrt{3}))$
Verify:
1. Are all $\binom{19}{2} = 171$ pairwise distances $\ge 1$ **symbolically/exactly**?
2. What is the **exact** count of unit-distance edges (`dist == 1`), and what is the **exact** minimum non-edge distance (and which pair achieves it)?
3. What is the **exact** independence number $\alpha(G_{19})$ and chromatic number $\chi(G_{19})$? (Check BOTH with all exact unit edges AND with the 31-edge subgraph drawn in Fig. 1 of `Pach-Toth-1996.pdf`.)

### Audit 3 — Pach & Tóth (1996) 16-Vertex Block $B_1$ (`5/16`)
Verify both the **combinatorial transfer matrix** and the **Euclidean realizability**:
1. **Combinatorics of $B_1$:**
   - Construct the exact 16-vertex block $B_1$ (plus interface $\{q_0, p_0\}$) with its 30 edges (26 internal + 4 interface).
   - Compute the **exact $4 \times 4$ max-plus transfer matrix** $T[u, v]$ where $u = ([q_0 \in S], [p_0 \in S]) \in \{0,1\}^2$ and $v = ([q_1 \in S], [p_1 \in S]) \in \{0,1\}^2$, for BOTH same-orientation attachment and opposite-orientation (reflected) attachment!
   - Compute the exact maximum cycle mean of $T$ (and verify $\alpha(C_k)$ for closed rings of $k=1\dots 10$ blocks, and $\alpha(O_k)$ for open chains of $k=1\dots 10$ blocks — does $\alpha(C_k) = 5k$ hold for ALL $k$, or is there an exception at $k=1$ or small $k$?).
2. **Euclidean geometry of $B_1$, alternating straight strip, and closed rings $C_k$:**
   - Parametrize $B_1$ by $(\alpha, \beta_1, \beta_2)$ with $\|p_1 - q_1\| = 4$.
   - **Check straight alternating strip** ($B_1, B_2^{\text{flip}}, B_3, B_4^{\text{flip}}, \dots$): Can two opposite-orientation blocks form a pure-translation periodic strip with ALL pairwise non-edge distances strictly $> 1$ (including inter-block distances between $B_1, B_2, B_3$)? Find a clean concrete parameter choice (and check whether an **exact algebraic** choice exists in a simple radical field — which would be huge for Lean 4 formalization of `erdos_1066.variants.pach_toth`!) and compute the exact minimum non-edge distance across a 4-block strip ($64$ vertices) and exact $\alpha$ via OR-Tools!
   - **Check pure same-orientation closed rings $C_k$**: Verify for which small $k$ (e.g., $k \in \{14, \dots, 22\}$) a $k$-fold rotationally symmetric closed ring of congruent blocks $B_1$ is geometrically valid with ALL $\binom{16k}{2}$ pairwise distances $\ge 1$, exact $30k$ unit edges (no accidental extra edges or collisions!), and report the exact minimum non-edge distance for the smallest valid $k$ and for $k=18$!
   - Also check whether ANY accidental extra unit-distance edges could hurt or help (note: extra edges can only decrease $\alpha$, never increase it, as long as no distance is $< 1$!).

Report all verified numbers, exact discrepancies/bugs found (if any!), and explicit verification status via `worker_done`.
