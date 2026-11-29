# Gate 3 Abduction Debate — Cycle 4 Audit Synthesis & Cycle 5 Strategic Convergence

- **Date:** 2026-11-30
- **Participants:** Lead Researcher (`gemini-4-neon-xhigh`) & Abduction Debate Partner (`gemini-4-carbon-high`, dispatches `ctx_c75fba997eec` / `ctx_f3856bf1d4ce`)
- **Audited Evidence Base:** [CYCLE4_GATE3_OPUS_AUDIT.md](../verifications/CYCLE4_GATE3_OPUS_AUDIT.md) (Claude Code Opus `xhigh`, `ctx_de86d86c3ec2`), `/tmp/degroot_6_23.txt`, and background `(13, 4)` sweep logs (`sweep_n12.json`, `sweep_n13.json`).
- **Outcome:** **CONVERGED** after 2 adversarial rounds on **Cycle 5 Execution Contract (`Option C5-3`, Refined)**.

---

## 1. Summary of Raw Audited Observations

1. **Upper-Bound Wall (`5/16`) Across Cycles 1–4:**
   - Exact $G_{11}$ verified in $\mathbb{Q}(\sqrt{3},\sqrt{11})$ (`19` exact unit edges, min non-edge $d^2 = (7+\sqrt{33})/6 \approx 1.457427^2$, 4-vertex-critical, all 19 edges critical, rigid $\implies$ no 11-vertex penny supergraph).
   - All 71 mixed small rings ($L \le 6$): **0 realizable** (57 single-block infeasible, 10 fail full 2-block windows, 4 `13/42` 3-block survivors close at best `0.204`, rings `40/41/53` have degree 7).
   - 3-port wide spine (`I-7`): all ratios $\ge 1/3$ and geometrically infeasible (`best 0.588`).
   - Clamped-$F_4$: `F4-A` (0 hits `< 5/16`), `F4-B` `Apex_K3` rigorously impossible (circumradius $1/\sqrt{3} \ne \sqrt{3}$).
   - Exhaustive $n = 7..11$ census (`4, 1, 29, 293, 815` canonical sets): ONLY $G_{11}$ realized (next best `0.502`).
   - `(13, 4)`: Core $G_{11}$ **rigorously closed** (only 9 valid penny placements, all 35 two-penny pairs give $\alpha = 5$); cores 12/13 (`14,011` and `13,097` 4-critical candidates) currently `0` feasible in background sweeps.
2. **Track B2 (`vd3 <= rho * n` Discharging) Refuted on Tier-1:**
   - 33 strict witnesses (`planar`, $\Delta \le 6$, $\{W_3,W_4,W_5,K_{2,3}\}$-free, `deg6 => W6`) at $n=16$ ($\delta \ge 4$) hit **`vd3 = 4 = n/4`**, and **25 of the 33 also satisfy Harborth ($m \le 34$)**.
   - Tier-2 (excluding all $\le 10$-vertex 4-chromatic subgraphs) has `0` with `vd3 >= 2` for $n \le 13$ ($\delta \ge 3$), `20` Harborth-valid witnesses at $n=14$ ($\delta \ge 4$, `1/7`), `0` Harborth-valid at $n=15$ ($\delta \ge 4$), and `0` with `vd3 >= 3` at $n \le 16$ ($\delta \ge 4$ only — $\delta = 3$ unscanned).
3. **Tom de Groot's `penny_6_23.pdf` Verified Sound (0 Genuine Gaps):**
   - Full line-by-line audit + 200k-sample Monte-Carlo confirmed Sections 2–4 sound.
   - Structural bottleneck is $c_k = k/(4k-1)$ at $k=6$ (`6/23`), with exact equality forcing on 6-sets (`|N|=18`) and slack 1 in Lemma 4.9 (`186 vs 187`, i.e., `11/42`).

---

## 2. Abductive Synthesis & Round 2 Pushback Resolutions

1. **Retire Open-Ended Upper-Bound Search & Retire Track B2 (`vd3` Discharging):**
   - Three proved geometric walls (Hinge Curvature, $T_{F_4}$ Fan-Rim Leakage, 2D Phase-Dodging) converge tightly at `5/16`. Only closing the already-enumerated `(13, 4)` sweeps (`n=12/13` $\implies g(1\dots 15) = \lceil n/3 \rceil$) has high marginal value.
   - Because Tier-1 + $K_{2,3}$-free + `deg6 => W6` + Harborth still hits `4/16 = 1/4`, and Tier-2 requires excluding 323 $\le 10$-vertex obstructions, Track B2 is formally retired as a proof strategy (skip `n=14, delta=3` scan).
2. **Exact Forensic Diagnosis of `5/19` & the `11/42` Continuous Safety Valve:**
   - For EVERY $c \in (6/23, 5/19]$, Section 2 (`Lemmas 2.7–2.8`, run length $\ge 7$, $D \le 8$) and Section 3 (`Lemma 3.3`, $1 \le i \le 5$, 4 break slots $h \in \{1,2,3,4\}$) carry over verbatim.
   - **Round 2 Pushback 1 Catch:** Lemma 4.9 (`|S|=11, |N|=31`, ratio **`11/42 ≈ 0.261905 > 6/23 ≈ 0.260870`**) fails `5/19 = 0.263158` (`155 > 154`), **YET `c = 11/42` shares 100% of the exact same integer deletion thresholds as `5/19` for all $1 \le m \le 10$ (`2,5,8,11,14,16,19,22,25,28`) while keeping `(11, 31)` valid!**
   - Meanwhile, $h \in \{\text{none}, 4\}$ ($S_5 = \{p_0, q_1, t_2, p_3, q_4\}$) and $h = 1$ ($S_5 = \{p_{-1}, p_1, q_2, t_3, p_4\}$) both yield 5-set equality forcing (`|N| <= 13 + |C| <= 15`), while breaks $h \in \{2, 3\}$ leave zero unbroken triples $(t_a, t_{a+1}, t_{a+2})$.
   - Therefore **`Probe B1-0`** must compute the sound minimax ratio $c_{\max}(h)$ across **all 5 break cases** $h \in \{\text{none}, 1, 2, 3, 4\}$ (with worst-case external angular-degree charges + `B3-b` degree-$\le 2$ cascades) to adjudicate `5/19`, `11/42`, intermediate rationals in $(6/23, 5/19]$, or a hard cap at `6/23`.
3. **Retire `Probe 5` (Stadium Closure) $\to$ Rational Pythagorean + Weierstrass 1-D IVT for `PachToth.lean`:**
   - For congruent same-orientation $C_k(B_{16})$ ($k \in \{16..20\}$), fixing a per-$k$ Pythagorean unit vector $\alpha_0^{(k)}$ and parameterizing $\beta_1$ via Weierstrass $t = \tan(\beta_1/2) \in [t_k^-, t_k^+] \subset \mathbb{Q}$ makes every unit edge exact by construction, reduces closure to 1-D `intermediate_value_Icc` (since $\sum_{j=0}^{k-1} R_{2\pi j/k} v = 0$ automatically!), and certifies all non-edge distances via pure rational-radical interval arithmetic (zero cyclotomic fields!).
4. **Avoid the Planar-Topology Lean 4 Trap:**
   - Bank the **zero-planar-topology `sorry`-free Lean 4 core** FIRST (`Pollack.lean`, `G11.lean`, `Upper6_19.lean`, `RhombusImpossibility.lean`, `PachToth.lean`), and modularize Sections 1, 3, 4 of `6/23` (or our new `> 6/23` bound) over the Lemma 2.8 boundary-chain interface before tackling Jordan-curve polygon angle-sum topology.

---

## 3. Converged Cycle 5 Execution Contract

1. **Step 5.0 (Hygiene & Fast Multi-Core `(13, 4)` Closure):**
   - Fix `I-4` antiparallel period map `p+k` $\to$ `-p-k` in `probe_2_strip_2d.py` + regenerate `/tmp/probe_2_out.json`.
   - Narrow `I12 - e` & Tier-2 docstrings; formally retire Track B2.
   - Run 8-core exact-edge-prefiltered SLSQP sweep on all `14,011` `n=12` and `13,097` `n=13` 4-critical candidates to close 100% of `(13, 4)` ($g(1\dots 15) = \lceil n/3 \rceil$).
2. **Step 5.1 (Decisive Probes):**
   - **Step 5.1a (`Probe B1-0`):** 5-case minimax strip solver ($h \in \{\text{none}, 1, 2, 3, 4\}$) with sound external-degree charges & `B3-b` cascades, adjudicating $c^* \in (6/23, 5/19]$ vs `6/23` hard ceiling.
   - **Step 5.1b (Weierstrass 1-D IVT Brackets):** Check exact DeepMind `1066.lean` target theorems; generate & interval-certify the 5 rational Pythagorean + Weierstrass brackets $(k, u_k, v_k, t_k^-, t_k^+)$ for $k \in \{16..20\}$.
3. **Gate 4 (Independent Audit by Claude Code Opus `xhigh`):**
   - Independently verify Step 5.0 `(13, 4)` closure, Step 5.1a `Probe B1-0` forcing chain or obstruction witness, and Step 5.1b rational Weierstrass IVT brackets.
4. **Step 5.2 (`sorry`-Free `Erdos1066/` Lean 4 Core + Lower-Bound Frontier):**
   - Implement & compile `sorry`-free `Pollack.lean`, `G11.lean`, `Upper6_19.lean`, `RhombusImpossibility.lean`, `PachToth.lean`.
   - Execute lower-bound frontier based on Gate 4 verdict (`> 6/23` proof & formalization OR `5/19` obstruction writeup + modular `Lower6_23.lean` Sections 1, 3, 4).
