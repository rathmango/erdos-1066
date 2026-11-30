# Cycle 7 Abduction Debate Log — Parallel Track 2 (arXiv LaTeX Paper) & Track 3 (`5/19` Triple Barrier + Lean 4 Layer-1 Expansion)

- **Date:** 2026-11-30
- **Participants:** Lead Researcher (`gemini-4-neon-xhigh`) & Abduction Debate Partner (`gemini-4-carbon-high`, Orca dispatches `ctx_73eeca8d8b94` $\to$ `ctx_b7a0b68fb9e9`, `run_17fd6cbbc1d7`)
- **Baseline:** `v1.0-proof-5-19` (`b6d04ef`, Gate 5b unconditional PASS) and `v2.0-lean4-suite` (`9a4c69f`, Gate 6 PASS, 76/76 public Lean 4 theorems on standard axioms only)
- **User Directive:** Execute **Track 2** (arXiv-ready LaTeX manuscript + vector figures + reproduction package) and **Track 3** (further research & Lean 4 formalization expansion) in parallel (no remote push).

---

## 1. Raw Verified Observations Presented Neutrally

1. **Local Document Environment:** No `pdflatex`/`xelatex`/`tectonic`/`typst`/`pandoc` installed on the host (`/Library/TeX` absent); `python3` + `matplotlib` + `pdfinfo` are available. No unapproved global `brew` installs will be run.
2. **Threshold & Stall Behavior for $c > 5/19$:**
   - Corollary 2.2 ($|N(S)| \ge 3|S|$ for $1 \le |S| \le k$) holds iff $c \le k / (4k - 1)$, so $k_{\max} = 5$ ($L = 7$) at $c = 5/19$, dropping immediately to $k_{\max} = 4$ ($L = 5$) for **every** $c > 5/19$ (including $19/72, 9/34, 13/49, 4/15$).
   - Even on an ideal flat $L = 5$ strip (with $q_1 \dots q_3$ or $q_1 \dots q_4$ exact), Round 0 attains `best = 1/4` (`t2` forceable), and Round 1 hard-stalls at `best = 1/4`, `forceable = []`.
3. **Lean 4 `SoundModel` Gap (`M-1` from Gate 6):**
   Splits cleanly into **Layer 1 (zero planar topology)**: (i) unit-circle arc-packing + `deg_six_forces_hexagon` + neighbor-count upgrades for Lemmas 3.1/3.4/4.2(1), (ii) full `replayTrace` + tight-6 forcing semantics from first principles, (iii) pure-kernel `Int`-scaled interval arithmetic certifying Certs 1–10 & 12 inside Lean 4 (331 boxes total: 1 box each for Certs 1–9 & 12, 321 boxes for Cert 10); and **Layer 2 (planar outer-face topology)**: Lemmas A.1 & A.3 (Jordan curve / polygon angle sum).

---

## 2. Competing Hypotheses & Abductive Evaluation

### Track 3 Evaluation (`H3-A` vs `H3-B` vs `H3-C`)
- **`H3-A` (Push lower bound above `5/19` via `9/34` or `4/15`):** **Refuted as an open-ended boundary-strip quest by a Triple Mathematical Barrier:**
  1. **Wall 1 (5-Set Forcing Extinction):** For any $c > 5/19$, losing 1 neighbor from $N_{\mathrm{pess}} = 15$ on a 5-set gives $5 / (5 + 14) = 5/19 < c$, so ALL 5-set equality forcings vanish identically even if an $L = 7$ strip were given by an oracle.
  2. **Wall 2 (Zero-Slack Terminal Leaves on $L = 7$):** Rigid $h = 3$ (12 leaves) and rigid $h = 2$ `Zt` `*101110` (4 leaves) terminate at exact ratio $5/19$ with zero slack.
  3. **Wall 3 (2-Interval Chord Failure):** Attempting to force $L \ge 7$ at $c = 9/34$ via 2-interval sets of size $m \in \{6..9\}$ ($N_{\max} = 3m - 2$) places two degree-3 boundary vertices strictly inside a potential chord, giving Lemma A.3 degree deficit $2 + 2 + 1 + 1 = 6 \not< 6$, so chord exclusion fails.
  - **Action:** Retire `H3-A` as an open-ended proof search; instead verify Walls 1–3 + two-sided anchored $L = 5, 6$ runs via `probe_7_barrier_above_5_19.py` for §6.3 of the arXiv paper!
- **`H3-C` (Blind `< 5/16` 2D search):** Rejected (near-zero expected value after Cycles 1–5 closed $n \le 13$, $R_7 \dots R_{16}$, 89,100 polyiamonds, 71 mixed rings, and 27,108 `(13, 4)` graphs).
- **`H3-B Layer 1` (Zero-Topology Lean 4 Expansion):** **Selected as Track 3 Flagship Thrust** (100% deterministic feasibility, zero Jordan-curve tarpit risk, closes tight-6 forcing semantics, neighbor-count bounds, and the Python/`mpmath` interval TCB inside Lean 4's kernel!).

---

## 3. Final Converged Cycle 7 Parallel Execution Contract

1. **Parallel Track 2 (`paper/` — arXiv-Ready Manuscript & Exact Figures):**
   - `paper/generate_figures.py` $\to$ `paper/figures/fig1..fig4.{pdf,png}` (visually inspected via PNGs):
     - Fig. 1: Anchored $k=5$ boundary strip & break pentagon (Lemma 3.2),
     - Fig. 2: Rigid $h=3$ closed-form Lemma 3.4 (D1) geometry over $\tau_5 \in [0, \pi/3)$,
     - Fig. 3: Rigid $h=2$ $\mathbb{Q}(\sqrt{3},\sqrt{11})$ grain boundary (`w*, x1, y1, L_{-1,3}, L_{-2,3}`) for Lemma 4.2 (D2),
     - Fig. 4: Exact parity-graded $\mathbb{Q}(\sqrt{3},\sqrt{1940987})$ Pach–Tóth $B_{16}$ glide-reflection strip (`5/16`) + Pfender $G_{11}$.
   - `paper/main.tex` (`amsart`, standard arXiv packages only, Theorem 1.1 + Appendices A–B + §6 Lean 4 companion, parity-graded $B_{16}$, and §6.3 `5/19` triple barrier) + `paper/references.bib` + `paper/README_ARXIV.md`.
   - `paper/lint_latex.py` verifying zero structural/delimiter/reference/citation/numerical discrepancies.
2. **Parallel Track 3 (`experiments/` + `Erdos1066/`):**
   - `experiments/scripts/probe_7_barrier_above_5_19.py` verifying Walls 1–3 + two-sided anchored $L = 5, 6$ flat-strip checks at $c = 9/34$ and $4/15$.
   - Staged `sorry`-free, pure-kernel (`decide`, ZERO `native_decide`, standard axioms only) Lean 4 Layer-1 modules:
     1. `Erdos1066/Lower5_19_CirclePack.lean` — branch-cut-free full-circle $\arccos$ bijection on `Plane`, `deg_six_forces_hexagon`, general unit-circle arc-packing, and full `SimpleGraph` neighbor-count upgrades for Lemmas 3.1, 3.4 (D1), and 4.2(1).
     2. `Erdos1066/Lower5_19_Soundness.lean` — refined per-vertex `SoundModel` (injective on all `st.verts`) proving tight-6 `deg_G(emb atV) = 6` + Eisenstein site occupancy from first principles (zero oracle!) and full `replayTrace` soundness induction.
     3. `Erdos1066/Lower5_19_Intervals.lean` — `Int`-scaled fixed-point interval arithmetic (`decide`!) + verified Mathlib Taylor bounds certifying Certs 1–10 & 12 directly inside Lean 4's kernel.
3. **Gate 7 Final Independent Opus `xhigh` Audit:** Audit `paper/`, `probe_7_barrier_above_5_19.py`, and all new `Erdos1066/` modules (`#print axioms`, zero `sorry`, zero `native_decide`) $\to$ clean local commit & tag `v3.0-paper-and-lean-layer1` (no external push).
