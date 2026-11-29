# Gate 4 Abduction Debate — Rigorizing $g(n) \ge \lceil 5n/19 \rceil$ (`G4-1..G4-6`) & Cycle 6A/6B Roadmap

- **Date:** 2026-11-30
- **Participants:** Lead Researcher (`gemini-4-neon-xhigh`) & Abduction Debate Partner (`gemini-4-carbon-high`, `ctx_1ac0f021894a` $\to$ `ctx_34c5d4b06cd6`)
- **Primary Audited Input:** [CYCLE5_GATE4_OPUS_AUDIT.md](../verifications/CYCLE5_GATE4_OPUS_AUDIT.md) (`ctx_fe497fc35c74`)

---

## 1. Raw Gate 4 Observations Debated

1. **Step 5.0 (`I-4`, docstrings, `(13, 4)`):** `I-4` and docstrings **PASS** (`5/16`, `0` hits); `(13, 4)` prefilters are rigorous and $n_0 = 11$ is rigorously closed, while $n_0 \in \{12, 13\}$ are numerically closed (`0` feasible in both independent sweeps) — flagged as `G4-4` (numerical only).
2. **Step 5.1b (`PachToth.lean` IVT Brackets):** All 5 brackets $k \in \{16..20\}$ independently **PASS** (`closure ~ 1e-34`, `min_ne` matches to 10 digits, $k \in \{16, 17, 20\}$ constructible in nested square roots).
3. **Step 5.1a (Candidate World-Record $g(n) \ge \lceil 5n/19 \rceil$ Proof):**
   - Opus attacked all 912 leaves across 20 independent scripts (916 states $\times$ 250 geometries = 229,000 geometries) and **could not break the proof** (`0` used unsound steps, `0` separation violations, `0` missing unit pairs, `0` lattice mismatches, `912/912` final sets and `284/284` forcing witnesses pass, exact 912-leaf coverage, §§2–3 carryover and Lemma A analytic proof **PASS**, `pytest 15/15` **PASS**).
   - **Open rigor gaps before any public claim (`G4-1..G4-6`):**
     - `G4-1`: latent unused unsound `non_adj(r95, r90)` at $y_1 = 76.78^\circ$.
     - `G4-2`: Lemma D1 docstring understated the valid range as $\tau_5 \le 26.44^\circ$ instead of $[0, 60^\circ)$ (Opus confirmed D1 holds on the full range, with boundary-limiting margin as $\tau_4 + \tau_5 \to \pi/3$).
     - `G4-3`: Lemmas B (Step 4), C, D1, and D2 relied on numerical optimization (`DE`/`SLSQP`), and four bounds approach `1` at excluded boundaries (Lemma B, `Re-sep` $s_h \not\sim t_{h+1}$, Lemma D1).
     - `G4-5`: unused B3-b cascade in `StripModel` lacked a `non_adj` check.
     - `G4-6`: replay verifier checked against the same model state; an independent zero-shared-code implementation and human-readable proof are needed.

---

## 2. Abductive Breakthroughs & Round 1–2 Synthesis

### 2.1 Boundary-Limiting vs Compact Interior Decomposition (`H1` Wins Completely)
- **Class I (Boundary-Limiting $\implies$ Pure Analytic Proofs Required):**
  - Lemma A (already Opus-verified), Lemma B (complete Steps 1–4), `B-sep` & `Re-sep` (including $s_h \not\sim t_{h+1}$ as $\tau_{h+1} \to 0^+$) + all `_proven_sep_flat_vs_nonflat` rules, and **ALL THREE PARTS OF LEMMA D1**!
  - **Key Round 1 & 2 Analytic Breakthrough (Carbon High, verified algebraically by Lead, queued for Gate 5 Opus audit):**
    In frame $p_4 = 0, e_3 = 1, \tau_3 = 0$, $s_3 = i\sqrt{3}$, $L^* = s_3 + \omega$, $r_4 = e^{i(\pi/3 - \tau_4)} + e^{i(2\pi/3 - \Phi)} = 2\cos D \cdot e^{iM}$ where $D = (\pi/3 - \tau_5)/2 \in (0, \pi/6]$ and $\Phi = \tau_4 + \tau_5 < \pi/3$:
    1. $|r_4 - s_3| = 1 \implies \operatorname{Im}(r_4) = \sqrt{3} - \frac{2\sin^2 D}{\sqrt{3}} < \sqrt{3}$ and $\operatorname{Re}(r_4) > 0$, so $r_4 - s_3 = e^{i\psi}$ with $\psi \in [-16.7787^\circ, 0^\circ)$, giving $|r_4 - L^*| = 2\sin(\pi/6 - \psi/2) > 1$ strictly for all $\tau_5 \in [0, \pi/3)$.
    2. Around $r_4$, inward gap $s_3 \to q_4$ is $2\pi/3 - (\Phi + \psi) < 2\pi/3$ (since $\Phi \ge 30^\circ > 16.78^\circ \ge |\psi|$); in the outward arc $t_4 \to s_3$, any second extra neighbor $u_2 = r_4 + e^{i(\pi/3 + \delta)}$ ($0 < \delta \le \pi/3 + \psi$) has $|u_2 - L^*|^2 = 1 + 4\sin(\delta/2)[\sin(\delta/2) - \sin(\pi/3 + \delta/2 - \psi)] < 1$ because $\psi$ cancels identically in the angle sum $\pi/3 + \delta - \psi \le 2\pi/3 < \pi$!
    3. Around $L^*$, occupied lattice neighbors at $120^\circ, 180^\circ, 240^\circ$ uniquely force any 3 extra neighbors to $300^\circ, 0^\circ, 60^\circ$, pinning $w_1 = s_3 + 1$ at distance $2\sin(|\psi|/2) \le 0.2918 < 1$ from $r_4$.
- **Class II (Compact Strictly-Interior Caps $\le 0.960841 < 1$ $\implies$ Exact Outer-Admissible-Arc `mpmath.iv` Interval B&B):**
  - Subtracting guaranteed inner forbidden arcs $J_{\text{inner}}(v, w(B)) = (\phi_{\text{hi}} - \arccos(d_{\text{hi}}/2),\, \phi_{\text{lo}} + \arccos(d_{\text{hi}}/2))$ from $S^1$ eliminates **all** external-neighbor search variables $(a_i, b_i)$!
  - In Lemma C (`(t_3, t_4)` pair overlap, 3D box $(\tau_5, \tau_6, \theta_{s_5})$), CCW polar orientation gives Eastmost $a_1 \in [\ell_3, u_3 - \pi/3]$ colliding with Westmost $b_2 \in [\ell_4 + \pi/3, u_4]$, certifying $< 1$ deterministically in outward-rounded 50-digit `mpmath.iv`.
  - All 7 Lemma D2 caps are 0D–2D (`Y2b t_1` explicitly models `r_1` in its valid cyclic arc).

### 2.2 Strict Logical Decoupling from `G4-4`
- $g(n) \ge \lceil 5n/19 \rceil$ ($\forall n \ge 1$) is **100% logically independent** of `(13, 4)` (`G4-4`) and $n \le 11$ SLSQP checks.

---

## 3. Converged Execution Decision (`Option R1`: Cycle 6A $\to$ Gate 5 $\to$ Cycle 6B)

Both Lead and Carbon High rejected `Option R2` (deferring rigorization of a new world-record theorem) and `Option R3` (editing repo files during an active Opus audit), converging unconditionally on **`Option R1`**:

1. **Step 6A.1 (`G4-1, G4-2, G4-5`):** Fix `non_adj(r95, r90)`, D1 docstring, and unused `use_cascade`; commit regenerated clean 912-leaf certificate to `experiments/certificates/cert_5_19.json`.
2. **Step 6A.2 (`docs/PROOF_5_19.md`, Class I of `G4-3`):** Write the complete, self-contained human-readable proof of Theorem `g(n) >= ceil(5n/19)` (all analytic proofs: §§2–3 carryover, Lemma A, Lemma B Steps 1–4, `B-sep` / `Re-sep` / flat-vs-nonflat separations, all 3 parts of Lemma D1, plus compressed canonical case-tree summary).
3. **Step 6A.3 (`certify_5_19_intervals.py` + `verify_cert_5_19_standalone.py`, Class II of `G4-3` & `G4-6`):** Build the 50-digit `mpmath.iv` interval B&B certifier AND a zero-shared-code from-scratch independent model & certificate replay verifier + `experiments/tests/test_proof_5_19.py`, passing `uv run pytest`.
4. **Gate 5 (Opus `xhigh` Final Audit):** Independent adversarial sign-off on all analytic proofs, interval certificates, and standalone verifier for **unconditional PASS** on $g(n) \ge \lceil 5n/19 \rceil$.
5. **Cycle 6B (`sorry`-Free Lean 4 Suite):** Sequentially after Gate 5, build `Pollack.lean`, `G11.lean`, `Upper6_19.lean`, `RhombusImpossibility.lean`, `PachToth.lean` (Weierstrass 1-D IVT / $\cos(\pi/8)$), and modular `Lower5_19.lean`.
