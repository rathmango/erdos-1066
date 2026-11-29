# Project 1066 — Erdős Problem #1066

**Researcher:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

Independent mathematical research on **Erdős Problem #1066** (minimum independence ratio of unit-distance / penny graphs in $\mathbb{R}^2$), combining computational search (Python / OR-Tools) and formal verification (**Lean 4 `v4.33.1` + Mathlib**).

## Problem Statement

Let $X \subset \mathbb{R}^2$ be a set of $n$ points such that every two distinct points are at distance $\ge 1$, and form the unit-distance (penny) graph $G(X)$ with an edge between two points iff their Euclidean distance is exactly $1$.

Let $g(n)$ be the largest integer $m$ such that every such graph on $n$ points has an independent set of size at least $m$. Estimate $g(n)$, and in particular determine:

$$\lim_{n \to \infty} \frac{g(n)}{n}.$$

### Verified Literature Bounds (as of 2026-11-29)

- **Main-page bounds** ([erdosproblems.com/1066](https://www.erdosproblems.com/1066)):
  $$\frac{8}{31} n \approx 0.2581 n \;\le\; g(n) \;\le\; \frac{5}{16} n = 0.3125 n$$
  - Lower bounds: Pollack (1985) $1/4$, Csizmadia (1998) $9/35$, Swanepoel (2002) $8/31$.
  - Upper bounds: Chung–Graham / Pach $6/19$, Pach–Tóth (1996) $5/16$.
- **Unverified forum claims** ([forum thread #1066](https://www.erdosproblems.com/forum/thread/1066)):
  - May–Jul 2026 comments claim lower bounds $7/27 \approx 0.2593$ and $6/23 \approx 0.2609$ (unverified, not yet incorporated into the main record) and conjecture the limit may be $5/16$.
- **AI tracker** ([erdosproblems.ai/problems/1066](https://erdosproblems.ai/problems/1066)): Open, 0 proof claims.
- **DeepMind Formal Conjectures**: Statement formalized in [`FormalConjectures/ErdosProblems/1066.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1066.lean) (`leanprover/lean4:v4.33.1`); main conjecture open and known bounds (`pollack`, `swanepoel`, `pach_toth`) are currently `sorry`.

See [docs/STATUS_2026-11-29.md](docs/STATUS_2026-11-29.md) for the full live-verified status report.

## Repository Layout

- `Erdos1066/` — Lean 4 definitions and verified (`sorry`-free) proofs matching DeepMind `FormalConjectures/ErdosProblems/1066.lean`
- `experiments/` — Python / OR-Tools numerical search and Pach–Tóth 1996 reproduction
- `docs/` — Literature notes, status snapshots, and research logs

## Getting Started (Lean 4)

```bash
# Fetch pre-built Mathlib cache (avoids building Mathlib from scratch)
lake exe cache get

# Verify all Lean 4 files compile
lake build
```

## Research Milestones

1. **Level 1 (Baseline Reproduction & Formalization):** Reproduce Pach–Tóth (1996) $5/16$ construction in Python and formally verify `erdos_1066.variants.pach_toth` in Lean 4 (no `sorry`).
2. **Level 2 (Record Improvement):** Search for penny-graph constructions achieving independence ratio $< 5/16$ (or improved discharging/LP lower bounds $> 8/31$) and verify in Lean 4.
3. **Level 3 (Exact Limit):** Determine and formally verify $\lim_{n \to \infty} g(n)/n$.
