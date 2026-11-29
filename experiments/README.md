# Experiments — Layer 0 Verified Micro-Core & Layer 1 Probes

Package `erdos1066` (`src/erdos1066/`) provides verified exact algebraic arithmetic, penny-graph geometric certification, OR-Tools CP-SAT / LP combinatorial solvers, and canonical constructions for Erdős Problem #1066.

## Layout
- `src/erdos1066/fields.py` — Exact `QSqrt3`, `QSqrt23`, and `QuadExtQSqrt3` fields with pure-rational `sign()` + `mpmath.iv` interval certification.
- `src/erdos1066/geometry.py` — `verify_penny_graph_exact`, `verify_penny_graph_mp`, and fast `verify_penny_graph_float` screening.
- `src/erdos1066/combinatorics.py` — Exact CP-SAT solvers (`solve_mis`, `solve_chromatic_number`, `solve_vd3`, `solve_small_set_expansion`, `solve_proper_subset_deletion_ceiling`), clique/odd-cycle LP (`solve_clique_odd_cycle_lp`), and general $p$-port max-plus transfer matrices + Karp cycle mean.
- `src/erdos1066/constructions/g19.py` — Exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ Chung–Graham / Pach $G_{19}$ (`6/19`).
- `src/erdos1066/constructions/pach_toth.py` — Pach & Tóth (1996) $B_{16}$ (`5/16`) exact $\mathbb{Q}(\sqrt{3},\sqrt{\Delta})$ alternating strip, high-precision $k \in \{16..20\}$ closed rings, and combinatorial models $B_{13}, B_{14}$.
- `tests/test_layer0.py` — Deterministic regression suite (`uv run pytest`).
- `scripts/probe_4a.py` — Fast structural & lower-bound diagnostics (Probe 4a).

## Usage
```bash
cd /Users/mingyu/erdos-1066/experiments
uv sync
uv run pytest
uv run python scripts/probe_4a.py
```
