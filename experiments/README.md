# Experiments — Numerical Search & Baseline Reproduction

Planned structure:
1. `pach_toth_1996.py` — Exact reproduction of Pach & Tóth (1996) construction achieving independence ratio $\le 5/16 = 31.25\%$.
2. `verifier.py` — Independent geometric verifier (pairwise distance $\ge 1$, exact unit-distance adjacency, exact MIS via OR-Tools / MILP).
3. `search/` — Optimization / evolutionary / algebraic search for penny-graph constructions with independence ratio $< 5/16$.
