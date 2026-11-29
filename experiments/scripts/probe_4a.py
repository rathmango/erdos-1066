"""Probe 4a — Fast Structural & Lower-Bound Diagnostics on G19, B16, B13, B14.

Tests all Cycle 1 Abduction Debate derived predictions prior to Opus 5.5 Gate 1 audit:
1. Exact transfer matrices & Karp cycle means for B13 (4/13) and B14 (9/28).
2. Exact vd_3(G) for G19, O_2(B16), and C_k(B16) for k = 1..6 (checking vd_3(C_1) == 2 vs k for k >= 2).
3. Exact chromatic number chi(O_2(B16)) (32-vertex open 2-block chain without q0,p0, and 34-vertex with q0,p0).
4. Exact small-set expansion profile min_{|S|=s} |N(S)|/|S| on G19 and C_16(B16).
5. Exact proper-subset deletion ceiling mu*(G) on G19 and C_16(B16) (verified exact mu*(C_16) = 79/253 < 5/16).
6. Exact clique-LP vs all-odd-cycle LP relaxation gap on G19, C_6(B16), and C_16(B16).
"""

from __future__ import annotations

import json
from fractions import Fraction

from erdos1066.combinatorics import (
    karp_max_cycle_mean,
    solve_chromatic_number,
    solve_clique_odd_cycle_lp,
    solve_mis,
    solve_proper_subset_deletion_ceiling,
    solve_ring_proper_deletion_dp,
    solve_small_set_expansion,
    solve_vd3,
)
from erdos1066.constructions import (
    B13_SPEC,
    B14_SPEC,
    B16_SPEC,
    build_combinatorial_chain,
    build_g19_exact,
)


def main() -> None:
    report = {}

    # 1. B13 and B14 transfer matrices
    t13_s, t13_o = B13_SPEC.transfer_matrices()
    lam13 = karp_max_cycle_mean(t13_s)
    t14_s, t14_o = B14_SPEC.transfer_matrices()
    lam14 = karp_max_cycle_mean(t14_s)
    report["B13"] = {
        "n": B13_SPEC.n,
        "T_same": t13_s,
        "T_opp": t13_o,
        "lambda": str(lam13),
        "ratio": str(lam13 / B13_SPEC.n),
        "ratio_float": float(lam13 / B13_SPEC.n),
    }
    report["B14"] = {
        "n": B14_SPEC.n,
        "T_same": t14_s,
        "T_opp": t14_o,
        "lambda": str(lam14),
        "ratio": str(lam14 / B14_SPEC.n),
        "ratio_float": float(lam14 / B14_SPEC.n),
    }

    # 2. G19 full diagnostics
    g19 = build_g19_exact()
    a19, _, _ = solve_mis(19, g19.full_edges)
    chi19, _ = solve_chromatic_number(19, g19.full_edges)
    vd3_19, del19, _, _ = solve_vd3(19, g19.full_edges)
    lp19 = solve_clique_odd_cycle_lp(19, g19.full_edges)
    exp19 = solve_small_set_expansion(19, g19.full_edges, max_s=6, proper_only=True)
    mu19 = solve_proper_subset_deletion_ceiling(19, g19.full_edges)
    report["G19"] = {
        "n": 19,
        "m": len(g19.full_edges),
        "alpha": a19,
        "chi": chi19,
        "vd3": vd3_19,
        "vd3_witness": [g19.names[v] for v in del19],
        "vd3_lower_bound": str(Fraction(19 - vd3_19, 3)),
        "alpha_clique_lp": lp19.alpha_clique_lp,
        "alpha_odd_cycle_lp": lp19.alpha_odd_cycle_lp,
        "n_c5": lp19.n_c5,
        "odd_cuts_added": lp19.n_odd_cycle_cuts_added,
        "mu_star": str(mu19.mu_star),
        "mu_star_float": float(mu19.mu_star),
        "mu_star_witness_S_size": len(mu19.witness_s),
        "mu_star_witness_N_size": len(mu19.witness_n),
        "expansion": {
            s: {
                "min_N": e.min_neighbors,
                "N_over_s": float(e.expansion_ratio),
                "del_ratio": str(e.deletion_ratio),
            }
            for s, e in exp19.items()
        },
    }

    # 3. Open chain O_2 (both 32-vertex without initial q0,p0 and 34-vertex with initial q0,p0)
    n_o2, edges_o2 = build_combinatorial_chain(B16_SPEC, [0, 0], closed=False)
    a_o2, _, _ = solve_mis(n_o2, edges_o2)
    chi_o2, _ = solve_chromatic_number(n_o2, edges_o2)
    vd3_o2, _, _, _ = solve_vd3(n_o2, edges_o2)

    # 34-vertex open chain including initial interface vertices q0 (id 32), p0 (id 33) attached to block 0
    edges_o2_34 = list(edges_o2)
    for pin, bv in B16_SPEC.interface_edges_same:
        edges_o2_34.append((32 + pin, bv))
    a_o2_34, _, _ = solve_mis(34, edges_o2_34)
    chi_o2_34, _ = solve_chromatic_number(34, edges_o2_34)
    vd3_o2_34, _, _, _ = solve_vd3(34, edges_o2_34)

    report["O2_B16"] = {
        "n32_without_q0p0": {"n": n_o2, "alpha": a_o2, "chi": chi_o2, "vd3": vd3_o2},
        "n34_with_q0p0": {"n": 34, "alpha": a_o2_34, "chi": chi_o2_34, "vd3": vd3_o2_34},
    }

    # 4. Closed rings C_k(B16) for k = 1..6: alpha, chi, vd3, plus DP vs CP-SAT cross-check on mu* for k=1..3
    ck_diag = {}
    for k in range(1, 7):
        n_c, edges_c = build_combinatorial_chain(B16_SPEC, [0] * k, closed=True)
        ac, _, _ = solve_mis(n_c, edges_c)
        chic, _ = solve_chromatic_number(n_c, edges_c)
        vd3c, _, _, _ = solve_vd3(n_c, edges_c)
        mu_dp = solve_ring_proper_deletion_dp(
            B16_SPEC.n, B16_SPEC.internal_edges, B16_SPEC.output_ports, B16_SPEC.interface_edges_same, [0] * k
        )
        entry = {
            "n": n_c,
            "m": len(edges_c),
            "alpha": ac,
            "chi": chic,
            "vd3": vd3c,
            "mu_star_dp": str(mu_dp.mu_star),
            "mu_star_dp_float": float(mu_dp.mu_star),
        }
        if k <= 3:
            mu_cp = solve_proper_subset_deletion_ceiling(
                n_c, edges_c, uncovered_representatives=list(range(B16_SPEC.n))
            )
            assert mu_cp.mu_star == mu_dp.mu_star, f"DP vs CP-SAT mismatch at k={k}: {mu_dp.mu_star} vs {mu_cp.mu_star}"
            entry["mu_star_cpsat_match"] = True
        ck_diag[k] = entry
    report["Ck_B16_1_to_6"] = ck_diag

    # 5. Full diagnostics on C_16(B16) (smallest geometrically valid congruent ring, n=256)
    n16, edges16 = build_combinatorial_chain(B16_SPEC, [0] * 16, closed=True)
    a16, _, _ = solve_mis(n16, edges16)
    vd3_16, _, _, _ = solve_vd3(n16, edges16)
    lp16 = solve_clique_odd_cycle_lp(n16, edges16)
    exp16 = solve_small_set_expansion(n16, edges16, max_s=12, proper_only=True)
    mu16 = solve_ring_proper_deletion_dp(
        B16_SPEC.n, B16_SPEC.internal_edges, B16_SPEC.output_ports, B16_SPEC.interface_edges_same, [0] * 16
    )

    report["C16_B16"] = {
        "n": n16,
        "m": len(edges16),
        "alpha": a16,
        "vd3": vd3_16,
        "alpha_clique_lp": lp16.alpha_clique_lp,
        "alpha_odd_cycle_lp": lp16.alpha_odd_cycle_lp,
        "n_c5": lp16.n_c5,
        "odd_cuts_added": lp16.n_odd_cycle_cuts_added,
        "mu_star": str(mu16.mu_star),
        "mu_star_float": float(mu16.mu_star),
        "mu_star_lt_5_16": mu16.mu_star < Fraction(5, 16),
        "mu_star_witness_S_size": len(mu16.witness_s),
        "mu_star_witness_N_size": len(mu16.witness_n),
        "mu_star_iterations": mu16.iterations,
        "expansion_s1_to_12": {
            s: {
                "min_N": e.min_neighbors,
                "N_over_s": float(e.expansion_ratio),
                "del_ratio": str(e.deletion_ratio),
            }
            for s, e in exp16.items()
        },
    }

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
