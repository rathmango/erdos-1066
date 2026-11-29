"""Deterministic regression test suite for Layer 0 (exact fields, G19, Pach-Toth B16)."""

from __future__ import annotations

from fractions import Fraction

import mpmath as mp
import pytest

from erdos1066.combinatorics import (
    compute_transfer_matrix,
    karp_max_cycle_mean,
    open_chain_alpha_from_transfers,
    ring_alpha_from_transfers,
    solve_chromatic_number,
    solve_clique_odd_cycle_lp,
    solve_mis,
    solve_proper_subset_deletion_ceiling,
    solve_ring_proper_deletion_dp,
    solve_vd3,
)
from erdos1066.constructions import (
    B13_SPEC,
    B14_SPEC,
    B16_SPEC,
    build_combinatorial_chain,
    build_congruent_ring_mp,
    build_exact_strip_blocks,
    build_g11_exact,
    build_g17_exact,
    build_g19_exact,
)
from erdos1066.fields import QSqrt3, QSqrt23, QuadExtQSqrt3
from erdos1066.geometry import verify_penny_graph_exact, verify_penny_graph_mp


def test_exact_fields_arithmetic_and_sign():
    s3 = QSqrt3.sqrt3()
    x = QSqrt3(7, -4)  # 7 - 4*sqrt(3) ~ 0.0718 > 0 (49 > 48)
    assert x.sign() == 1
    assert (x * x.inv() - 1).is_zero()
    assert (QSqrt3(7, -4) * QSqrt3(7, 4) - 1).is_zero()
    assert QSqrt3(17, -10).sign() == -1  # 289 < 300

    # QSqrt23: 2 - sqrt(2/3) = 2 - sqrt(6)/3
    d = QSqrt23(2, 0, 0, Fraction(-1, 3))
    d2 = d * d
    expected_d2 = QSqrt23(Fraction(14, 3), 0, 0, Fraction(-4, 3))
    assert d2 == expected_d2
    assert (d2 - 1).sign() == 1
    assert (d * d.inv() - 1).is_zero()

    # QuadExtQSqrt3
    delta = QSqrt3(Fraction(232052, 1369), Fraction(17472, 1369))
    sd = QuadExtQSqrt3.sqrt_delta(delta)
    z = QuadExtQSqrt3.from_qsqrt3(QSqrt3(10, 3), delta) - sd
    assert (z * z.inv() - 1).is_zero()
    iv_z = z.to_iv(80)
    if z.sign() > 0:
        assert iv_z > 0
    else:
        assert iv_z < 0


def test_g19_exact_and_combinatorics():
    g19 = build_g19_exact()
    assert len(g19.coords) == 19
    assert len(g19.full_edges) == 34
    assert len(g19.fig1_drawn_edges) == 31

    audit = verify_penny_graph_exact(g19.coords, expected_edges=g19.full_edges, cross_check_iv=True)
    assert audit.is_valid
    assert audit.expected_edges_match
    assert len(audit.unit_edges) == 34
    # Exact d_min^2 = 14/3 - (4/3)sqrt(6) attained uniquely by (L_in, R_in)
    assert audit.min_non_edge_sq_exact == QSqrt23(Fraction(14, 3), 0, 0, Fraction(-4, 3))
    pair_names = [(g19.names[i], g19.names[j]) for i, j in audit.min_non_edge_pairs]
    assert pair_names == [("L_in", "R_in")]

    alpha_full, _, _ = solve_mis(19, g19.full_edges)
    alpha_drawn, _, _ = solve_mis(19, g19.fig1_drawn_edges)
    assert alpha_full == 6
    assert alpha_drawn == 6

    chi_full, _ = solve_chromatic_number(19, g19.full_edges)
    chi_drawn, _ = solve_chromatic_number(19, g19.fig1_drawn_edges)
    assert chi_full == 4
    assert chi_drawn == 4

    vd3_full, _, _, _ = solve_vd3(19, g19.full_edges)
    assert vd3_full == 1


def test_b16_transfer_matrices_and_small_rings():
    t_same, t_opp = B16_SPEC.transfer_matrices()
    expected = [
        [5, 5, 5, 6],
        [5, 5, 5, 5],
        [5, 5, 5, 5],
        [4, 4, 4, 4],
    ]
    assert t_same == expected
    assert t_opp == expected
    assert karp_max_cycle_mean(t_same) == Fraction(5, 1)

    for k in range(1, 6):
        # Test same-orientation ring and alternating/mixed ring against CP-SAT
        for word in ([0] * k, [i % 2 for i in range(k)]):
            n_g, edges_c = build_combinatorial_chain(B16_SPEC, word, closed=True)
            alpha_c, _, _ = solve_mis(n_g, edges_c)
            tm_c = ring_alpha_from_transfers([t_opp if w else t_same for w in word])
            assert alpha_c == 5 * k
            assert tm_c == 5 * k

            n_o, edges_o = build_combinatorial_chain(B16_SPEC, word, closed=False)
            alpha_o, _, _ = solve_mis(n_o, edges_o)
            tm_o = open_chain_alpha_from_transfers([t_opp if w else t_same for w in word])
            assert alpha_o == 5 * k + 1
            assert tm_o == 5 * k + 1


def test_b16_exact_algebraic_strip_4blocks():
    strip = build_exact_strip_blocks(num_blocks=4)
    assert strip.delta == QSqrt3(Fraction(232052, 1369), Fraction(17472, 1369))
    assert len(strip.coords) == 64
    assert len(strip.expected_edges) == 116

    audit = verify_penny_graph_exact(strip.coords, expected_edges=strip.expected_edges, cross_check_iv=True)
    assert audit.is_valid
    assert audit.expected_edges_match
    assert len(audit.unit_edges) == 116
    assert abs(audit.min_non_edge_dist - 1.0342015246657822) < 1e-12

    alpha, _, _ = solve_mis(64, audit.unit_edges)
    assert alpha == 21  # 5*4 + 1


@pytest.mark.parametrize(
    "k,expected_min_approx",
    [(16, 1.017090), (17, 1.036914), (18, 1.046924), (19, 1.027696), (20, 1.009327)],
)
def test_b16_congruent_rings_high_precision(k: int, expected_min_approx: float):
    coords, edges, closure_err = build_congruent_ring_mp(k, dps=45)
    assert closure_err < mp.mpf("1e-35")
    audit = verify_penny_graph_mp(coords, dps=45, unit_tol=mp.mpf("1e-25"), expected_edges=edges)
    assert audit.is_valid
    assert audit.expected_edges_match
    assert len(audit.unit_edges) == 30 * k
    assert abs(audit.min_non_edge_dist - expected_min_approx) < 1e-5

    alpha, _, _ = solve_mis(16 * k, audit.unit_edges)
    assert alpha == 5 * k


def test_b13_and_b14_combinatorial_transfer_matrices():
    t13_same, t13_opp = B13_SPEC.transfer_matrices()
    assert t13_same == t13_opp
    assert karp_max_cycle_mean(t13_same) == Fraction(4, 1)

    t14_same, t14_opp = B14_SPEC.transfer_matrices()
    assert t14_same == t14_opp
    assert karp_max_cycle_mean(t14_same) == Fraction(9, 2)


def test_clique_lp_floor_on_g19():
    g19 = build_g19_exact()
    lp = solve_clique_odd_cycle_lp(19, g19.full_edges)
    assert lp.alpha_clique_lp >= 19 / 3 - 1e-9
    assert lp.alpha_odd_cycle_lp <= lp.alpha_clique_lp + 1e-9


def test_ring_proper_deletion_dp_matches_cpsat():
    for k, expected in [(1, Fraction(4, 13)), (2, Fraction(9, 29)), (3, Fraction(14, 45))]:
        n_c, edges_c = build_combinatorial_chain(B16_SPEC, [0] * k, closed=True)
        mu_dp = solve_ring_proper_deletion_dp(
            B16_SPEC.n, B16_SPEC.internal_edges, B16_SPEC.output_ports, B16_SPEC.interface_edges_same, [0] * k
        )
        mu_cp = solve_proper_subset_deletion_ceiling(
            n_c, edges_c, uncovered_representatives=list(range(B16_SPEC.n))
        )
        assert mu_dp.mu_star == expected
        assert mu_cp.mu_star == expected


def test_gate1_robustness_guards():
    # Square delta (1 + sqrt(3))^2 = 4 + 2*sqrt(3) must be rejected
    with pytest.raises(ValueError, match="nonsquare"):
        QuadExtQSqrt3(QSqrt3(1), QSqrt3(1), QSqrt3(4, 2))
    # Rational square delta = 4 must be rejected
    with pytest.raises(ValueError, match="nonsquare"):
        QuadExtQSqrt3(QSqrt3(1), QSqrt3(1), QSqrt3(4, 0))
    # 3*square delta = 12 must be rejected
    with pytest.raises(ValueError, match="nonsquare"):
        QuadExtQSqrt3(QSqrt3(1), QSqrt3(1), QSqrt3(12, 0))

    # DP precondition: interface edge landing on output port must be rejected
    with pytest.raises(ValueError, match="output_ports"):
        solve_ring_proper_deletion_dp(
            block_n=4,
            internal_edges=[(0, 1), (1, 2)],
            output_ports=(2, 3),
            interface_edges_same=[(0, 1), (1, 2)],
            orientation_word=[0],
        )
    # DP precondition: identical output ports must be rejected
    with pytest.raises(ValueError, match="distinct output_ports"):
        solve_ring_proper_deletion_dp(
            block_n=4,
            internal_edges=[(0, 1), (1, 2)],
            output_ports=(2, 2),
            interface_edges_same=[(0, 0), (1, 1)],
            orientation_word=[0],
        )


def test_g17_exact_4_vertex_critical():
    g17 = build_g17_exact()
    assert len(g17.coords) == 17
    assert len(g17.full_edges) == 30
    audit = verify_penny_graph_exact(g17.coords, expected_edges=g17.full_edges, cross_check_iv=True)
    assert audit.is_valid
    assert audit.expected_edges_match
    assert audit.min_non_edge_sq_exact == QSqrt23(Fraction(14, 3), 0, 0, Fraction(-4, 3))
    alpha, _, _ = solve_mis(17, g17.full_edges)
    chi, _ = solve_chromatic_number(17, g17.full_edges)
    vd3, _, _, _ = solve_vd3(17, g17.full_edges)
    assert (alpha, chi, vd3) == (6, 4, 1)
    # Every single-vertex deletion is 3-colorable (4-vertex-critical)
    for drop in range(17):
        sub_e = [
            (u - (1 if u > drop else 0), v - (1 if v > drop else 0))
            for u, v in g17.full_edges
            if u != drop and v != drop
        ]
        chi_sub, _ = solve_chromatic_number(16, sub_e)
        assert chi_sub == 3


def test_g11_exact_and_f4_conservation_law():
    g11 = build_g11_exact()
    assert len(g11.coords) == 11
    assert len(g11.full_edges) == 19
    audit = verify_penny_graph_exact(g11.coords, expected_edges=g11.full_edges, cross_check_iv=True)
    assert audit.is_valid
    assert audit.expected_edges_match
    # Exact unique minimum non-edge is (v4, v1) with d ~ 1.45742711
    pair_names = [(g11.names[i], g11.names[j]) for i, j in audit.min_non_edge_pairs]
    assert pair_names == [("v4", "v1")]
    assert abs(audit.min_non_edge_dist - 1.457427107756338) < 1e-12

    alpha, _, _ = solve_mis(11, g11.full_edges)
    chi, _ = solve_chromatic_number(11, g11.full_edges)
    vd3, _, _, _ = solve_vd3(11, g11.full_edges)
    assert (alpha, chi, vd3) == (4, 4, 1)
    # 4-vertex-critical
    for drop in range(11):
        sub_e = [
            (u - (1 if u > drop else 0), v - (1 if v > drop else 0))
            for u, v in g11.full_edges
            if u != drop and v != drop
        ]
        chi_sub, _ = solve_chromatic_number(10, sub_e)
        assert chi_sub == 3

    # Exact F4 conservation law: T_F4 == T_R + 1_{2x2}
    t_r = compute_transfer_matrix(3, [(0, 1), (0, 2), (1, 2)], [2], [(0, 0), (0, 1)], num_input_ports=1)
    t_f4 = compute_transfer_matrix(
        5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)], [4], [(0, 0), (0, 1)], num_input_ports=1
    )
    assert t_r == [[1, 1], [0, 1]]
    assert t_f4 == [[2, 2], [1, 2]]
    assert [[t_r[i][j] + 1 for j in range(2)] for i in range(2)] == t_f4
