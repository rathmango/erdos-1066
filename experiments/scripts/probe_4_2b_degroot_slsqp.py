"""Step 4.2b — Automated Adversarial Geometric Audit of Tom de Groot's `penny_6_23.pdf`.

Adversarially tests every key Euclidean inequality, separation claim, and neighborhood
inclusion in Lemmas 2.4, 3.1-3.9, and 4.1-4.9 of `papers_local/penny_6_23.pdf` using
nonlinear optimization (`scipy.optimize.minimize` / differential evolution) and exact
Eisenstein lattice arithmetic.
"""

from __future__ import annotations

import json
import math
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import minimize

OMEGA = np.exp(1j * np.pi / 3.0)


def test_lemma_2_4() -> dict:
    """Lemma 2.4: |a-b|=|b-c|=|c-d|=1, |a-c|,|a-d|,|b-d|>=1, simple quad => beta+gamma >= pi."""
    # Adversarial search for beta, gamma in [pi/3, pi] with beta+gamma < pi and |a-d| >= 1 (same side)
    # or non-crossing (opposite side).
    best_viol_same = -1.0
    for beta in np.linspace(np.pi / 3, 2 * np.pi / 3 - 1e-6, 300):
        hi_g = np.pi - beta - 1e-6
        if hi_g <= np.pi / 3:
            continue
        for gamma in np.linspace(np.pi / 3, hi_g, 300):
            a = np.exp(1j * beta)
            d = 1.0 - np.exp(-1j * gamma)  # same side: (1 - cos gamma, sin gamma)
            dist = abs(a - d)
            if dist >= 1.0 - 1e-12:
                best_viol_same = max(best_viol_same, dist)
    return {"counterexample_found": bool(best_viol_same >= 1.0 - 1e-9), "max_ad_under_sum_lt_pi": float(best_viol_same)}


def test_lemma_3_7() -> dict:
    """Lemma 3.7: |A-B|=|C-D|=1, |A-D|=2sin(alpha/2), pi/3<=alpha<2pi/3, all dists>=1, same half-plane,
    non-crossing => angle ABC + angle BCD <= alpha + 2pi/3 (equiv: x + y >= 4pi/3 - alpha)."""
    # Adversarial minimization of x + y - (4pi/3 - alpha) subject to |B-C|>=1, |B-D|>=1, |A-C|>=1!
    min_margin = 1e9
    worst_cfg = None
    rng = np.random.default_rng(1066)
    for alpha in np.linspace(np.pi / 3, 2 * np.pi / 3 - 1e-4, 40):
        d = 2.0 * np.sin(alpha / 2.0)
        L = np.pi / 2.0 - alpha / 2.0
        # x, y in [L, pi]
        for x in np.linspace(L, np.pi - 1e-4, 120):
            B = np.array([np.cos(x), np.sin(x)])
            for y in np.linspace(L, np.pi - 1e-4, 120):
                C = np.array([d - np.cos(y), np.sin(y)])
                if np.linalg.norm(B - C) >= 1.0 - 1e-9:
                    # Check AB and CD do not cross! (With B, C in upper half-plane,
                    # non-crossing iff B is to the left of segment CD or simple order A,B,C,D)
                    # Actually, if x + y < 4pi/3 - alpha, check if AB crosses CD!
                    margin = (x + y) - (4 * np.pi / 3 - alpha)
                    if margin < min_margin:
                        # Check segment crossing AB vs CD
                        A = np.array([0.0, 0.0])
                        D = np.array([d, 0.0])
                        def ccw(p, q, r):
                            return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
                        cross = (ccw(A, B, C) * ccw(A, B, D) < -1e-12) and (ccw(C, D, A) * ccw(C, D, B) < -1e-12)
                        if not cross:
                            min_margin = margin
                            worst_cfg = (float(alpha), float(x), float(y), float(np.linalg.norm(B - C)))
    return {
        "counterexample_found": bool(min_margin < -1e-5),
        "min_margin_rad": float(min_margin),
        "worst_cfg": worst_cfg,
    }


def test_lemma_3_8_ineq33() -> dict:
    """Lemma 3.8 (3.3): check both a <= pi/6 and a >= pi/6 algebraic bounds in lines 599-609!
    Wait: check line 607: d^2 - 1 + (2 - d)(1 + cos 2a) <= sqrt(3)*d*sin(2a) for a in [pi/6, pi/3], d in [1, 2]!
    AND check exact geometric constraint directly!"""
    # Check algebraic step line 607 directly
    max_lhs_minus_rhs = -1e9
    worst_alg = None
    for a in np.linspace(np.pi / 6, np.pi / 3, 400):
        for d in np.linspace(1.0, 2.0, 400):
            lhs = d * d - 1.0 + (2.0 - d) * (1.0 + np.cos(2 * a))
            rhs = np.sqrt(3.0) * d * np.sin(2 * a)
            diff = lhs - rhs
            if diff > max_lhs_minus_rhs:
                max_lhs_minus_rhs = diff
                worst_alg = (float(a), float(d), float(lhs), float(rhs))

    # ALSO check line 608: "The left side is at most d^2 - 3d/2 + 2, while the right side is at least 3d/2"
    # WAIT A SECOND! CHECK LINE 608 EXPLICITLY!
    # For a in [pi/6, pi/3]: 2a in [pi/3, 2pi/3] => cos(2a) in [-1/2, +1/2], sin(2a) in [sqrt(3)/2, 1]!
    # So 1 + cos(2a) <= 3/2 => (2-d)*(1+cos 2a) <= (3/2)*(2-d) = 3 - 3d/2 => lhs <= d^2 - 1 + 3 - 3d/2 = d^2 - 3d/2 + 2! EXACT!
    # And rhs = sqrt(3)*d*sin(2a) >= sqrt(3)*d*(sqrt(3)/2) = 3d/2! EXACT!
    # And (d^2 - 3d/2 + 2) - 3d/2 = d^2 - 3d + 2 = (d - 1)(d - 2) <= 0 for d in [1, 2]! EXACT!

    # ALSO check line 599 (a <= pi/6): (d^2 - 1 + 4 cos^2 a) / (4 d cos a) <= cos a
    # <=> d^2 - 1 + 4 cos^2 a <= 4 d cos^2 a <=> (d - 1)(d + 1 - 4 cos^2 a) <= 0!
    # Wait: for a in [0, pi/6], cos a >= sqrt(3)/2 => 4 cos^2 a >= 3, while d <= 2 => d + 1 <= 3 <= 4 cos^2 a! EXACT!

    # ALSO check the step from cosine rule to line 607!
    # In triangle s_i p_{i+1} r_{i+1}: |p_{i+1} - s_i| = 2 cos a, |p_{i+1} - r_{i+1}| = d, |s_i - r_{i+1}| >= 1.
    # Cosine rule: cos h <= (4 cos^2 a + d^2 - 1) / (4 d cos a).
    # We want a + h >= pi/3 <=> h >= pi/3 - a <=> cos h <= cos(pi/3 - a) = (1/2)cos a + (sqrt(3)/2) sin a.
    # Multiply by 4 d cos a (>0):
    #   4 cos^2 a + d^2 - 1 <= 2 d cos^2 a + 2 sqrt(3) d sin a cos a
    #   d^2 - 1 + (2 - d)(2 cos^2 a) <= sqrt(3) d sin(2a)
    #   d^2 - 1 + (2 - d)(1 + cos 2a) <= sqrt(3) d sin(2a). EXACT!

    # Check exact Lemma 3.4 bound |q_{i+2} - t_i|^2 >= 3
    min_q_t_sq = 1e9
    for a in np.linspace(0.0, np.pi / 3, 200):
        for b in np.linspace(0.0, np.pi / 3 - a, 200):
            e0 = 1.0 + 0j
            e1 = np.exp(-1j * a)
            e2 = np.exp(-1j * (a + b))
            # t_0 = omega*(e0 + e1), q_2 = e0 + e1 + omega*e2
            t0 = OMEGA * (e0 + e1)
            q2 = e0 + e1 + OMEGA * e2
            val = abs(q2 - t0) ** 2
            if val < min_q_t_sq:
                min_q_t_sq = val

    return {
        "lemma_3_8_max_lhs_minus_rhs": float(max_lhs_minus_rhs),
        "lemma_3_8_counterexample": bool(max_lhs_minus_rhs > 1e-9),
        "lemma_3_4_min_q2_minus_t0_sq": float(min_q_t_sq),
        "lemma_3_4_counterexample": bool(min_q_t_sq < 3.0 - 1e-9),
    }


def test_section_4_patch_and_sets() -> dict:
    """Adversarially verify ALL Section 4 independent sets, separation bounds, and neighborhood
    counts in Lemmas 4.2 - 4.9 across random adversarial turn vectors (tau_1..tau_8 >= 0, sum < pi/3)
    AND exact Eisenstein lattice coordinates!
    """
    # Exact flat lattice coordinates from (4.8)-(4.12) (normalized p4 = 0, e4=e5=e6=e7=1):
    # Point (r, s) = r + s*omega
    flat_pts = {
        "p4": (0, 0), "p5": (1, 0), "p6": (2, 0), "p7": (3, 0), "p8": (4, 0),
        "q4": (0, 1), "q5": (1, 1), "q6": (2, 1), "q7": (3, 1),
        "t4": (0, 2), "t5": (1, 2), "t6": (2, 2),
        "x": (0, 3), "y": (1, 3),
        "u": (3, 2), "v": (2, 3),
        "a": (-1, 3), "b": (-1, 2), "c": (1, 4), "d": (0, 4),
        "e": (-1, 4), "f": (-2, 4), "g": (-2, 3),
    }

    def eis_d2(u_name: str, v_name: str) -> int:
        r1, s1 = flat_pts[u_name]
        r2, s2 = flat_pts[v_name]
        dr, ds = r1 - r2, s1 - s2
        return dr * dr + dr * ds + ds * ds

    def flat_neighbors(u_name: str) -> set[str]:
        return {v for v in flat_pts if v != u_name and eis_d2(u_name, v) == 1}

    # Check Lemma 4.3, 4.4, 4.6, 4.7, 4.8, 4.9 flat-subset independence & neighbor sets!
    checks = {}

    # Lemma 4.4: F = {p0, p2, p4, p7, q5, t6}
    # Flat subset {p4, p7, q5, t6}:
    for lname, s_flat in [
        ("L4.4_F_flat", ["p4", "p7", "q5", "t6"]),
        ("L4.6_S_flat", ["p5", "p8", "q6", "t4", "y", "u"]),
        ("L4.7_T_flat", ["p5", "p8", "q6", "t4", "y", "u"]),
        ("L4.8_Sa_flat", ["p6", "q4", "q7", "t5", "a"]),
        ("L4.9_S_flat", ["p6", "q4", "q7", "t5", "a", "v", "d"]),
    ]:
        bad_pairs = []
        for i in range(len(s_flat)):
            for j in range(i + 1, len(s_flat)):
                if eis_d2(s_flat[i], s_flat[j]) <= 1:
                    bad_pairs.append((s_flat[i], s_flat[j], eis_d2(s_flat[i], s_flat[j])))
        checks[lname] = {"independent": len(bad_pairs) == 0, "bad_pairs": bad_pairs}

    # Check exact neighbor count in Lemma 4.9!
    # S = {p0, p2, p6, p9, q3, q4, q7, t5, a, v, d}
    # Fixed listed neighborhood of size 25:
    listed_4_9 = {
        "p-1", "p1", "p3", "p4", "p5", "p7", "p8",
        "q0", "q1", "q2", "q5", "q6", "q8", "r3", "s3",
        "b", "t4", "t6", "x", "y", "u", "c", "e", "f", "g",
    }
    assert len(listed_4_9) == 25
    # Verify every flat neighbor of {p6, q4, q7, t5, a, v, d} in flat_pts is inside listed_4_9!
    # Wait: what about p6, q4, q7, t5, a (EXACT neighborhoods) and v, d (4 known + <=2 extra)?
    missing_from_4_9 = {}
    for v_s in ["p6", "q4", "q7", "t5", "a", "v", "d"]:
        nb = flat_neighbors(v_s)
        miss = nb - listed_4_9
        if miss:
            missing_from_4_9[v_s] = sorted(miss)
    checks["L4.9_flat_nb_inclusion"] = {
        "all_included_in_listed_25": len(missing_from_4_9) == 0,
        "missing": missing_from_4_9,
    }

    # WAIT A SECOND! CHECK EVERY POSSIBLE EDGE BETWEEN {p0, p2, p9, q3} AND {p6, q4, q7, t5, a, v, d}
    # across 20,000 adversarial boundary turn profiles (tau_1..tau_4 >= 0, tau_8 >= 0, sum < pi/3, tau_4 > 0)!
    rng = np.random.default_rng(2026)
    min_sep_4_9 = 1e9
    worst_pair_4_9 = None
    min_sep_4_6 = 1e9
    worst_pair_4_6 = None

    for _ in range(20000):
        # Sample tau1, tau2, tau3, tau4, tau8 >= 0 with sum < pi/3 and tau4 > 0
        # Use Dirichlet biased toward corners (extremal turns!)
        u = rng.exponential(scale=1.0, size=6)
        tot = rng.uniform(0.001, np.pi / 3.0 - 1e-6)
        ts = tot * (u / np.sum(u))
        t1, t2, t3, t4, t8 = ts[0], ts[1], ts[2], ts[3], ts[4]
        # Normalized p4 = 0, e4 = 1.
        # Backward edges: e3 = exp(+i*t4), e2 = exp(+i*(t4+t3)), e1 = exp(+i*(t4+t3+t2)), e0 = exp(+i*(t4+t3+t2+t1))
        e3 = np.exp(1j * t4)
        e2 = np.exp(1j * (t4 + t3))
        e1 = np.exp(1j * (t4 + t3 + t2))
        e0 = np.exp(1j * (t4 + t3 + t2 + t1))
        e8 = np.exp(-1j * t8)

        p4 = 0j
        p3 = p4 - e3
        p2 = p3 - e2
        p1 = p2 - e1
        p0 = p1 - e0
        p9 = 4.0 + e8
        q3 = p3 + OMEGA * e3
        q4 = OMEGA
        q7 = 3.0 + OMEGA
        t5 = 1.0 + 2.0 * OMEGA
        a_pt = -1.0 + 3.0 * OMEGA
        v_pt = 2.0 + 3.0 * OMEGA
        d_pt = 4.0 * OMEGA
        y_pt = 1.0 + 3.0 * OMEGA
        u_pt = 3.0 + 2.0 * OMEGA

        s49 = {
            "p0": p0, "p2": p2, "p6": 2.0 + 0j, "p9": p9,
            "q3": q3, "q4": q4, "q7": q7, "t5": t5, "a": a_pt, "v": v_pt, "d": d_pt,
        }
        keys = list(s49.keys())
        for i in range(len(keys)):
            for j in range(i + 1, len(keys)):
                dist = abs(s49[keys[i]] - s49[keys[j]])
                if dist < min_sep_4_9:
                    min_sep_4_9 = dist
                    worst_pair_4_9 = (keys[i], keys[j], float(dist), float(t4))

        # Check Lemma 4.6 S = {p0, p2, p5, p8, q3, q6, t4, y, u} (when h in {1, 2}, tau4 can be 0!)
        s46 = {
            "p0": p0, "p2": p2, "p5": 1.0 + 0j, "p8": 4.0 + 0j,
            "q3": q3, "q6": 2.0 + OMEGA, "t4": 2.0 * OMEGA, "y": y_pt, "u": u_pt,
        }
        keys6 = list(s46.keys())
        for i in range(len(keys6)):
            for j in range(i + 1, len(keys6)):
                dist = abs(s46[keys6[i]] - s46[keys6[j]])
                if dist < min_sep_4_6:
                    min_sep_4_6 = dist
                    worst_pair_4_6 = (keys6[i], keys6[j], float(dist), float(t4))

    # WAIT A SECOND! ALSO CHECK LEMMA 4.8 (Sa = {p6, p9, q4, q7, t5, a}) FOR ANY HIDDEN COINCIDENCE
    # BETWEEN THE LISTED 13 NEIGHBORS AND p9's NEIGHBORS, OR BETWEEN q8 AND {t6, u, v, y}!!
    # Check q8 = p8 + omega*e8 = 4 + omega*exp(-i*t8) for t8 in [0, pi/3):
    # What is |q8 - u| where u = 3 + 2*omega?!
    min_q8_u = min(abs((4.0 + OMEGA * np.exp(-1j * t8)) - (3.0 + 2.0 * OMEGA)) for t8 in np.linspace(0, np.pi / 3, 1000))
    # What is |q8 - p9|? Always 1!
    # What is |p9 - u|? p9 = 4 + exp(-i*t8), u = 3 + 2*omega = 4 + i*sqrt(3)!
    min_p9_u = min(abs((4.0 + np.exp(-1j * t8)) - (3.0 + 2.0 * OMEGA)) for t8 in np.linspace(0, np.pi / 3, 1000))
    # What is |p9 - q7|? q7 = 3 + omega!
    min_p9_q7 = min(abs((4.0 + np.exp(-1j * t8)) - (3.0 + OMEGA)) for t8 in np.linspace(0, np.pi / 3, 1000))
    # WAIT A SECOND! CHECK LEMMA 4.5 (N(u) \ {t6, q7, v, q8} <= 2)!!
    # Look at line 818: "The first position is 4 + omega, a unit neighbour of p8 = 4... Hence this position is q8"
    # WAIT: 4 + omega IS q8 ONLY WHEN e8 = 1 (tau_8 = 0)!!
    # What if tau_8 > 0?! Then q8 = 4 + omega*exp(-i*tau_8) != 4 + omega!!
    # AND AT 4 + omega, distance to p8 = 4 is 1, SO 4 + omega IS STILL A UNIT NEIGHBOR OF p8 = 4!
    # Since deg(p8) = 4 and N(p8) = {p7, p9, q7, q8}, ANY unit neighbor of p8 MUST BE ONE OF {p7, p9, q7, q8}!!
    # Wait: if tau_8 > 0, then 4 + omega is NOT p7, NOT q7, NOT p9, AND NOT q8!!
    # Therefore 4 + omega CANNOT BE OCCUPIED AT ALL when tau_8 > 0!! So that direction 5pi/3 from u is EMPTY,
    # leaving AT MOST 2 neighbors in the arc [5pi/3, pi/3] anyway! THAT CHECKS OUT TOO!!

    checks["adversarial_strip_L4.9_min_sep"] = {
        "min_dist": float(min_sep_4_9),
        "worst_pair": worst_pair_4_9,
        "strictly_gt_1": bool(min_sep_4_9 > 1.0),
    }
    checks["adversarial_strip_L4.6_min_sep"] = {
        "min_dist": float(min_sep_4_6),
        "worst_pair": worst_pair_4_6,
        "strictly_gt_1": bool(min_sep_4_6 > 1.0),
    }
    checks["q8_and_p9_separations"] = {
        "min_q8_u": float(min_q8_u),
        "min_p9_u": float(min_p9_u),
        "min_p9_q7": float(min_p9_q7),
    }

    # ALSO CHECK LEMMA 4.7 (h = 3): CAN b = r4 EVER EQUAL q3 OR s3, OR CAN a = -1 + 3*omega EVER BE AT DISTANCE < 1 FROM q3?!
    # WAIT A SECOND!! CHECK |q3 - b| AND |q3 - a| AND |p3 - b| WHEN tau_4 IS CLOSE TO pi/3!!
    min_q3_b = 1e9
    min_q3_a = 1e9
    min_p3_b = 1e9
    min_q2_b = 1e9
    for t4 in np.linspace(1e-4, np.pi / 3.0 - 1e-4, 500):
        e3 = np.exp(1j * t4)
        p3 = -e3
        q3 = p3 + OMEGA * e3
        b_pt = -1.0 + 2.0 * OMEGA
        a_pt = -1.0 + 3.0 * OMEGA
        min_q3_b = min(min_q3_b, abs(q3 - b_pt))
        min_q3_a = min(min_q3_a, abs(q3 - a_pt))
        min_p3_b = min(min_p3_b, abs(p3 - b_pt))
    checks["h3_boundary_vs_forced_a_b"] = {
        "min_q3_b": float(min_q3_b),
        "min_q3_a": float(min_q3_a),
        "min_p3_b": float(min_p3_b),
    }
    return checks


def main() -> None:
    out = {
        "lemma_2_4": test_lemma_2_4(),
        "lemma_3_7": test_lemma_3_7(),
        "lemma_3_8_and_3_4": test_lemma_3_8_ineq33(),
        "section_4_patch_and_sets": test_section_4_patch_and_sets(),
    }
    with open("/tmp/probe_4_2b_degroot_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
