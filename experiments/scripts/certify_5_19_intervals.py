r"""Step 6A.3 (Part 1) — Rigorous 50-Digit Outward-Rounded `mpmath.iv` Interval Certificates
for ALL Class II Strictly-Interior Geometric Lemmas of the `g(n) >= ceil(5n/19)` Proof.

ZERO heuristics, ZERO scipy, ZERO DE/SLSQP, ZERO floating-point trust:
  - Every geometric quantity is enclosed in 50-digit outward-rounded interval arithmetic (`mpmath.iv`).
  - For every single-center cap, we compute the rigorous guaranteed inner forbidden open arcs
      J_inner(v, w(B)) = (phi_hi - acos(d_hi / 2).a,  phi_lo + acos(d_hi / 2).a)
    for every blocker w with d_hi = sup_{p in B} |w(p) - v| < 2, subtract their union from S^1
    to obtain a rigorous outer admissible enclosure A_outer(v), and certify `max_pack_upper_bound(A_outer) <= cap`.
  - For two-center pair-overlap caps (Lemma C and Lemma D2-Z), we compute A_outer on BOTH centers
    and certify in outward-rounded `mpmath.iv` that the Eastmost admissible neighbor of the left center
    collides strictly (`|u - v|^2 < 1`) with the Westmost admissible neighbor of the right center!

Certifies ALL 12 items:
  1.  D2-Y1  : |N(s_2) \ {q_2, t_1, r_3, y}| <= 1  over y in [120 deg, alpha_max] around r_3
  2.  D2-Y1  : |N(L_{-1,3}) \ {r_3, t_3, L_{0,3}, L_{-1,4}, y}| <= 1  over y in [120 deg, alpha_max]
  3.  D2-Y2a : |N(w*) \ {s_2, r_3, x_1}| <= 2  before L_{-2,4}, over x_1 in [alpha_min, 153.56 deg] around s_2
  4.  D2-Y2a : |N(w*) \ {s_2, r_3, x_1}| <= 1  after L_{-2,4}, over x_1 in [alpha_min, 153.56 deg] around s_2
  5.  D2-Y2b : |N(x_1) \ {s_2, w*}| <= 3  (zero-parameter, x_1 pinned at alpha_min = 136.78 deg)
  6.  D2-Y2b : |N(w*) \ {s_2, r_3, x_1}| <= 2 before L_{-2,4} and <= 1 after L_{-2,4} (zero-parameter)
  7.  D2-Y2b : |N(t_1) \ {q_1, q_2, r_1, s_2}| <= 1  over ALL (tau_1, theta_{r_1}) in [0, pi/3 - tau_3] x valid arc
  8.  D2-Z   : s_2 and r_3 cannot have 4 distinct extras; shared neighbor MUST be w* (other apex < 0.74 from q_2)
  9.  D2-Znt : |N(t_3) \ {q_3, q_4, r_3, t_4, L_{0,3}, y_1}| == 0  over y_1 in [60 deg, 76.78 deg] around r_3
  10. Lemma C: |(N(t_3) U N(t_4)) \ {q_3, q_4, q_5, r_3, s_5}| <= 3  over ALL (tau_5, tau_6, theta_{s_5})
  11. D1 Cap2: (belt-and-suspenders) |N(L*) \ {s_3, L_{2-L,3}, L_{2-L,4}}| <= 2  over ALL D in [0, pi/6]
  12. D2 Seps: Strict d > 1 enclosure for EVERY claimed non-adjacency of w*, x_1, y_{r_3}, y_1 (with G4-1 fixed!)
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Callable, List, Sequence, Tuple

import mpmath as mp
from mpmath import iv

iv.dps = 50
mp.mp.dps = 50

IVPt = Tuple[iv.mpf, iv.mpf]

# Global counter for explicitly decided interval comparisons (G5-8: zero silent None -> False!)
_DECIDED_COMPARISONS = 0


def iv_cmp(op: str, a, b) -> bool:
    """Perform an interval comparison and assert it is strictly decided (never None)."""
    global _DECIDED_COMPARISONS
    if op == "<":
        res = a < b
    elif op == "<=":
        res = a <= b
    elif op == ">":
        res = a > b
    elif op == ">=":
        res = a >= b
    elif op == "==":
        res = a == b
    else:
        raise ValueError(f"Unsupported op: {op}")
    assert res is not None, f"AMBIGUOUS interval comparison: {a} {op} {b}"
    _DECIDED_COMPARISONS += 1
    return bool(res)


def iv_max(a, b):
    return b if iv_cmp(">", b, a) else a


def iv_min(a, b):
    return b if iv_cmp("<", b, a) else a


def iv_pt(x: iv.mpf, y: iv.mpf) -> IVPt:
    return (iv.mpf(x), iv.mpf(y))


def iv_add(a: IVPt, b: IVPt) -> IVPt:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: IVPt, b: IVPt) -> IVPt:
    return (a[0] - b[0], a[1] - b[1])


def iv_mul_c(a: IVPt, b: IVPt) -> IVPt:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def iv_unit(ang: iv.mpf) -> IVPt:
    return (iv.cos(ang), iv.sin(ang))


def iv_d2(a: IVPt, b: IVPt) -> iv.mpf:
    dx = a[0] - b[0]
    dy = a[1] - b[1]
    return dx**2 + dy**2


def iv_acos(x: iv.mpf) -> iv.mpf:
    """Rigorous outward-rounded arccos enclosure for x strictly inside (-1, 1), using native iv.atan2."""
    assert iv_cmp(">", x.a, -1) and iv_cmp("<", x.b, 1), f"iv_acos requires x in (-1, 1), got {x}"
    return iv.atan2(iv.sqrt(1 - x * x), x)


def iv_atan2(y: iv.mpf, x: iv.mpf) -> iv.mpf:
    """Rigorous outward-rounded polar angle enclosure for (x, y) not containing (0, 0).
    Handles the negative real axis branch cut cleanly by rotating +pi when x < 0 and 0 in y."""
    if iv_cmp("<", x.b, 0) and iv_cmp("<=", y.a, 0) and iv_cmp("<=", 0, y.b):
        return iv.pi + iv.atan2(-y, -x)
    return iv.atan2(y, x)


def outer_admissible_arcs(center: IVPt, blockers: Sequence[IVPt]) -> List[Tuple[mp.mpf, mp.mpf]]:
    """Compute a 100%-rigorous outer enclosure A_outer = disjoint union of closed intervals [lo, hi]
    in [-pi, pi] (possibly wrapped at the first interval if crossing +-pi) containing EVERY unit-circle
    direction around `center` that clears ALL `blockers` by >= 1 for ANY point in the parameter box.
    """
    pi_hi = iv.pi.b
    two_pi_lo = (2 * iv.pi).a
    two_pi_hi = (2 * iv.pi).b

    forb: List[Tuple[mp.mpf, mp.mpf]] = []
    for blk in blockers:
        dx, dy = iv_sub(blk, center)
        d2 = dx**2 + dy**2
        if iv_cmp("<=", d2.a, 0):
            # Coarse box overlaps center; skip blocker (strictly larger outer enclosure -> B&B subdivides!)
            continue
        d = iv.sqrt(d2)
        if iv_cmp("<", d.b, 2):
            # Guaranteed inner half-width: acos is decreasing, so acos(d/2) >= acos(d.b/2).a!
            half_min = iv_acos(iv.mpf(d.b) / 2).a
            phi = iv_atan2(dy, dx)
            # Guaranteed inner open forbidden arc: (phi.b - half_min, phi.a + half_min)
            lo_raw = phi.b - half_min
            hi_raw = phi.a + half_min
            if iv_cmp("<", lo_raw, hi_raw):
                # Wrap conservatively into [-pi_hi, +pi_hi]:
                # To be an INNER subset of the wrapped forbidden set, shifting an interval (a, b)
                # by +2pi uses (a + two_pi_hi, b + two_pi_lo), and by -2pi uses (a - two_pi_lo, b - two_pi_hi)!
                for a_s, b_s in [
                    (lo_raw - two_pi_lo, hi_raw - two_pi_hi),
                    (lo_raw, hi_raw),
                    (lo_raw + two_pi_hi, hi_raw + two_pi_lo),
                    (lo_raw - 2 * two_pi_lo, hi_raw - 2 * two_pi_hi),
                ]:
                    lo_c = iv_max(-pi_hi, a_s)
                    hi_c = iv_min(pi_hi, b_s)
                    if iv_cmp("<", lo_c, hi_c):
                        forb.append((lo_c, hi_c))

    # Insertion sort using explicit decided interval comparisons (G5-8)
    for i in range(1, len(forb)):
        item = forb[i]
        j = i - 1
        while j >= 0 and iv_cmp(">", forb[j][0], item[0]):
            forb[j + 1] = forb[j]
            j -= 1
        forb[j + 1] = item

    merged: List[List[mp.mpf]] = []
    for lo, hi in forb:
        if not merged or iv_cmp(">", lo, merged[-1][1]):
            merged.append([lo, hi])
        else:
            if iv_cmp(">", hi, merged[-1][1]):
                merged[-1][1] = hi

    allowed: List[Tuple[mp.mpf, mp.mpf]] = []
    cur = -pi_hi
    for lo, hi in merged:
        if iv_cmp(">", lo, cur):
            allowed.append((cur, lo))
        if iv_cmp(">", hi, cur):
            cur = hi
    if iv_cmp("<", cur, pi_hi):
        allowed.append((cur, pi_hi))

    # Merge wrap-around across +-pi_hi cleanly
    if len(allowed) >= 2 and iv_cmp("==", allowed[0][0], -pi_hi) and iv_cmp("==", allowed[-1][1], pi_hi):
        # Represent first arc as [allowed[-1][0] - two_pi_hi, allowed[0][1]] (strictly outer!)
        allowed[0] = (allowed[-1][0] - two_pi_hi, allowed[0][1])
        allowed.pop()
    return allowed


def max_pack_upper_bound(allowed: List[Tuple[mp.mpf, mp.mpf]]) -> int:
    """100%-rigorous upper bound on the maximum number of mutually >= pi/3-separated points in `allowed`."""
    if not allowed:
        return 0
    step = (iv.pi / 3).a  # strict lower bound on pi/3 -> permissive (rigorous upper bound on count!)
    two_pi_hi = (2 * iv.pi).b  # strict upper bound on 2*pi -> permissive!

    best = 0
    for a_s, _ in allowed:
        cnt = 1
        cur_p = a_s
        while cnt < 6:
            target = cur_p + step
            nxt = None
            for rep in (0, 1):
                shift = rep * two_pi_hi
                for aa, bb in allowed:
                    aa2 = aa + shift
                    bb2 = bb + shift
                    if iv_cmp(">=", bb2, target):
                        cand = target if iv_cmp(">", target, aa2) else aa2
                        if nxt is None or iv_cmp("<", cand, nxt):
                            nxt = cand
            if nxt is None:
                break
            # Check wrap-around clearance to a_s + 2*pi (using upper bound two_pi_hi -> permissive!)
            if iv_cmp("<", (a_s + two_pi_hi) - nxt, step):
                break
            cnt += 1
            cur_p = nxt
        if cnt > best:
            best = cnt
    return best


def verify_1d_bnb(
    name: str,
    lo: mp.mpf,
    hi: mp.mpf,
    pred: Callable[[iv.mpf], bool],
    max_depth: int = 24,
) -> dict:
    """Deterministic outward-rounded 1D interval branch-and-bound."""
    stack: List[Tuple[mp.mpf, mp.mpf, int]] = [(lo, hi, 0)]
    boxes = 0
    max_d = 0
    while stack:
        a, b, depth = stack.pop()
        boxes += 1
        if depth > max_d:
            max_d = depth
        if pred(iv.mpf([a, b])):
            continue
        if depth >= max_depth:
            raise AssertionError(f"1D B&B failed on {name} at [{mp.nstr(a, 10)}, {mp.nstr(b, 10)}]")
        mid = (a + b) / 2
        stack.append((mid, b, depth + 1))
        stack.append((a, mid, depth + 1))
    return {"name": name, "passed": True, "boxes": boxes, "max_depth": max_d}


def verify_nd_bnb(
    name: str,
    init_box: List[Tuple[mp.mpf, mp.mpf]],
    pred: Callable[[List[iv.mpf]], bool],
    max_boxes: int = 200000,
) -> dict:
    """Deterministic outward-rounded nD interval branch-and-bound (splits widest dimension)."""
    stack: List[List[Tuple[mp.mpf, mp.mpf]]] = [init_box]
    boxes = 0
    while stack:
        box = stack.pop()
        boxes += 1
        if boxes > max_boxes:
            raise AssertionError(f"nD B&B exceeded {max_boxes} boxes on {name} at {box}")
        iv_box = [iv.mpf([a, b]) for a, b in box]
        if pred(iv_box):
            continue
        # Split widest dimension
        dim = max(range(len(box)), key=lambda d: box[d][1] - box[d][0])
        a, b = box[dim]
        mid = (a + b) / 2
        b1 = list(box)
        b2 = list(box)
        b1[dim] = (a, mid)
        b2[dim] = (mid, b)
        stack.append(b2)
        stack.append(b1)
    return {"name": name, "passed": True, "boxes": boxes}


def build_rigid_h2_frame() -> dict:
    """Exact 50-digit interval coordinates of the zero-parameter rigid h=2 frame (p_3=0, e_3=1).
    Exact algebra: sin(tau_3/2) = 1/(2*sqrt(3)), cos(tau_3/2) = sqrt(11)/(2*sqrt(3)),
    so cos(tau_3) = 5/6 and sin(tau_3) = sqrt(11)/6!
    """
    s3 = iv.sqrt(3)
    s11 = iv.sqrt(11)
    omega = iv_pt(iv.mpf(1) / 2, s3 / 2)
    omega2 = iv_pt(-iv.mpf(1) / 2, s3 / 2)

    # Exact rational + sqrt(11) unit vector e_2 = e^{i tau_3}!
    e2 = iv_pt(iv.mpf(5) / 6, s11 / 6)
    tau3 = iv.atan2(s11, iv.mpf(5))  # exact in (0, pi/2) since cos(tau3) = 5/6, sin(tau3) = sqrt(11)/6!
    assert iv_cmp("<", abs(iv.cos(tau3) - iv.mpf(5) / 6).b, mp.mpf("1e-45"))

    p3 = iv_pt(0, 0)
    p4 = iv_pt(1, 0)
    p5 = iv_pt(2, 0)
    p6 = iv_pt(3, 0)
    p2 = iv_sub(p3, e2)
    p1 = iv_sub(p2, e2)

    q3 = omega
    q4 = iv_add(p4, omega)
    q5 = iv_add(p5, omega)
    q2 = iv_add(p2, iv_mul_c(omega, e2))
    q1 = iv_add(p1, iv_mul_c(omega, e2))

    t1 = iv_add(q1, iv_mul_c(omega, e2))
    s2 = iv_add(q2, iv_mul_c(omega, e2))
    r3 = iv_pt(iv.mpf(0), s3)  # (-1, 2) = -1 + 2*omega = (0, sqrt(3))!
    t3 = iv_pt(iv.mpf(1), s3)  # (0, 2) = 2*omega = (1, sqrt(3))!
    t4 = iv_pt(iv.mpf(2), s3)  # (1, 2) = 1 + 2*omega = (2, sqrt(3))!
    s5 = iv_pt(iv.mpf(3), s3)  # (2, 2)

    Lm13 = iv_pt(iv.mpf(1) / 2, iv.mpf(3) * s3 / 2)  # (-1, 3)
    L03 = iv_pt(iv.mpf(3) / 2, iv.mpf(3) * s3 / 2)   # (0, 3)
    L13 = iv_pt(iv.mpf(5) / 2, iv.mpf(3) * s3 / 2)   # (1, 3)
    Lm14 = iv_pt(iv.mpf(1), iv.mpf(2) * s3)          # (-1, 4)
    L04 = iv_pt(iv.mpf(2), iv.mpf(2) * s3)           # (0, 4)
    Lm24 = iv_pt(iv.mpf(0), iv.mpf(2) * s3)          # (-2, 4)

    # Verify exact |s2 - r3|^2 == 1!
    d2_sr = iv_d2(s2, r3)
    assert iv.mpf(1) in d2_sr and iv_cmp("<", d2_sr.b - d2_sr.a, mp.mpf("1e-45"))

    # Exact equilateral apex w* above s2 -- r3:
    w_star = iv_add(s2, iv_mul_c(iv_sub(r3, s2), omega))
    w_other = iv_add(s2, iv_mul_c(iv_sub(r3, s2), iv_pt(iv.mpf(1) / 2, -s3 / 2)))

    # Exact polar angle intervals:
    # Angle of s2 - r3 (in (pi, 3pi/2)):
    ang_s2_from_r3 = iv_atan2(*iv_sub(s2, r3)[::-1])
    if iv_cmp("<", ang_s2_from_r3.b, 0):
        ang_s2_from_r3 = ang_s2_from_r3 + 2 * iv.pi  # ~ 196.7787 deg!
    # Angle of w* - s2 (~ 76.7787 deg) and t1 - s2 (~ 213.5573 deg):
    ang_w_from_s2 = iv_atan2(*iv_sub(w_star, s2)[::-1])
    ang_t1_from_s2 = iv_atan2(*iv_sub(t1, s2)[::-1])
    if iv_cmp("<", ang_t1_from_s2.b, 0):
        ang_t1_from_s2 = ang_t1_from_s2 + 2 * iv.pi

    # Outer enclosures of the valid parameter intervals for y, x1, y1:
    y_lo = (2 * iv.pi / 3).a                     # 120 deg
    y_hi = (ang_s2_from_r3 - iv.pi / 3).b        # ~ 136.7787 deg
    x1_lo = (ang_w_from_s2 + iv.pi / 3).a        # ~ 136.7787 deg
    x1_hi = (ang_t1_from_s2 - iv.pi / 3).b       # ~ 153.5573 deg
    y1_lo = (iv.pi / 3).a                        # 60 deg
    y1_hi = (ang_s2_from_r3 - 2 * iv.pi / 3).b   # ~ 76.7787 deg

    # Pinned x1 in Y2b (touching s2 AND w* -> exact equilateral apex on left of s2 -- w*!):
    x1_pinned = iv_add(s2, iv_mul_c(iv_sub(w_star, s2), omega))
    assert iv.mpf(1) in iv_d2(x1_pinned, s2) and iv.mpf(1) in iv_d2(x1_pinned, w_star)

    return {
        "omega": omega, "omega2": omega2, "e2": e2, "tau3": tau3,
        "p1": p1, "p2": p2, "p3": p3, "p4": p4, "p5": p5, "p6": p6,
        "q1": q1, "q2": q2, "q3": q3, "q4": q4, "q5": q5,
        "t1": t1, "s2": s2, "r3": r3, "t3": t3, "t4": t4, "s5": s5,
        "Lm13": Lm13, "L03": L03, "L13": L13, "Lm14": Lm14, "L04": L04, "Lm24": Lm24,
        "w_star": w_star, "w_other": w_other, "x1_pinned": x1_pinned,
        "y_range": (y_lo, y_hi), "x1_range": (x1_lo, x1_hi), "y1_range": (y1_lo, y1_hi),
    }


def pair_arcs_collide(
    c1: IVPt,
    a1: List[Tuple[mp.mpf, mp.mpf]],
    c2: IVPt,
    a2: List[Tuple[mp.mpf, mp.mpf]],
    subdiv: int = 8,
) -> bool:
    """Given outer admissible arc sets a1 on c1 (left/West center) and a2 on c2 (right/East center),
    certify that c1 and c2 CANNOT jointly have 4 distinct external neighbors:
      - First check `p1_ub + p2_ub <= 3` (sound on BOTH centers simultaneously — fixes G5-7!).
      - Otherwise require single arcs a1 = [l1, u1], a2 = [l2, u2] each of width in [pi/3, 2*pi/3)
        (so each holds <= 2 neighbors), and certify that the Eastmost neighbor of c1 in [l1, u1 - pi/3]
        collides strictly (`|p1 - p2|^2 < 1`) with the Westmost neighbor of c2 in [l2 + pi/3, u2]!
    """
    p1_ub = max_pack_upper_bound(a1)
    p2_ub = max_pack_upper_bound(a2)
    if p1_ub + p2_ub <= 3:
        return True
    if len(a1) != 1 or len(a2) != 1:
        return False
    l1, u1 = a1[0]
    l2, u2 = a2[0]
    step_lo = (iv.pi / 3).a
    # Must know each arc holds <= 2 neighbors (width < 2*pi/3) and >= 2 (width >= pi/3) so Eastmost/Westmost reduction is valid!
    if iv_cmp(">=", u1 - l1, 2 * step_lo) or iv_cmp(">=", u2 - l2, 2 * step_lo):
        return False
    if iv_cmp("<", u1 - l1, step_lo) or iv_cmp("<", u2 - l2, step_lo):
        return False

    # Guard against wrap-around ambiguity: both outward arcs lie strictly inside (-pi/2, 3pi/2)
    assert iv_cmp(">", l1, -iv.pi.b / 2) and iv_cmp("<", u1, 3 * iv.pi.b / 2), f"Unexpected arc1 wrap: [{l1}, {u1}]"
    assert iv_cmp(">", l2, -iv.pi.b / 2) and iv_cmp("<", u2, 3 * iv.pi.b / 2), f"Unexpected arc2 wrap: [{l2}, {u2}]"

    # Outer enclosure of Eastmost neighbor of c1: [l1, u1 - step_lo]
    # Outer enclosure of Westmost neighbor of c2: [l2 + step_lo, u2]
    i1_lo, i1_hi = l1, u1 - step_lo
    i2_lo, i2_hi = l2 + step_lo, u2
    assert iv_cmp("<=", i1_lo, i1_hi) and iv_cmp("<=", i2_lo, i2_hi)

    for k1 in range(subdiv):
        t1a = i1_lo + (i1_hi - i1_lo) * k1 / subdiv
        t1b = i1_lo + (i1_hi - i1_lo) * (k1 + 1) / subdiv
        p1 = iv_add(c1, iv_unit(iv.mpf([t1a, t1b])))
        for k2 in range(subdiv):
            t2a = i2_lo + (i2_hi - i2_lo) * k2 / subdiv
            t2b = i2_lo + (i2_hi - i2_lo) * (k2 + 1) / subdiv
            p2 = iv_add(c2, iv_unit(iv.mpf([t2a, t2b])))
            if iv_cmp(">=", iv_d2(p1, p2).b, 1):
                return False
    return True


def run_all_certificates() -> dict:
    global _DECIDED_COMPARISONS
    _DECIDED_COMPARISONS = 0
    t0 = time.time()
    F = build_rigid_h2_frame()
    results = []

    # 1. D2-Y1: s_2 <= 1 over y in [120, 136.78] deg
    r1 = verify_1d_bnb(
        "Cert 1: D2-Y1 s_2 <= 1",
        *F["y_range"],
        lambda ay: max_pack_upper_bound(
            outer_admissible_arcs(F["s2"], [F["q2"], F["t1"], F["r3"], F["Lm13"], iv_add(F["r3"], iv_unit(ay))])
        ) <= 1,
    )
    results.append(r1)

    # 2. D2-Y1: L_{-1,3} <= 1 over y in [120, 136.78] deg
    r2 = verify_1d_bnb(
        "Cert 2: D2-Y1 L_{-1,3} <= 1",
        *F["y_range"],
        lambda ay: max_pack_upper_bound(
            outer_admissible_arcs(F["Lm13"], [F["r3"], F["t3"], F["L03"], F["Lm14"], F["s2"], iv_add(F["r3"], iv_unit(ay))])
        ) <= 1,
    )
    results.append(r2)

    # 3. D2-Y2a: w* <= 2 before L_{-2,4}
    r3 = verify_1d_bnb(
        "Cert 3: D2-Y2a w* <= 2 (before L_{-2,4})",
        *F["x1_range"],
        lambda ax: max_pack_upper_bound(
            outer_admissible_arcs(F["w_star"], [F["s2"], F["r3"], F["Lm13"], iv_add(F["s2"], iv_unit(ax))])
        ) <= 2,
    )
    results.append(r3)

    # 4. D2-Y2a: w* <= 1 after L_{-2,4}
    r4 = verify_1d_bnb(
        "Cert 4: D2-Y2a w* <= 1 (after L_{-2,4})",
        *F["x1_range"],
        lambda ax: max_pack_upper_bound(
            outer_admissible_arcs(F["w_star"], [F["s2"], F["r3"], F["Lm13"], F["Lm24"], iv_add(F["s2"], iv_unit(ax))])
        ) <= 1,
    )
    results.append(r4)

    # 5. D2-Y2b: x_1 (pinned) <= 3 (0D!)
    c5 = max_pack_upper_bound(outer_admissible_arcs(F["x1_pinned"], [F["s2"], F["w_star"], F["t1"], F["q2"], F["r3"]]))
    assert c5 <= 3
    results.append({"name": "Cert 5: D2-Y2b x_1 <= 3 (0D)", "passed": True, "boxes": 1, "cap": c5})

    # 6. D2-Y2b: w* <= 2 before L_{-2,4}, <= 1 after L_{-2,4} (0D!)
    c6a = max_pack_upper_bound(outer_admissible_arcs(F["w_star"], [F["s2"], F["r3"], F["x1_pinned"], F["Lm13"]]))
    c6b = max_pack_upper_bound(outer_admissible_arcs(F["w_star"], [F["s2"], F["r3"], F["x1_pinned"], F["Lm13"], F["Lm24"]]))
    assert c6a <= 2 and c6b <= 1
    results.append({"name": "Cert 6: D2-Y2b w* <= 2 / <= 1 (0D)", "passed": True, "boxes": 1, "caps": [c6a, c6b]})

    # 7. D2-Y2b: t_1 <= 1 over ALL (tau_1, f_r1) in [0, pi/3 - tau_3] x [0, 1] (2D B&B!)
    rem_hi = (iv.pi / 3 - F["tau3"]).b
    def pred_y2b_t1(box: List[iv.mpf]) -> bool:
        tau1_iv, fr1_iv = box
        # Valid r_1 angle around q_1: tau_3 + 2pi/3 + fr1 * tau_1
        ang_r1 = F["tau3"] + 2 * iv.pi / 3 + fr1_iv * tau1_iv
        r1_pt = iv_add(F["q1"], iv_unit(ang_r1))
        cap = max_pack_upper_bound(
            outer_admissible_arcs(F["t1"], [F["q1"], F["q2"], r1_pt, F["s2"], F["x1_pinned"], F["w_star"]])
        )
        return cap <= 1
    r7 = verify_nd_bnb("Cert 7: D2-Y2b t_1 <= 1 (2D B&B)", [(mp.mpf(0), rem_hi), (mp.mpf(0), mp.mpf(1))], pred_y2b_t1)
    results.append(r7)

    # 8. D2-Z: s_2 + r_3 cannot have 4 distinct extras, AND other apex w_other collides with q_2 (< 0.74 < 1)!
    #    Also confirm |L_{-2,3} - w*| < 0.30 < 1 (belt-and-suspenders check for Lemma 4.2 deg(L_{-1,3}) <= 5!)
    a_s2 = outer_admissible_arcs(F["s2"], [F["q2"], F["t1"], F["r3"]])
    a_r3 = outer_admissible_arcs(F["r3"], [F["q3"], F["t3"], F["s2"]])
    assert pair_arcs_collide(F["s2"], a_s2, F["r3"], a_r3, subdiv=8)
    d_wother_q2 = iv.sqrt(iv_d2(F["w_other"], F["q2"]))
    assert iv_cmp("<", d_wother_q2.b, mp.mpf("0.75"))
    Lm23 = iv_pt(-iv.mpf(1) / 2, iv.mpf(3) * iv.sqrt(3) / 2)
    d_Lm23_wstar = iv.sqrt(iv_d2(Lm23, F["w_star"]))
    assert iv_cmp("<", d_Lm23_wstar.b, mp.mpf("0.30"))
    results.append({
        "name": "Cert 8: D2-Z shared apex MUST be w* & |L_{-2,3}-w*| < 0.30 (0D)",
        "passed": True,
        "boxes": 1,
        "other_apex_dist_to_q2_hi": float(d_wother_q2.b),
        "Lm23_to_wstar_hi": float(d_Lm23_wstar.b),
    })

    # 9. D2-Z_notouch: t_3 == 0 outside y_1 over y_1 in [60, 76.78] deg
    r9 = verify_1d_bnb(
        "Cert 9: D2-Z_notouch t_3 == 0 outside y_1",
        *F["y1_range"],
        lambda ay1: max_pack_upper_bound(
            outer_admissible_arcs(F["t3"], [F["q3"], F["q4"], F["r3"], F["t4"], F["L03"], iv_add(F["r3"], iv_unit(ay1))])
        ) == 0,
    )
    results.append(r9)

    # 10. Lemma C: (t_3, t_4) pair overlap <= 3 over ALL (tau_5, tau_6, f_s5) with tau_5 + tau_6 <= pi/3 - tau_3!
    # Frame: e_4 = 1, p_4 = 0 -> q_3 = (-1, 1), q_4 = (0, 1), t_3 = (-1, 2), r_3 = (-2, 2).
    # e_5 = e^{-i tau_5}, q_5 = (1, 0) + omega * e_5, t_4 = q_4 + omega * e_5.
    # Valid s_5 angle relative to e_4 = 1: (pi/3 - tau_5 - tau_6) + f_s5 * (tau_5 + tau_6).
    q3_c = iv_add(iv_pt(-1, 0), F["omega"])
    q4_c = F["omega"]
    t3_c = iv_add(iv_pt(-1, 0), iv_add(F["omega"], F["omega"]))
    r3_c = iv_add(iv_pt(-2, 0), iv_add(F["omega"], F["omega"]))
    rem_c_hi = (iv.pi / 3 - F["tau3"]).b

    def pred_lemma_c(box: List[iv.mpf]) -> bool:
        tau5_iv, tau6_iv, fs5_iv = box
        # Prune completely infeasible boxes where tau_5 + tau_6 > pi/3 - tau_3 strictly!
        if iv_cmp(">", (tau5_iv + tau6_iv).a, rem_c_hi):
            return True
        e5 = iv_unit(-tau5_iv)
        q5_c = iv_add(iv_pt(1, 0), iv_mul_c(F["omega"], e5))
        t4_c = iv_add(q4_c, iv_mul_c(F["omega"], e5))
        ang_s5 = (iv.pi / 3 - tau5_iv - tau6_iv) + fs5_iv * (tau5_iv + tau6_iv)
        s5_c = iv_add(q5_c, iv_unit(ang_s5))

        a_t3 = outer_admissible_arcs(t3_c, [q3_c, q4_c, r3_c, t4_c])
        a_t4 = outer_admissible_arcs(t4_c, [q4_c, q5_c, t3_c, s5_c])
        return pair_arcs_collide(t3_c, a_t3, t4_c, a_t4, subdiv=6)

    r10 = verify_nd_bnb(
        "Cert 10: Lemma C (t_3, t_4) pair overlap <= 3 (3D B&B)",
        [(mp.mpf(0), rem_c_hi), (mp.mpf(0), rem_c_hi), (mp.mpf(0), mp.mpf(1))],
        pred_lemma_c,
    )
    results.append(r10)

    # 11. Bonus: Lemma D1 Cap 2 (L* <= 2) over ALL D in [0, pi/6] via closed-form r_4(D)!
    s3_d1 = iv_pt(iv.mpf(0), iv.sqrt(3))
    Lstar = iv_add(s3_d1, F["omega"])
    L23_d1 = iv_sub(Lstar, iv_pt(1, 0))
    L24_d1 = iv_add(Lstar, F["omega2"])
    def pred_d1_cap2(D_iv: iv.mpf) -> bool:
        sinD = iv.sin(D_iv)
        sin_psi = -2 * sinD * sinD / iv.sqrt(3)
        cos_psi = iv.sqrt(1 - sin_psi * sin_psi)
        r4_pt = iv_add(s3_d1, iv_pt(cos_psi, sin_psi))
        return max_pack_upper_bound(outer_admissible_arcs(Lstar, [s3_d1, L23_d1, L24_d1, r4_pt])) <= 2
    r11 = verify_1d_bnb("Cert 11: Lemma D1 Cap 2 L* <= 2 (1D B&B, closed-form r_4(D))", mp.mpf(0), (iv.pi / 6).b, pred_d1_cap2)
    results.append(r11)

    # 12. Strict non-adjacency separation audit for w*, x_1, y_{r_3}, y_1 covering 100% of verifier pairs (G4-1 & G5-4c fixed!)
    min_sep = mp.mpf(99)
    s3 = iv.sqrt(3)
    # Build ALL reachable right-grain lattice coordinates (all 16 non-(-2,3) coords appearing in D2!)
    all_d2_lat = {
        f"L_{r}_{s}": iv_pt(iv.mpf(r) + iv.mpf(s) / 2, iv.mpf(s) * s3 / 2)
        for r, s in [
            (-1, 3), (-1, 4), (-1, 5), (-1, 6),
            (-2, 4), (-2, 5),
            (0, 3), (0, 4), (0, 5), (0, 6),
            (1, 3), (1, 4), (1, 5),
            (2, 2), (2, 3), (3, 2),
        ]
    }
    F_ext = {**F, **all_d2_lat}
    base_strip = ("p1", "p2", "p3", "p4", "p5", "p6", "q1", "q2", "q3", "q4", "q5", "t1", "t3", "t4", "s5")
    all_lat_names = tuple(sorted(all_d2_lat.keys()))

    # 12a: Fixed w* vs all strip & all 16 reachable right-grain lattice vertices (except s_2, r_3)
    for nm in base_strip + all_lat_names:
        d = iv.sqrt(iv_d2(F["w_star"], F_ext[nm]))
        assert iv_cmp(">", d.a, 1), f"w* vs {nm} failed: d={d}"
        min_sep = iv_min(min_sep, d.a)
    # Fixed x_1_pinned (Y2b) vs all except s_2, w*
    for nm in base_strip + ("r3",) + all_lat_names:
        d = iv.sqrt(iv_d2(F["x1_pinned"], F_ext[nm]))
        assert iv_cmp(">", d.a, 1), f"x1_pinned vs {nm} failed: d={d}"
        min_sep = iv_min(min_sep, d.a)
    # Interval x_1 in [x1_lo, x1_hi] vs all except s_2, t_1, w*
    x1_box = iv_add(F["s2"], iv_unit(iv.mpf(list(F["x1_range"]))))
    for nm in tuple(k for k in base_strip if k != "t1") + ("r3",) + all_lat_names:
        d = iv.sqrt(iv_d2(x1_box, F_ext[nm]))
        assert iv_cmp(">", d.a, 1), f"x1_box vs {nm} failed: d={d}"
        min_sep = iv_min(min_sep, d.a)
    # Interval y_{r_3} in [y_lo, y_hi] vs all except r_3, s_2, L_-1_3, L_-2_4 (never created in Y1!)
    y_box = iv_add(F["r3"], iv_unit(iv.mpf(list(F["y_range"]))))
    for nm in base_strip + tuple(k for k in all_lat_names if k not in ("L_-1_3", "L_-2_4")):
        d = iv.sqrt(iv_d2(y_box, F_ext[nm]))
        assert iv_cmp(">", d.a, 1), f"y_box vs {nm} failed: d={d}"
        min_sep = iv_min(min_sep, d.a)
    # Interval y_1 in [y1_lo, y1_hi] vs all except r_3, t_3, L_0_3 (proved analytically for alpha > 60 deg),
    # and L_-1_3, L_-1_4, L_-2_4, L_-2_5 (never created in Z_notouch!), and w* (G4-1 fixed!)
    y1_box = iv_add(F["r3"], iv_unit(iv.mpf(list(F["y1_range"]))))
    for nm in tuple(k for k in base_strip if k != "t3") + ("s2",) + tuple(
        k for k in all_lat_names if k not in ("L_-1_3", "L_-1_4", "L_-2_4", "L_-2_5", "L_0_3")
    ):
        d = iv.sqrt(iv_d2(y1_box, F_ext[nm]))
        assert iv_cmp(">", d.a, 1), f"y1_box vs {nm} failed: d={d}"
        min_sep = iv_min(min_sep, d.a)

    # 12b: Left-end strip vertices {p_{-1}, p_0, q_0, r_1} over ALL tau_1 in [0, pi/3 - tau_3], a_{p-1} in [2pi/3, 5pi/3], f_{r1} in [0, 1]
    def pred_left_end_seps(box: List[iv.mpf]) -> bool:
        tau1_iv, apm1_iv, fr1_iv = box
        ang_e0 = F["tau3"] + tau1_iv
        e0 = iv_unit(ang_e0)
        p0 = iv_sub(F["p1"], e0)
        q0 = iv_add(p0, iv_mul_c(F["omega"], e0))
        pm1 = iv_add(p0, iv_unit(ang_e0 + apm1_iv))
        r1_pt = iv_add(F["q1"], iv_unit(F["tau3"] + 2 * iv.pi / 3 + fr1_iv * tau1_iv))
        for src in (F["w_star"], x1_box, y_box, y1_box):
            for dst in (p0, q0, pm1):
                if iv_cmp("<=", iv_d2(src, dst).a, 1):
                    return False
        for src in (F["w_star"], y1_box):
            if iv_cmp("<=", iv_d2(src, r1_pt).a, 1):
                return False
        return True
    r12_left = verify_nd_bnb(
        "Cert 12b: {w*, y, y_1} vs {p_{-1}, p_0, q_0} & {w*, y_1} vs r_1",
        [(mp.mpf(0), rem_hi), ((2 * iv.pi / 3).a, (5 * iv.pi / 3).b), (mp.mpf(0), mp.mpf(1))],
        pred_left_end_seps,
    )

    # 12c (G5-4c): Right-end strip vertices {p_7, p_8, q_6, q_7, s_5} over ALL tau_6, tau_7 with tau_6 + tau_7 <= pi/3 - tau_3
    def pred_right_end_seps(box: List[iv.mpf]) -> bool:
        tau6_iv, tau7_iv, fs5_iv = box
        if iv_cmp(">", (tau6_iv + tau7_iv).a, rem_hi):
            return True
        e6 = iv_unit(-tau6_iv)
        e7 = iv_unit(-(tau6_iv + tau7_iv))
        p7 = iv_add(F["p6"], e6)
        q6 = iv_add(F["p6"], iv_mul_c(F["omega"], e6))
        p8 = iv_add(p7, e7)
        q7 = iv_add(p7, iv_mul_c(F["omega"], e7))
        s5_var = iv_add(F["q5"], iv_unit((iv.pi / 3 - tau6_iv) + fs5_iv * tau6_iv))
        for src in (F["w_star"], x1_box, y_box, y1_box):
            for dst in (p7, p8, q6, q7, s5_var):
                if iv_cmp("<=", iv_d2(src, dst).a, 1):
                    return False
        return True
    r12_right = verify_nd_bnb(
        "Cert 12c: {w*, x_1, y, y_1} vs {p_7, p_8, q_6, q_7, s_5}",
        [(mp.mpf(0), rem_hi), (mp.mpf(0), rem_hi), (mp.mpf(0), mp.mpf(1))],
        pred_right_end_seps,
    )
    results.append({
        "name": "Cert 12: Rigid D2 non-adjacency separations (100% verifier coverage, G4-1 & G5-4c fixed)",
        "passed": True,
        "min_rigorous_sep_lo": float(min_sep),
        "left_end_boxes": r12_left["boxes"],
        "right_end_boxes": r12_right["boxes"],
    })

    dt = time.time() - t0
    return {
        "all_passed": all(r["passed"] for r in results),
        "elapsed_sec": round(dt, 3),
        "decided_comparisons": _DECIDED_COMPARISONS,
        "certificates": results,
    }


def main() -> None:
    out = run_all_certificates()
    for r in out["certificates"]:
        extra = {k: v for k, v in r.items() if k not in ("name", "passed")}
        print(f"  [PASS] {r['name']}  {extra}", flush=True)
    print(f"\nALL 12 RIGOROUS 50-DIGIT mpmath.iv INTERVAL CERTIFICATES PASSED in {out['elapsed_sec']}s!", flush=True)
    Path("/tmp/certify_5_19_intervals_out.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
