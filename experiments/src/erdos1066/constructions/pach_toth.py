"""Pach & Tóth (1996) 5/16 block B16 (exact Q(sqrt3, sqrtDelta) strip + 50-digit k=16..20 rings)
plus combinatorial reference blocks B13 (4/13 frustrated ideal) and B14 (L=3 spine).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

import mpmath as mp

from ..combinatorics import compute_transfer_matrix
from ..fields import QSqrt3, QuadExtQSqrt3


@dataclass(frozen=True)
class BlockSpec:
    """Declarative combinatorial specification of a 2-port chain block."""

    name: str
    vertex_names: Tuple[str, ...]
    internal_edges: Tuple[Tuple[int, int], ...]
    # Interface edges: (prev_port_idx, block_vertex_idx), where prev_port 0 = q_prev, 1 = p_prev
    interface_edges_same: Tuple[Tuple[int, int], ...]
    # Output ports: (q_out_idx, p_out_idx)
    output_ports: Tuple[int, int]

    @property
    def n(self) -> int:
        return len(self.vertex_names)

    @property
    def interface_edges_opp(self) -> Tuple[Tuple[int, int], ...]:
        """Opposite (flipped) orientation swaps predecessor ports q_prev <-> p_prev."""
        return tuple((1 - pin, bv) for pin, bv in self.interface_edges_same)

    def transfer_matrices(self) -> Tuple[list[list[int]], list[list[int]]]:
        t_same = compute_transfer_matrix(
            self.n, self.internal_edges, self.output_ports, self.interface_edges_same, num_input_ports=2
        )
        t_opp = compute_transfer_matrix(
            self.n, self.internal_edges, self.output_ports, self.interface_edges_opp, num_input_ports=2
        )
        return t_same, t_opp


def _make_b16_spec() -> BlockSpec:
    names = (
        "b",
        "r",
        "a",
        "c1",
        "c2",
        "c3",
        "c4",
        "t1",
        "t2",
        "p1",
        "u1",
        "u2",
        "w",
        "v1",
        "v2",
        "q1",
    )
    idx = {nm: i for i, nm in enumerate(names)}
    internal_named = [
        # Spine internal (a-r-b) + second column (c1-c2-c3-c4) + diagonals
        ("b", "r"),
        ("r", "a"),
        ("c1", "c2"),
        ("c2", "c3"),
        ("c3", "c4"),
        ("b", "c1"),
        ("b", "c2"),
        ("r", "c2"),
        ("r", "c3"),
        ("a", "c3"),
        ("a", "c4"),
        # Top rhombus (c4, t1, t2, p1)
        ("c4", "t1"),
        ("c4", "t2"),
        ("t1", "t2"),
        ("t1", "p1"),
        ("t2", "p1"),
        # Bottom rhombus 1 (c1, u1, u2, w)
        ("c1", "u1"),
        ("c1", "u2"),
        ("u1", "u2"),
        ("u1", "w"),
        ("u2", "w"),
        # Bottom rhombus 2 (w, v1, v2, q1)
        ("w", "v1"),
        ("w", "v2"),
        ("v1", "v2"),
        ("v1", "q1"),
        ("v2", "q1"),
    ]
    internal = tuple(sorted((min(idx[u], idx[v]), max(idx[u], idx[v])) for u, v in internal_named))
    # Interface from predecessor (port 0 = q0, port 1 = p0)
    interface = (
        (0, idx["b"]),
        (0, idx["c1"]),
        (1, idx["a"]),
        (1, idx["c4"]),
    )
    return BlockSpec(
        name="B16 (Pach-Toth 1996)",
        vertex_names=names,
        internal_edges=internal,
        interface_edges_same=interface,
        output_ports=(idx["q1"], idx["p1"]),
    )


def _make_b13_spec() -> BlockSpec:
    """Combinatorial 13-vertex frustrated ideal (B16 with 2nd bottom rhombus contracted: q1 = w)."""
    names = ("b", "r", "a", "c1", "c2", "c3", "c4", "t1", "t2", "p1", "u1", "u2", "q1")
    idx = {nm: i for i, nm in enumerate(names)}
    internal_named = [
        ("b", "r"),
        ("r", "a"),
        ("c1", "c2"),
        ("c2", "c3"),
        ("c3", "c4"),
        ("b", "c1"),
        ("b", "c2"),
        ("r", "c2"),
        ("r", "c3"),
        ("a", "c3"),
        ("a", "c4"),
        ("c4", "t1"),
        ("c4", "t2"),
        ("t1", "t2"),
        ("t1", "p1"),
        ("t2", "p1"),
        ("c1", "u1"),
        ("c1", "u2"),
        ("u1", "u2"),
        ("u1", "q1"),
        ("u2", "q1"),
    ]
    internal = tuple(sorted((min(idx[u], idx[v]), max(idx[u], idx[v])) for u, v in internal_named))
    interface = ((0, idx["b"]), (0, idx["c1"]), (1, idx["a"]), (1, idx["c4"]))
    return BlockSpec(
        name="B13 (Frustrated 4/13 ideal)",
        vertex_names=names,
        internal_edges=internal,
        interface_edges_same=interface,
        output_ports=(idx["q1"], idx["p1"]),
    )


def _make_b14_spec() -> BlockSpec:
    """Shortened L=3 spine 14-vertex block (5-core + 1 top rhombus + 2 bottom rhombi)."""
    names = ("b", "a", "c1", "c2", "c3", "t1", "t2", "p1", "u1", "u2", "w", "v1", "v2", "q1")
    idx = {nm: i for i, nm in enumerate(names)}
    internal_named = [
        ("b", "a"),
        ("c1", "c2"),
        ("c2", "c3"),
        ("b", "c1"),
        ("b", "c2"),
        ("a", "c2"),
        ("a", "c3"),
        ("c3", "t1"),
        ("c3", "t2"),
        ("t1", "t2"),
        ("t1", "p1"),
        ("t2", "p1"),
        ("c1", "u1"),
        ("c1", "u2"),
        ("u1", "u2"),
        ("u1", "w"),
        ("u2", "w"),
        ("w", "v1"),
        ("w", "v2"),
        ("v1", "v2"),
        ("v1", "q1"),
        ("v2", "q1"),
    ]
    internal = tuple(sorted((min(idx[u], idx[v]), max(idx[u], idx[v])) for u, v in internal_named))
    interface = ((0, idx["b"]), (0, idx["c1"]), (1, idx["a"]), (1, idx["c3"]))
    return BlockSpec(
        name="B14 (Shortened L=3 spine)",
        vertex_names=names,
        internal_edges=internal,
        interface_edges_same=interface,
        output_ports=(idx["q1"], idx["p1"]),
    )


B16_SPEC = _make_b16_spec()
B13_SPEC = _make_b13_spec()
B14_SPEC = _make_b14_spec()


def build_combinatorial_chain(
    spec: BlockSpec,
    orientation_word: Sequence[int],
    closed: bool = True,
) -> Tuple[int, list[Tuple[int, int]]]:
    """Build exact combinatorial graph of k chained blocks.

    `orientation_word[i]`: 0 for same orientation, 1 for opposite (flipped) orientation
    on the interface from block i-1 into block i.
    - If `closed=True`: k*spec.n vertices, cyclic wrap from block k-1 into block 0.
    - If `closed=False`: k*spec.n vertices, block 0 has NO predecessor interface (free O_k).
    """
    k = len(orientation_word)
    n_total = k * spec.n
    edges: set[Tuple[int, int]] = set()
    q_out, p_out = spec.output_ports

    for i in range(k):
        off = i * spec.n
        for u, v in spec.internal_edges:
            edges.add((off + u, off + v))
        if i > 0 or closed:
            prev_off = ((i - 1) % k) * spec.n
            prev_ports = (prev_off + q_out, prev_off + p_out)
            if_edges = spec.interface_edges_opp if orientation_word[i] else spec.interface_edges_same
            for pin, bv in if_edges:
                a, b = prev_ports[pin], off + bv
                if a != b:
                    edges.add((min(a, b), max(a, b)))

    return n_total, sorted(edges)


# ---------------------------------------------------------------------------
# Exact algebraic realization of alternating straight strip in Q(sqrt3)(sqrtDelta)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ExactStripResult:
    delta: QSqrt3
    num_blocks: int
    coords: list[Tuple[QuadExtQSqrt3, QuadExtQSqrt3]]
    expected_edges: list[Tuple[int, int]]
    translation_vec: Tuple[QuadExtQSqrt3, QuadExtQSqrt3]
    names: list[str]


def _rot_plus_minus_30_exact(
    ex: QuadExtQSqrt3, ey: QuadExtQSqrt3, sign_pm: int
) -> Tuple[QuadExtQSqrt3, QuadExtQSqrt3]:
    """Rotate unit vector (ex, ey) by sign_pm * 30 deg exactly over Q(sqrt3)(sqrtDelta)."""
    c30 = QSqrt3(0, Fraction(1, 2))  # sqrt(3)/2
    s30 = QSqrt3(Fraction(sign_pm, 2), 0)  # +- 1/2
    return ex * c30 - ey * s30, ex * s30 + ey * c30


def build_exact_strip_blocks(num_blocks: int = 4) -> ExactStripResult:
    """Build exact alternating straight strip B_1, B_2^flip, B_3, ... in K = Q(sqrt3)(sqrtDelta).

    Parameters (verified in Cycle 1 Opus audit):
    - e(alpha) = (35/37, 12/37) (Pythagorean triple)
    - beta1 = -30 deg, e(beta1) = (sqrt(3)/2, -1/2)
    - beta2 solved exactly from ||p1 - q1|| = 4 on the clockwise branch.
    """
    s3 = QSqrt3.sqrt3()
    half_s3 = QSqrt3(0, Fraction(1, 2))

    # Local anchor vertices in Q(sqrt3)
    c4_x, c4_y = half_s3, QSqrt3(Fraction(7, 2))
    c1_x, c1_y = half_s3, QSqrt3(Fraction(1, 2))

    ea_x, ea_y = QSqrt3(Fraction(35, 37)), QSqrt3(Fraction(12, 37))
    p1_x = c4_x + s3 * ea_x
    p1_y = c4_y + s3 * ea_y

    eb1_x, eb1_y = half_s3, QSqrt3(Fraction(-1, 2))
    w_x = c1_x + s3 * eb1_x
    w_y = c1_y + s3 * eb1_y

    dx = p1_x - w_x
    dy = p1_y - w_y
    d2 = dx * dx + dy * dy
    delta = QSqrt3(12) * d2 - (d2 - QSqrt3(13)) * (d2 - QSqrt3(13))

    def lift(z: QSqrt3) -> QuadExtQSqrt3:
        return QuadExtQSqrt3.from_qsqrt3(z, delta)

    sd = QuadExtQSqrt3.sqrt_delta(delta)
    k_s3 = lift(s3)
    denom = lift(QSqrt3(2) * s3 * d2)
    c_par = lift(d2 - QSqrt3(13))
    k_dx, k_dy = lift(dx), lift(dy)

    # e(beta2) on feasible clockwise branch: ((d^2 - 13) D + sqrt(Delta)*(dy, -dx)) / (2 sqrt(3) d^2)
    eb2_x = (c_par * k_dx + sd * k_dy) / denom
    eb2_y = (c_par * k_dy - sd * k_dx) / denom

    # Exact unit-length check
    assert (eb2_x * eb2_x + eb2_y * eb2_y - 1).is_zero()

    k_ea_x, k_ea_y = lift(ea_x), lift(ea_y)
    k_eb1_x, k_eb1_y = lift(eb1_x), lift(eb1_y)
    k_c4_x, k_c4_y = lift(c4_x), lift(c4_y)
    k_c1_x, k_c1_y = lift(c1_x), lift(c1_y)
    k_p1_x, k_p1_y = lift(p1_x), lift(p1_y)
    k_w_x, k_w_y = lift(w_x), lift(w_y)

    t1_dx, t1_dy = _rot_plus_minus_30_exact(k_ea_x, k_ea_y, +1)
    t2_dx, t2_dy = _rot_plus_minus_30_exact(k_ea_x, k_ea_y, -1)
    u1_dx, u1_dy = _rot_plus_minus_30_exact(k_eb1_x, k_eb1_y, +1)
    u2_dx, u2_dy = _rot_plus_minus_30_exact(k_eb1_x, k_eb1_y, -1)
    v1_dx, v1_dy = _rot_plus_minus_30_exact(eb2_x, eb2_y, +1)
    v2_dx, v2_dy = _rot_plus_minus_30_exact(eb2_x, eb2_y, -1)

    q1_x = k_w_x + k_s3 * eb2_x
    q1_y = k_w_y + k_s3 * eb2_y

    # Verify ||p1 - q1||^2 == 16 exactly
    assert ((k_p1_x - q1_x) * (k_p1_x - q1_x) + (k_p1_y - q1_y) * (k_p1_y - q1_y) - 16).is_zero()

    zero = lift(QSqrt3(0))
    local_pts: list[Tuple[QuadExtQSqrt3, QuadExtQSqrt3]] = [
        (zero, lift(QSqrt3(1))),  # b
        (zero, lift(QSqrt3(2))),  # r
        (zero, lift(QSqrt3(3))),  # a
        (k_c1_x, k_c1_y),  # c1
        (lift(half_s3), lift(QSqrt3(Fraction(3, 2)))),  # c2
        (lift(half_s3), lift(QSqrt3(Fraction(5, 2)))),  # c3
        (k_c4_x, k_c4_y),  # c4
        (k_c4_x + t1_dx, k_c4_y + t1_dy),  # t1
        (k_c4_x + t2_dx, k_c4_y + t2_dy),  # t2
        (k_p1_x, k_p1_y),  # p1
        (k_c1_x + u1_dx, k_c1_y + u1_dy),  # u1
        (k_c1_x + u2_dx, k_c1_y + u2_dy),  # u2
        (k_w_x, k_w_y),  # w
        (k_w_x + v1_dx, k_w_y + v1_dy),  # v1
        (k_w_x + v2_dx, k_w_y + v2_dy),  # v2
        (q1_x, q1_y),  # q1
    ]

    # Single opposite-orientation (glide-reflection) step T_opp(x, y) = p1 + x*ex - y*ey
    ey_x = (k_p1_x - q1_x) / 4
    ey_y = (k_p1_y - q1_y) / 4
    ex_x = ey_y
    ex_y = -ey_x

    # Matrix A = [[ex_x, -ey_x], [ex_y, -ey_y]] (reflection: A^2 == I)
    a00, a01 = ex_x, -ey_x
    a10, a11 = ex_y, -ey_y
    assert (a00 * a00 + a01 * a10 - 1).is_zero()
    assert (a00 * a01 + a01 * a11).is_zero()
    assert (a10 * a00 + a11 * a10).is_zero()
    assert (a10 * a01 + a11 * a11 - 1).is_zero()

    # Exact 2-block pure translation vector tau = A*p1 + p1
    tau_x = a00 * k_p1_x + a01 * k_p1_y + k_p1_x
    tau_y = a10 * k_p1_x + a11 * k_p1_y + k_p1_y

    # Accumulate alternating strip blocks: block i uses T_opp^i
    # M_cur, t_cur track affine map x -> M_cur * x + t_cur
    m00, m01 = lift(QSqrt3(1)), zero
    m10, m11 = zero, lift(QSqrt3(1))
    tx, ty = zero, zero

    all_coords: list[Tuple[QuadExtQSqrt3, QuadExtQSqrt3]] = []
    all_names: list[str] = []
    for b_idx in range(num_blocks):
        for v_name, (lx, ly) in zip(B16_SPEC.vertex_names, local_pts):
            gx = m00 * lx + m01 * ly + tx
            gy = m10 * lx + m11 * ly + ty
            all_coords.append((gx, gy))
            all_names.append(f"B{b_idx + 1}.{v_name}")
        # Compose right: (M, t) <- (M, t) o (A, p1)
        ntx = m00 * k_p1_x + m01 * k_p1_y + tx
        nty = m10 * k_p1_x + m11 * k_p1_y + ty
        nm00 = m00 * a00 + m01 * a10
        nm01 = m00 * a01 + m01 * a11
        nm10 = m10 * a00 + m11 * a10
        nm11 = m10 * a01 + m11 * a11
        m00, m01, m10, m11, tx, ty = nm00, nm01, nm10, nm11, ntx, nty

    _, exp_edges = build_combinatorial_chain(B16_SPEC, [1] * num_blocks, closed=False)
    return ExactStripResult(
        delta=delta,
        num_blocks=num_blocks,
        coords=all_coords,
        expected_edges=exp_edges,
        translation_vec=(tau_x, tau_y),
        names=all_names,
    )


# ---------------------------------------------------------------------------
# High-precision (mpmath) parameterized block, strip, and k=16..20 closed rings
# ---------------------------------------------------------------------------


def _local_block_mp(
    alpha_rad: mp.mpf, beta1_rad: mp.mpf
) -> Tuple[list[Tuple[mp.mpf, mp.mpf]], mp.mpf, mp.mpf]:
    """Return 16 local coordinates, beta2_rad, and turning angle phi_rad for B16."""
    s3 = mp.sqrt(3)
    hs3 = s3 / 2
    p30 = mp.pi / 6

    c1 = (hs3, mp.mpf("0.5"))
    c2 = (hs3, mp.mpf("1.5"))
    c3 = (hs3, mp.mpf("2.5"))
    c4 = (hs3, mp.mpf("3.5"))

    def evec(ang: mp.mpf) -> Tuple[mp.mpf, mp.mpf]:
        return mp.cos(ang), mp.sin(ang)

    ea = evec(alpha_rad)
    t1 = (c4[0] + mp.cos(alpha_rad + p30), c4[1] + mp.sin(alpha_rad + p30))
    t2 = (c4[0] + mp.cos(alpha_rad - p30), c4[1] + mp.sin(alpha_rad - p30))
    p1 = (c4[0] + s3 * ea[0], c4[1] + s3 * ea[1])

    eb1 = evec(beta1_rad)
    u1 = (c1[0] + mp.cos(beta1_rad + p30), c1[1] + mp.sin(beta1_rad + p30))
    u2 = (c1[0] + mp.cos(beta1_rad - p30), c1[1] + mp.sin(beta1_rad - p30))
    w = (c1[0] + s3 * eb1[0], c1[1] + s3 * eb1[1])

    dx, dy = p1[0] - w[0], p1[1] - w[1]
    d2 = dx * dx + dy * dy
    d = mp.sqrt(d2)
    cos_gamma = (d2 - 13) / (2 * s3 * d)
    if abs(cos_gamma) > 1:
        raise ValueError(f"Infeasible linkage: cos_gamma={float(cos_gamma)}")
    theta_d = mp.atan2(dy, dx)
    beta2_rad = theta_d - mp.acos(cos_gamma)

    eb2 = evec(beta2_rad)
    v1 = (w[0] + mp.cos(beta2_rad + p30), w[1] + mp.sin(beta2_rad + p30))
    v2 = (w[0] + mp.cos(beta2_rad - p30), w[1] + mp.sin(beta2_rad - p30))
    q1 = (w[0] + s3 * eb2[0], w[1] + s3 * eb2[1])

    # Turning angle phi: angle from (0, 1) to (p1 - q1)/4, measured CCW
    ey_x = (p1[0] - q1[0]) / 4
    ey_y = (p1[1] - q1[1]) / 4
    phi_rad = mp.atan2(-ey_x, ey_y)

    pts = [
        (mp.mpf(0), mp.mpf(1)),  # b
        (mp.mpf(0), mp.mpf(2)),  # r
        (mp.mpf(0), mp.mpf(3)),  # a
        c1,
        c2,
        c3,
        c4,
        t1,
        t2,
        p1,
        u1,
        u2,
        w,
        v1,
        v2,
        q1,
    ]
    return pts, beta2_rad, phi_rad


def build_param_strip_mp(
    alpha_deg: float, beta1_deg: float, num_blocks: int = 4, dps: int = 50
) -> Tuple[list[Tuple[mp.mpf, mp.mpf]], list[Tuple[int, int]]]:
    """Build high-precision alternating straight strip of `num_blocks` congruent B16 blocks."""
    with mp.workdps(dps):
        a_rad = mp.mpf(str(alpha_deg)) * mp.pi / 180
        b1_rad = mp.mpf(str(beta1_deg)) * mp.pi / 180
        local_pts, _, _ = _local_block_mp(a_rad, b1_rad)
        p1 = local_pts[9]
        q1 = local_pts[15]
        ey_x = (p1[0] - q1[0]) / 4
        ey_y = (p1[1] - q1[1]) / 4
        ex_x, ex_y = ey_y, -ey_x
        a00, a01 = ex_x, -ey_x
        a10, a11 = ex_y, -ey_y

        m00, m01, m10, m11 = mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(1)
        tx, ty = mp.mpf(0), mp.mpf(0)
        coords: list[Tuple[mp.mpf, mp.mpf]] = []
        for _ in range(num_blocks):
            for lx, ly in local_pts:
                coords.append((m00 * lx + m01 * ly + tx, m10 * lx + m11 * ly + ty))
            ntx = m00 * p1[0] + m01 * p1[1] + tx
            nty = m10 * p1[0] + m11 * p1[1] + ty
            m00, m01, m10, m11 = (
                m00 * a00 + m01 * a10,
                m00 * a01 + m01 * a11,
                m10 * a00 + m11 * a10,
                m10 * a01 + m11 * a11,
            )
            tx, ty = ntx, nty
        _, edges = build_combinatorial_chain(B16_SPEC, [1] * num_blocks, closed=False)
        return coords, edges


# Verified high-margin reference alpha_deg values for k = 16..20 (from Cycle 1 Opus audit)
RING_REFERENCE_ALPHA_DEG: Dict[int, str] = {
    16: "21.36611",
    17: "18.71885",
    18: "15.98885",
    19: "11.54675",
    20: "7.50629",
}


def solve_ring_beta1_mp(
    k: int, alpha_deg: str | float, dps: int = 50
) -> Tuple[mp.mpf, mp.mpf, mp.mpf]:
    """Solve phi(alpha, beta1) == 2*pi/k to ~dps precision; returns (alpha_rad, beta1_rad, beta2_rad)."""
    with mp.workdps(dps):
        target = 2 * mp.pi / k
        a_rad = mp.mpf(str(alpha_deg)) * mp.pi / 180

        def f(b1_rad: mp.mpf) -> mp.mpf:
            _, _, phi = _local_block_mp(a_rad, b1_rad)
            return phi - target

        # Bracket root inside [-55 deg, -15 deg]
        lo = mp.mpf("-55") * mp.pi / 180
        hi = mp.mpf("-15") * mp.pi / 180
        # Coarse scan to find sign change cleanly
        grid = [lo + (hi - lo) * i / 80 for i in range(81)]
        bracket = None
        prev_x, prev_f = None, None
        for x in grid:
            try:
                fx = f(x)
            except ValueError:
                prev_x, prev_f = None, None
                continue
            if prev_f is not None and prev_f * fx <= 0:
                bracket = (prev_x, x)
                break
            prev_x, prev_f = x, fx
        if bracket is None:
            raise ValueError(f"No root bracket found for k={k}, alpha_deg={alpha_deg}")

        b1_rad = mp.findroot(f, bracket, solver="anderson", tol=mp.mpf(10) ** (-(dps - 6)))
        _, b2_rad, phi = _local_block_mp(a_rad, b1_rad)
        assert abs(phi - target) < mp.mpf(10) ** (-(dps - 8))
        return a_rad, b1_rad, b2_rad


def build_congruent_ring_mp(
    k: int, alpha_deg: str | float | None = None, dps: int = 50
) -> Tuple[list[Tuple[mp.mpf, mp.mpf]], list[Tuple[int, int]], mp.mpf]:
    """Build a k-fold rotationally symmetric closed ring C_k of congruent B16 blocks.

    Returns (coords, expected_edges, closure_error).
    """
    with mp.workdps(dps):
        a_str = RING_REFERENCE_ALPHA_DEG[k] if alpha_deg is None else alpha_deg
        a_rad, b1_rad, _ = solve_ring_beta1_mp(k, a_str, dps=dps)
        local_pts, _, _ = _local_block_mp(a_rad, b1_rad)
        p1 = local_pts[9]
        q1 = local_pts[15]
        ey_x = (p1[0] - q1[0]) / 4
        ey_y = (p1[1] - q1[1]) / 4
        ex_x, ex_y = ey_y, -ey_x
        # Same-orientation step: T_same(x, y) = q1 + x*ex + y*ey
        a00, a01 = ex_x, ey_x
        a10, a11 = ex_y, ey_y

        m00, m01, m10, m11 = mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(1)
        tx, ty = mp.mpf(0), mp.mpf(0)
        coords: list[Tuple[mp.mpf, mp.mpf]] = []
        for _ in range(k):
            for lx, ly in local_pts:
                coords.append((m00 * lx + m01 * ly + tx, m10 * lx + m11 * ly + ty))
            ntx = m00 * q1[0] + m01 * q1[1] + tx
            nty = m10 * q1[0] + m11 * q1[1] + ty
            m00, m01, m10, m11 = (
                m00 * a00 + m01 * a10,
                m00 * a01 + m01 * a11,
                m10 * a00 + m11 * a10,
                m10 * a01 + m11 * a11,
            )
            tx, ty = ntx, nty

        # After k steps, (M, t) must return to (I, 0)
        closure_err = max(abs(m00 - 1), abs(m01), abs(m10), abs(m11 - 1), abs(tx), abs(ty))
        _, edges = build_combinatorial_chain(B16_SPEC, [0] * k, closed=True)
        return coords, edges, closure_err
