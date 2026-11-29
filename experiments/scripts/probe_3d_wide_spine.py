"""Probe 3D — 3-Port Wide-Spine (L=8) Multi-Defect Block Diagnostics (committed per Audit issue I-7)."""

from __future__ import annotations

import json
import math
from fractions import Fraction
from typing import Sequence, Tuple

from erdos1066.combinatorics import compute_transfer_matrix, karp_max_cycle_mean, solve_mis, solve_vd3


def test_reinforced_3port_spine(
    L: int,
    mid_y: int,
    d_ys: Sequence[int],
    anchors_spec: Sequence[Tuple[str, int]],
    arms: Sequence[int],
) -> dict:
    """Build 2- or 3-column 3-port spine block and compute exact 8x8 transfer matrix & C2 vd_3."""
    spine_core = [y for y in range(L + 1) if y not in (0, mid_y, L)]
    names: list[Tuple[str, int]] = [("s", y) for y in spine_core]
    names += [("c", j) for j in range(1, L + 1)]
    names += [("d", y) for y in d_ys]
    idx = {nm: i for i, nm in enumerate(names)}

    hs3 = math.sqrt(3.0) / 2.0

    def xy(nm: Tuple[str, int]) -> Tuple[float, float]:
        kind, val = nm
        if kind == "s":
            return (0.0, float(val))
        if kind == "c":
            return (hs3, val - 0.5)
        return (2.0 * hs3, float(val))

    internal: list[Tuple[int, int]] = []
    for i in range(len(names)):
        x1, y1 = xy(names[i])
        for j in range(i + 1, len(names)):
            x2, y2 = xy(names[j])
            if abs(math.hypot(x1 - x2, y1 - y2) - 1.0) < 1e-6:
                internal.append((i, j))

    port_ys = [0, mid_y, L]
    if_same: list[Tuple[int, int]] = []
    for pin, py in enumerate(port_ys):
        for i, nm in enumerate(names):
            x2, y2 = xy(nm)
            if abs(math.hypot(0.0 - x2, float(py) - y2) - 1.0) < 1e-6:
                if_same.append((pin, i))

    nxt = len(names)
    out_ports: list[int] = []
    for anch, n_rh in zip(anchors_spec, arms):
        cur = idx[anch]
        for _ in range(n_rh):
            x1, x2, tip = nxt, nxt + 1, nxt + 2
            nxt += 3
            internal.extend([(cur, x1), (cur, x2), (x1, x2), (x1, tip), (x2, tip)])
            cur = tip
        out_ports.append(cur)

    T = compute_transfer_matrix(nxt, internal, out_ports, if_same, num_input_ports=3)
    lam = karp_max_cycle_mean(T)

    n2 = 2 * nxt
    e2: list[Tuple[int, int]] = []
    for b in range(2):
        off = b * nxt
        for u, v in internal:
            e2.append((off + u, off + v))
        prev_off = ((b - 1) % 2) * nxt
        for pin, bv in if_same:
            e2.append((prev_off + out_ports[pin], off + bv))
    vd3_2, _, _, _ = solve_vd3(n2, e2)
    a2, _, _ = solve_mis(n2, e2)
    ratio = Fraction(lam, nxt)
    return {
        "L": L,
        "mid_y": mid_y,
        "d_ys": list(d_ys),
        "anchors": [list(a) for a in anchors_spec],
        "arms": list(arms),
        "m": nxt,
        "lambda": str(lam),
        "ratio": str(ratio),
        "ratio_float": float(ratio),
        "c2_alpha": a2,
        "c2_vd3": vd3_2,
        "beats_5_16": ratio < Fraction(5, 16),
    }


def main() -> None:
    cases = [
        (8, 4, (), [("c", 1), ("c", 4), ("c", 7)], (1, 1, 1)),
        (8, 4, (), [("c", 1), ("c", 4), ("c", 7)], (2, 2, 1)),
        (8, 4, (3, 4, 5), [("c", 1), ("d", 5), ("c", 7)], (1, 1, 1)),
        (8, 4, (3, 4, 5), [("c", 1), ("d", 5), ("c", 7)], (2, 1, 1)),
        (8, 4, (3, 4, 5), [("c", 1), ("d", 5), ("c", 8)], (1, 1, 1)),
    ]
    out = [test_reinforced_3port_spine(*c) for c in cases]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
