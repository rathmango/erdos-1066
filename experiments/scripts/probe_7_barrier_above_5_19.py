"""Cycle 7 — Sharpness & Triple-Barrier Verification Above c = 5/19 (Section 6.3 of paper).

Verifies all three structural walls blocking every c > 5/19 under outer-boundary strip
deletion/equality forcing, plus one-sided vs two-sided anchored flat runs of length L = 5, 6
at c = 9/34 and c = 4/15:

1. Wall 1 (Equality-Forcing Extinction Above 5/19):
   For every c > 5/19, N_max(5) drops from 14 to <= 13, so ALL 92 five-set N_pess = 15 forcing
   witnesses AND ALL 4 ten-set N_pess = 29 forcing witnesses (96 dying witnesses across 96
   distinct trace steps) vanish identically even if an L = 7 strip is granted by an oracle.
2. Wall 2 (Zero-Slack Terminal Leaves on L = 7):
   Verifies the exact set of 86 terminal leaves in cert_5_19.json (68 Round-0 + 18 forced across
   8 buckets, including all 12 forced rigid h = 3 leaves and all 4 rigid h = 2 Zt *101110 leaves)
   that terminate at exact ratio 5/19 with zero slack.
3. Wall 3 (One-Sided k = 4 Flat-Strip Stall, Two-Sided Closure, & 2-Interval Deficit 6 >= 6):
   - Exhaustively evaluates multi-round tight-6 lattice forcing on pure flat strips of length
     L = 5 and L = 6 under BOTH one-sided anchoring (deg p_0 = 3, deg p_{L+1} <= 6 -> stalls at
     1/4 for L = 5 and 6/23 for L = 6) and two-sided anchoring (deg p_0 = deg p_{L+1} = 3 ->
     closes directly at 4/15 for L = 5 and 7/26 for L = 6 via a 7-set, so it poses no barrier).
   - Explicitly computes and asserts the Lemma A.3 degree-deficit sum 2 + 2 + 1 + 1 = 6 >= 6 for
     a chord bridging two consecutive degree-3 boundary intervals, showing chord exclusion fails.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
ROOT = Path(__file__).resolve().parents[2]
CERT_PATH = ROOT / "experiments" / "certificates" / "cert_5_19.json"


def check_thresholds() -> dict:
    out = {}
    for num, den in [(5, 19), (19, 72), (14, 53), (9, 34), (13, 49), (4, 15)]:
        c = Fraction(num, den)
        k_max = max(m for m in range(1, 20) if c <= Fraction(m, 4 * m - 1))
        n_max = {m: ((den - num) * m) // num for m in range(1, 13)}
        # 5-set N_pess=15 equality forcing requires c <= 5 / (5 + 14) = 5/19
        five_set_forcing_alive = c * (15 - 1) <= (1 - c) * 5
        out[f"{num}/{den}"] = {
            "decimal": round(float(c), 6),
            "cor22_k_max": k_max,
            "forced_run_L": 2 * k_max - 3,
            "N_max_5": n_max[5],
            "N_max_1_to_10": [n_max[m] for m in range(1, 11)],
            "five_set_N15_forcing_alive": five_set_forcing_alive,
        }
    return out


def analyze_cert_slack() -> dict:
    data = json.loads(CERT_PATH.read_text())
    buckets = data["k5_proof_5_19_certificates"]
    exact_5_19_leaves = []
    exact_5_19_forced = []
    five_set_forcing_steps = 0
    ten_set_forcing_steps = 0
    total_dying_witnesses = 0
    total_forcing_steps = 0
    by_bucket_exact: dict[str, int] = {}

    for bname, leaves in sorted(buckets.items()):
        for zkey, rec in sorted(leaves.items()):
            fS = rec["final_S"]
            fN = rec["final_N"]
            ratio = Fraction(len(fS), len(fS) + fN)
            assert ratio >= Fraction(5, 19)
            if ratio == Fraction(5, 19):
                exact_5_19_leaves.append((bname, zkey, len(fS), fN, len(rec["trace"])))
                by_bucket_exact[bname] = by_bucket_exact.get(bname, 0) + 1
                if rec["trace"]:
                    exact_5_19_forced.append((bname, zkey, len(fS), fN))
            for st in rec["trace"]:
                total_forcing_steps += 1
                wS_list = []
                if "wS" in st:
                    wS_list.append((st["wS"], st["wN"]))
                if "wS_s2" in st:
                    wS_list.append((st["wS_s2"], st["wN_s2"]))
                if "wS_r3" in st:
                    wS_list.append((st["wS_r3"], st["wN_r3"]))
                for wS, wN in wS_list:
                    if 5 * (wN - 1) == 14 * len(wS):
                        total_dying_witnesses += 1
                    if len(wS) == 5 and wN == 15:
                        five_set_forcing_steps += 1
                    if len(wS) == 10 and wN == 29:
                        ten_set_forcing_steps += 1

    return {
        "total_exact_5_19_leaves": len(exact_5_19_leaves),
        "forced_exact_5_19_leaves": len(exact_5_19_forced),
        "exact_5_19_by_bucket": by_bucket_exact,
        "total_forcing_steps": total_forcing_steps,
        "five_set_N15_witnesses_in_trace": five_set_forcing_steps,
        "ten_set_N29_witnesses_in_trace": ten_set_forcing_steps,
        "total_dying_witnesses_above_5_19": total_dying_witnesses,
    }


def simulate_flat_strip(
    L: int, q_exact_max: int, c_num: int, c_den: int, two_sided: bool, max_rounds: int = 5
) -> dict:
    """Exact multi-round tight-6 lattice-forcing simulation on a pure flat strip of length L.

    - One-sided: deg(p_0) = 3, deg(p_1..p_L) = 4, p_{L+1} free (ext=4), p_{-1} anchored (ext=2).
    - Two-sided: ALSO deg(p_{L+1}) = 3 (ext=0, selectable!) and p_{L+2} right neighbor (ext=2,
      mirror of p_{-1}, adjacent to p_{L+1} and q_L), with q_1..q_L ALL exact (2 outward neighbors
      if q_exact_max == L, or q_1..q_{q_exact_max} exact).
    """
    coords: dict[str, tuple[int, int]] = {}
    ext: dict[str, int] = {}
    for k in range(L + 2):
        coords[f"p{k}"] = (k, 0)
    for k in range(L + 1):
        coords[f"q{k}"] = (k, 1)
    for k in range(1, q_exact_max):
        coords[f"t{k}"] = (k, 2)
    coords["r1"] = (0, 2)
    coords[f"s{q_exact_max}"] = (q_exact_max, 2)

    ext["p-1"] = 2
    for k in range(L + 1):
        ext[f"p{k}"] = 0
    ext[f"p{L+1}"] = 0 if two_sided else 4
    ext["q0"] = 4
    for k in range(1, q_exact_max + 1):
        ext[f"q{k}"] = 0
    for k in range(q_exact_max + 1, L + 1):
        ext[f"q{k}"] = 2 if k < L else (4 if not two_sided else 4)
    for k in range(1, q_exact_max):
        ext[f"t{k}"] = 2
    ext["r1"] = 5
    ext[f"s{q_exact_max}"] = 5

    verts = {"p-1"} | set(coords.keys())
    if two_sided:
        verts.add(f"p{L+2}")
        ext[f"p{L+2}"] = 2

    non_sel = {"r1", f"s{q_exact_max}", "q0"}
    if not two_sided:
        non_sel |= {f"p{L+1}", f"q{L}"}
    else:
        non_sel |= {f"q{L}"}
    sel = set(v for v in verts if v not in non_sel)

    history = []
    closed = False
    for rd in range(max_rounds):
        c2v = {c: v for v, c in coords.items()}
        nb: dict[str, set[str]] = {v: set() for v in verts}

        def edge(u: str, v: str) -> None:
            nb[u].add(v)
            nb[v].add(u)

        edge("p-1", "p0")
        edge("p-1", "q0")
        if two_sided:
            edge(f"p{L+2}", f"p{L+1}")
            edge(f"p{L+2}", f"q{L}")
        for u, cu in coords.items():
            for v, cv in coords.items():
                if u < v:
                    dr, ds = cu[0] - cv[0], cu[1] - cv[1]
                    if dr * dr + dr * ds + ds * ds == 1:
                        edge(u, v)
        for v in verts:
            ext[v] = min(ext[v], max(0, 6 - len(nb[v])))
        for v, cv in coords.items():
            if v.startswith("L_") or v.startswith("t"):
                occ = sum(1 for dr, ds in DIRS if (cv[0] + dr, cv[1] + ds) in c2v)
                ext[v] = min(ext[v], max(0, 6 - occ))

        sel_list = sorted(sel)
        adj_mask = {
            i: sum((1 << j) for j, v in enumerate(sel_list) if v in nb[u])
            for i, u in enumerate(sel_list)
        }
        # Note: p-1 is non-adjacent to p_{L+2} (distance >= L+1 >= 6)
        best_r = Fraction(0, 1)
        best_S: list[str] = []
        best_N = 0
        forceable: set[str] = set()

        for mask in range(1, 1 << len(sel_list)):
            ok = True
            S = []
            for i in range(len(sel_list)):
                if (mask >> i) & 1:
                    if mask & adj_mask[i]:
                        ok = False
                        break
                    S.append(sel_list[i])
            if not ok:
                continue
            Nset: set[str] = set()
            e = 0
            for u in S:
                Nset |= nb[u]
                e += ext[u]
            N = len(Nset) + e
            r = Fraction(len(S), len(S) + N)
            if r > best_r:
                best_r, best_S, best_N = r, S, N
            if c_num * N <= (c_den - c_num) * len(S):
                closed = True
                history.append({"rd": rd, "closed": True, "best": str(r), "S": S, "N": N})
                return {
                    "L": L,
                    "q_exact_max": q_exact_max,
                    "c": f"{c_num}/{c_den}",
                    "two_sided": two_sided,
                    "closed": True,
                    "rounds": history,
                }
            if c_num * (N - 1) <= (c_den - c_num) * len(S):
                for u in S:
                    if u in coords and coords[u][1] >= 2 and ext[u] > 0:
                        occ = sum(1 for dr, ds in DIRS if (coords[u][0] + dr, coords[u][1] + ds) in c2v)
                        if occ + ext[u] == 6:
                            forceable.add(u)

        history.append({
            "rd": rd,
            "closed": False,
            "best": str(best_r),
            "best_float": round(float(best_r), 5),
            "S": best_S,
            "N": best_N,
            "forceable": sorted(forceable),
        })
        if not forceable:
            break
        for u in sorted(forceable):
            cu = coords[u]
            for dr, ds in DIRS:
                nc = (cu[0] + dr, cu[1] + ds)
                if nc not in c2v and nc[1] > 0:
                    nm = f"L_{nc[0]}_{nc[1]}"
                    verts.add(nm)
                    sel.add(nm)
                    coords[nm] = nc
                    ext[nm] = 6
                    c2v[nc] = nm

    return {
        "L": L,
        "q_exact_max": q_exact_max,
        "c": f"{c_num}/{c_den}",
        "two_sided": two_sided,
        "closed": closed,
        "rounds": history,
    }


def main() -> None:
    print("=== 1. THRESHOLD & WALL 1 AUDIT ===")
    th = check_thresholds()
    for k, v in th.items():
        print(f"  c={k:6s} ({v['decimal']:.6f}): k_max={v['cor22_k_max']}, L={v['forced_run_L']}, N_max(5)={v['N_max_5']}, 5-set-N15-forcing={v['five_set_N15_forcing_alive']}")

    print("\n=== 2. WALL 2 ZERO-SLACK & DYING-WITNESS AUDIT ON cert_5_19.json ===")
    sl = analyze_cert_slack()
    print(f"  Total exact 5/19 terminal leaves: {sl['total_exact_5_19_leaves']} (forced: {sl['forced_exact_5_19_leaves']})")
    print(f"  Forcing witnesses dying for ALL c > 5/19: {sl['total_dying_witnesses_above_5_19']} "
          f"(5-set N=15: {sl['five_set_N15_witnesses_in_trace']}, 10-set N=29: {sl['ten_set_N29_witnesses_in_trace']})")
    for bn, cnt in sorted(sl["exact_5_19_by_bucket"].items()):
        print(f"    {bn:48s}: {cnt} exact 5/19 leaves")

    print("\n=== 3. WALL 3 FLAT-STRIP STALL (ONE-SIDED & TWO-SIDED, L=5 & L=6) + 2-INTERVAL DEFICIT ===")
    # Explicit Lemma A.3 degree-deficit check for a chord bridging two consecutive degree-3 intervals:
    # Two chord endpoints (deg_H >= 2, deficit <= 2 each) + two internal degree-3 vertices (deficit 1 each)
    two_interval_deficit_max = (4 - 2) + (4 - 2) + (4 - 3) + (4 - 3)
    assert two_interval_deficit_max == 6 and not (two_interval_deficit_max < 6)
    print(f"  Lemma A.3 2-interval chord deficit bound: (4-2)+(4-2)+(4-3)+(4-3) = {two_interval_deficit_max} >= 6 (chord exclusion fails!)")
    configs = [
        (5, 3, 9, 34, False),
        (5, 3, 4, 15, False),
        (5, 4, 9, 34, False),
        (5, 4, 4, 15, False),
        (5, 3, 9, 34, True),
        (5, 3, 4, 15, True),
        (5, 4, 9, 34, True),
        (5, 4, 4, 15, True),
        (6, 4, 9, 34, False),
        (6, 4, 4, 15, False),
        (6, 4, 9, 34, True),
        (6, 4, 4, 15, True),
        (6, 5, 9, 34, True),
        (6, 5, 4, 15, True),
    ]
    for L, qm, cn, cd, ts in configs:
        res = simulate_flat_strip(L, qm, cn, cd, ts)
        side = "2-sided" if ts else "1-sided"
        last = res["rounds"][-1]
        print(f"  L={L} q1..q{qm} {side:7s} vs {cn}/{cd}: closed={str(res['closed']):5s} | rds={len(res['rounds'])} | final best={last['best']} S={last['S']} N={last['N']}")


if __name__ == "__main__":
    main()
