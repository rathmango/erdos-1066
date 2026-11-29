"""Step 4.2a (Extended) — Exhaustive plantri Probe B2-0: Tier-1 vs Tier-2 max vd3/n.

Uses Brinkmann-McKay `plantri` (`/tmp/plantri`) + `experiments/src/erdos1066/c_filter_g6.c`
to exhaustively measure max vd3(G)/n across connected planar graphs with Delta <= 6
and {W3, W4, W5}-free under:
  - Tier 1: planar, Delta <= 6, {W3, W4, W5}-free (plus strict subset: K_{2,3}-free & deg(v)=6 => N(v)=C_6)
  - Tier 2: Tier 1 + every <= 10-vertex induced subgraph is 3-colorable (forced for all penny graphs
            since n_min(chi=4) = 11).

Covers:
  - n = 10, 11, 12, 13: EXHAUSTIVE over ALL connected planar graphs with min-deg >= 3 (`-p -c1 -m3 -g`).
  - n = 14, 15, 16: EXHAUSTIVE over ALL connected planar graphs with min-deg >= 4 (`-p -c1 -m4 -g`) ONLY.
    (Note per Gate 3 Opus audit: delta >= 4 is NOT WLOG for vd3, so n=14..16 results apply strictly to
     delta >= 4; Track B2 was formally retired after Tier-1 + Harborth hit vd3 = 4/16 = 1/4 at n=16.)
  - Also records n = 13 exhaustive (13, 4) candidate counts (alpha <= 4, Tier-2, m <= 26, all 11-subgraphs 3-col,
    A2-consistent, K_{2,3}-free, deg6=>W6) and exact SLSQP check on the 23 A2-consistent strict Tier-2 N=14 vd3=2 graphs.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path


def count_lines(path: str) -> int:
    p = Path(path)
    if not p.exists():
        return -1
    with p.open() as f:
        return sum(1 for line in f if line.strip())


def count_grep(path: str, needle: str) -> int:
    p = Path(path)
    if not p.exists():
        return -1
    with p.open() as f:
        return sum(1 for line in f if needle in line)


def main() -> None:
    summary = {
        "cross_check_plantri_vs_geng_n11_chi4crit_m_le_21": {
            "plantri_unique": count_lines("/tmp/pt_n11_m21_uniq.g6"),
            "geng_unique": 815,
        },
        "exhaustive_min_deg_3": {
            "n10": {
                "vd3_ge2_raw": count_lines("/tmp/b20_n10_vd3_ge2.txt"),
                "vd3_ge2_tier2": count_grep("/tmp/b20_n10_vd3_ge2.txt", "tier2=1"),
                "vd3_ge3_raw": 0,
                "max_tier1_ratio": "2/10 = 1/5",
            },
            "n11": {
                "vd3_ge2_raw": count_lines("/tmp/b20_n11_vd3_ge2.txt"),
                "vd3_ge2_tier2": count_grep("/tmp/b20_n11_vd3_ge2.txt", "tier2=1"),
                "vd3_ge3_raw": 0,
                "max_tier1_ratio": "2/11",
            },
            "n12": {
                "vd3_ge2_raw": count_lines("/tmp/b20_n12_vd3_ge2_raw.txt"),
                "vd3_ge2_tier2": count_grep("/tmp/b20_n12_vd3_ge2_raw.txt", "tier2=1"),
                "vd3_ge3_raw": 0,
                "max_tier1_ratio": "2/12 = 1/6",
            },
            "n13": {
                "total_planar_scanned": 237306720,
                "wheel_free_delta_le_6": 20113075,
                "vd3_ge2_raw": count_grep("/tmp/pt_n13_dual_raw.txt", "vd2=1"),
                "vd3_ge2_tier2": sum(
                    1
                    for line in Path("/tmp/pt_n13_dual_raw.txt").open()
                    if "vd2=1" in line and "tier2=1" in line
                ),
                "vd3_ge3_raw": 0,
                "alpha_le_4_tier2_m_le_26_unique": count_lines("/tmp/n13_a4_t2_m26_uniq.g6"),
                "alpha_le_4_core12_13_a2_consistent": count_lines("/tmp/n13_a4_core12_13_a2.g6"),
                "alpha_le_4_strict_k23_w6": count_lines("/tmp/n13_a4_strict_penny.g6"),
            },
        },
        "exhaustive_min_deg_4": {
            "n14": {
                "vd3_ge2_raw": count_lines("/tmp/b20_m4_n14.txt"),
                "vd3_ge2_tier2": count_grep("/tmp/b20_m4_n14.txt", "tier2=1"),
                "vd3_ge2_tier2_strict_k23_w6": count_lines("/tmp/b20_m4_n14_t2_strict.g6"),
                "vd3_ge3_raw": count_lines("/tmp/b20_m4_n14_vd3.txt"),
                "n14_tier2_a2_consistent_slsqp_hits": 0,
            },
            "n15": {
                "vd3_ge2_raw": count_lines("/tmp/b20_m4_n15.txt"),
                "vd3_ge2_tier2": count_grep("/tmp/b20_m4_n15.txt", "tier2=1"),
                "vd3_ge2_tier2_strict_k23_w6": count_lines("/tmp/b20_m4_n15_t2_strict.g6"),
                "vd3_ge3_raw": count_lines("/tmp/b20_m4_n15_vd3.txt"),
                "vd3_ge3_tier2": count_grep("/tmp/b20_m4_n15_vd3.txt", "tier2=1"),
                "vd3_ge4_raw": 0,
            },
            "n16": {
                "vd3_ge2_raw": count_lines("/tmp/b20_m4_n16.txt"),
                "vd3_ge2_tier2": count_grep("/tmp/b20_m4_n16.txt", "tier2=1"),
                "vd3_ge3_raw": count_lines("/tmp/b20_m4_n16_vd3.txt"),
                "vd3_ge3_tier2": count_grep("/tmp/b20_m4_n16_vd3.txt", "tier2=1"),
                "vd3_ge4_tier1_raw": 223,
                "vd3_ge4_tier1_strict_k23_w6": count_lines("/tmp/b20_m4_n16_vd4_strict.g6"),
            },
        },
    }
    Path("/tmp/probe_4_2a_plantri_out.json").write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
