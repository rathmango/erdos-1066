"""Canonical verified constructions for Erdős Problem #1066."""

from .g11 import build_g11_exact
from .g17 import build_g17_exact
from .g19 import build_g19_exact
from .pach_toth import (
    B13_SPEC,
    B14_SPEC,
    B16_SPEC,
    BlockSpec,
    build_combinatorial_chain,
    build_congruent_ring_mp,
    build_exact_strip_blocks,
    build_param_strip_mp,
    solve_ring_beta1_mp,
)

__all__ = [
    "build_g11_exact",
    "build_g17_exact",
    "build_g19_exact",
    "BlockSpec",
    "B16_SPEC",
    "B13_SPEC",
    "B14_SPEC",
    "build_combinatorial_chain",
    "build_exact_strip_blocks",
    "build_param_strip_mp",
    "solve_ring_beta1_mp",
    "build_congruent_ring_mp",
]
