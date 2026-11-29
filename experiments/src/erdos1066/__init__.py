"""Erdős Problem #1066 — Verified computational micro-core (Layer 0)."""

from .fields import QSqrt3, QSqrt23, QuadExtQSqrt3
from .geometry import PennyAuditResult, verify_penny_graph_exact, verify_penny_graph_mp

__all__ = [
    "QSqrt3",
    "QSqrt23",
    "QuadExtQSqrt3",
    "PennyAuditResult",
    "verify_penny_graph_exact",
    "verify_penny_graph_mp",
]
