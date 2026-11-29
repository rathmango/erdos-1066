"""Regression & rigor tests for the complete `g(n) >= ceil(5n/19)` proof package:
  1. All 12 outward-rounded 50-digit `mpmath.iv` interval certificates (`certify_5_19_intervals.py`).
  2. Complete zero-shared-code standalone replay of all 912 leaves and 256 forcing steps (`verify_cert_5_19_standalone.py`).
"""

from pathlib import Path
import sys

SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "scripts"
CERT_PATH = Path(__file__).resolve().parent.parent / "certificates" / "cert_5_19.json"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from certify_5_19_intervals import run_all_certificates
from verify_cert_5_19_standalone import verify_certificate_file


def test_5_19_rigorous_interval_certificates() -> None:
    res = run_all_certificates()
    assert res["all_passed"] is True
    assert len(res["certificates"]) == 12
    assert res["decided_comparisons"] > 70000


def test_5_19_standalone_zero_shared_code_replay() -> None:
    assert CERT_PATH.exists(), f"Missing committed certificate: {CERT_PATH}"
    summary = verify_certificate_file(CERT_PATH)
    assert summary["verified"] is True
    assert summary["leaves_verified"] == 912
    assert summary["forcing_steps_verified"] == 256
