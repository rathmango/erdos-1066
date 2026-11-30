#!/usr/bin/env python3
"""Cycle 8 Track A — Deterministic arXiv & Overleaf Submission Bundler.

Validates `paper/main.tex`, `paper/main.bbl`, `paper/references.bib`, and all
4 PDF figures via `paper/lint_latex.py`, then builds two clean, reproducible archives:
  1. `paper/arxiv_submission.tar.gz` — arXiv AutoTeX bundle containing ONLY
     `main.tex`, `main.bbl`, and `figures/fig1..fig4.pdf` (POSIX tar, zero
     macOS resource forks / `.DS_Store`, normalized permissions & mtime).
  2. `paper/overleaf_project.zip` — Overleaf preview bundle containing
     `main.tex`, `references.bib`, `main.bbl`, and `figures/fig1..fig4.pdf`.
"""

from __future__ import annotations

import gzip
import hashlib
import io
import os
import subprocess
import sys
import tarfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER_DIR = ROOT / "paper"

FIGURES = [
    "figures/fig1_strip_break.pdf",
    "figures/fig2_lemma_D1.pdf",
    "figures/fig3_lemma_D2.pdf",
    "figures/fig4_pach_toth_g11.pdf",
]

ARXIV_FILES = ["main.tex", "main.bbl", *FIGURES]
OVERLEAF_FILES = ["main.tex", "references.bib", "main.bbl", *FIGURES]

FIXED_MTIME = 1767225600  # 2026-01-01T00:00:00Z for deterministic archives


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_tar_gz(out_path: Path, rel_files: list[str]) -> None:
    tmp_path = out_path.with_suffix(".tmp.tar.gz")
    with open(tmp_path, "wb") as raw_f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, compresslevel=9, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tf:
                for rel in rel_files:
                    src = PAPER_DIR / rel
                    if not src.exists():
                        raise FileNotFoundError(f"Missing required bundle file: {src}")
                    info = tarfile.TarInfo(name=rel)
                    data = src.read_bytes()
                    info.size = len(data)
                    info.mode = 0o644
                    info.mtime = FIXED_MTIME
                    info.uid = 0
                    info.gid = 0
                    info.uname = ""
                    info.gname = ""
                    tf.addfile(info, io.BytesIO(data))
    os.replace(tmp_path, out_path)


def build_zip(out_path: Path, rel_files: list[str]) -> None:
    tmp_path = out_path.with_suffix(".tmp.zip")
    with zipfile.ZipFile(tmp_path, mode="w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for rel in rel_files:
            src = PAPER_DIR / rel
            if not src.exists():
                raise FileNotFoundError(f"Missing required bundle file: {src}")
            zi = zipfile.ZipInfo(filename=rel, date_time=(2026, 1, 1, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o644 << 16
            zf.writestr(zi, src.read_bytes())
    os.replace(tmp_path, out_path)


def main() -> int:
    # 1. Run full LaTeX linter (includes .bbl parity, abstract limit, pdfinfo, cert numbers)
    res = subprocess.run([sys.executable, str(PAPER_DIR / "lint_latex.py")], check=False)
    if res.returncode != 0:
        print("ERROR: lint_latex.py failed; refusing to build submission bundles.", file=sys.stderr)
        return res.returncode

    # 2. Verify arXiv metadata abstract length <= 1920
    meta_path = PAPER_DIR / "ARXIV_METADATA.txt"
    if not meta_path.exists():
        print(f"ERROR: Missing {meta_path}", file=sys.stderr)
        return 1
    meta_txt = meta_path.read_text()
    marker = "## Abstract (arXiv Web Form — Plain TeX, Strictly <= 1,920 Characters)\n"
    if marker not in meta_txt:
        print("ERROR: Abstract marker not found in ARXIV_METADATA.txt", file=sys.stderr)
        return 1
    plain_abs = meta_txt.split(marker, 1)[1].strip()
    if len(plain_abs) > 1920:
        print(f"ERROR: ARXIV_METADATA.txt abstract is {len(plain_abs)} chars (> 1920).", file=sys.stderr)
        return 1

    # 3. Build deterministic archives
    arxiv_tar = PAPER_DIR / "arxiv_submission.tar.gz"
    overleaf_zip = PAPER_DIR / "overleaf_project.zip"
    build_tar_gz(arxiv_tar, ARXIV_FILES)
    build_zip(overleaf_zip, OVERLEAF_FILES)

    # 4. Verify zero forbidden files in tar & zip
    with tarfile.open(arxiv_tar, "r:gz") as tf:
        tar_names = tf.getnames()
    assert tar_names == ARXIV_FILES, f"Unexpected tar members: {tar_names}"
    with zipfile.ZipFile(overleaf_zip, "r") as zf:
        zip_names = zf.namelist()
    assert zip_names == OVERLEAF_FILES, f"Unexpected zip members: {zip_names}"

    print("\nSubmission Bundles Built & Verified:")
    print(f"  ARXIV_METADATA abstract : {len(plain_abs)} / 1920 chars [OK]")
    print(f"  arxiv_submission.tar.gz : {arxiv_tar.stat().st_size:,} bytes | sha256={sha256_file(arxiv_tar)[:16]}... | {len(tar_names)} files")
    print(f"  overleaf_project.zip    : {overleaf_zip.stat().st_size:,} bytes | sha256={sha256_file(overleaf_zip)[:16]}... | {len(zip_names)} files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
