# arXiv Manuscript & Reproducibility Package (`paper/`)

This directory contains the self-contained LaTeX manuscript for the improved lower bound
$g(n) \ge \lceil 5n/19 \rceil$ on Erdős Problem #1066, together with its exact-coordinate
vector figure generator, structural/numerical linter, and full verification links.

## Contents

- `main.tex` — Complete `amsart` manuscript (arXiv-standard packages only: `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `graphicx`, `hyperref`, `enumitem`, `xcolor`, `microtype`, `geometry`).
- `references.bib` — BibTeX bibliography.
- `generate_figures.py` — Zero-dependency pure-Python generator producing exact-coordinate vector PDFs (`figures/fig1..fig4.pdf`) and SVGs (`figures/fig1..fig4.svg`).
- `lint_latex.py` — Strict structural, delimiter, label/ref/cite, PDF figure, and numerical-consistency validator cross-checking `main.tex` against `references.bib`, `figures/`, and `experiments/certificates/cert_5_19.json`.
- `figures/fig1_strip_break.pdf` — Anchored $k=5$ boundary strip & break pentagon ($h=2$).
- `figures/fig2_lemma_D1.pdf` — Rigid $h=3$ closed-form Lemma 3.4 (D1) geometry.
- `figures/fig3_lemma_D2.pdf` — Rigid $h=2$ $\mathbb{Q}(\sqrt{3},\sqrt{11})$ grain boundary & Lemma 4.2(1) collision.
- `figures/fig4_pach_toth_g11.pdf` — Exact parity-graded $\mathbb{Q}(\sqrt{3},\sqrt{1940987})$ Pach–Tóth $B_{16}$ glide-reflection strip & Pfender $G_{11}$.

## Building the PDF (on any TeXLive / Overleaf / arXiv system)

```bash
cd paper
python3 generate_figures.py
python3 lint_latex.py
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Ancillary Verification Artifacts (Repository Root)

- Frozen 912-leaf certificate: `experiments/certificates/cert_5_19.json` (`sha256: c86579204c23d2fb1453a9420be16fb5c4e679745c2fa65dd3b54955252c9545`)
- 50-digit outward-rounded interval certifier: `uv run --directory experiments python scripts/certify_5_19_intervals.py`
- Zero-shared-code standalone verifier: `uv run --directory experiments python scripts/verify_cert_5_19_standalone.py`
- $5/19$ triple-barrier verification script: `uv run --directory experiments python scripts/probe_7_barrier_above_5_19.py`
- Pure-kernel Lean 4 formalization suite (`v4.33.1`, zero `sorry`, zero `native_decide`): `lake build`
