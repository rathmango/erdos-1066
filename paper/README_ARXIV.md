# arXiv Manuscript & Submission Package (`paper/`)

This directory contains the self-contained LaTeX manuscript for the improved lower bound
$g(n) \ge \lceil 5n/19 \rceil$ on Erdős Problem #1066, together with its exact-coordinate
vector figure generator, pre-compiled `amsplain` bibliography (`main.bbl`), automated
structural/numerical linter, and ready-to-upload arXiv & Overleaf submission bundles.

## Contents

- `main.tex` — Complete `amsart` manuscript (`\pdfoutput=1` on line 1, `geometry` before `hyperref`, `\texorpdfstring` PDF-bookmark guards, abstract $< 1{,}800$ chars; arXiv-standard packages only).
- `main.bbl` — Exact `amsplain`-formatted bibliography matched 1-to-1 to `references.bib` (used directly by arXiv AutoTeX).
- `references.bib` — Source BibTeX database (8 entries: 7 published/archived primary sources plus MathOverflow #92883).
- `ARXIV_METADATA.txt` — Copy-paste metadata for the arXiv web submission form (title, author, ORCID, primary/cross-list categories, MSC 2020 codes, comments, plain-TeX abstract $< 1{,}920$ chars).
- `generate_figures.py` — Zero-dependency pure-Python generator producing exact-coordinate vector PDFs (`figures/fig1..fig4.pdf`) and SVGs (`figures/fig1..fig4.svg`).
- `lint_latex.py` — Strict validator checking delimiters, environments, labels/refs, `.bib`/`.bbl` parity, `\pdfoutput=1`/package order, abstract length, `pdfinfo` figure validation, and numerical ground truth against `cert_5_19.json`.
- `build_arxiv_bundle.py` — Deterministic bundler generating `arxiv_submission.tar.gz` (POSIX tar: `main.tex`, `main.bbl`, `figures/fig1..fig4.pdf`) and `overleaf_project.zip` (includes `references.bib`).

## 3-Step Visual Preview & arXiv Submission Checklist

1. **Regenerate & Validate Bundles Locally:**
   ```bash
   python3 paper/generate_figures.py
   python3 paper/build_arxiv_bundle.py
   ```
2. **30-Second Visual Preview (Overleaf or Local TeX Live):**
   - Upload `paper/overleaf_project.zip` to Overleaf (Menu → Upload Project) and click **Recompile** (`pdfLaTeX`).
   - Verify: zero errors, zero `hyperref` bookmark warnings (check Appendix A heading), zero undefined citations/references, crisp figures (`fig1..fig4`), clean table layout (`tab:leaves`, `tab:prov`).
   - *(Optional)* Download Overleaf's `Logs and output files → Other logs and files → output.bbl` and diff against `paper/main.bbl` if you want to confirm exact `amsplain.bst` byte parity.
3. **Upload to arXiv:**
   - Upload `paper/arxiv_submission.tar.gz` at `https://arxiv.org/submit`.
   - Click **Process Files** and inspect arXiv's rendered preview PDF page-by-page.
   - Copy-paste Title, Authors, Categories (`math.CO`, cross-list `math.MG`, `cs.LO`), MSC 2020 (`52C10, 05C69; 05C10, 68V20`), Comments, and Abstract from `paper/ARXIV_METADATA.txt`.

## Ancillary Verification Artifacts (Repository Root)

- Frozen 912-leaf certificate: `experiments/certificates/cert_5_19.json` (`sha256: c86579204c23d2fb1453a9420be16fb5c4e679745c2fa65dd3b54955252c9545`)
- 50-digit outward-rounded interval certifier: `uv run --directory experiments python scripts/certify_5_19_intervals.py`
- Zero-shared-code standalone verifier: `uv run --directory experiments python scripts/verify_cert_5_19_standalone.py`
- $5/19$ triple-barrier verification script: `uv run --directory experiments python scripts/probe_7_barrier_above_5_19.py`
- End-to-end pure-kernel Lean 4 formalization suite (`v4.35.0`, 24 proof modules + Palomar `Challenge.lean`/`Solution.lean`, `Erdos1066.lower_5_19`, zero `sorry`, zero `native_decide`, standard kernel axioms only): `lake build`
