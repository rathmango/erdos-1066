# Official Registration, Submission & Outreach Playbook (`v5.0` / `v5.1`)

This playbook consolidates ready-to-use checklists, templates, and patches for all six official registration and dissemination channels for **Project 1066** ($g(n) \ge \lceil 5n/19 \rceil$, Erdős Problem #1066).

---

## 1. GitHub Public Release & `v5.0` Milestone — **[DONE]**

- **Repository (PUBLIC, Apache-2.0):** <https://github.com/rathmango/erdos-1066>
- **Release `v5.0-end-to-end-lean4-5-19` (Lean `v4.33.1`, commit `c4b82b2`, Gate 8C Opus PASS):**
  <https://github.com/rathmango/erdos-1066/releases/tag/v5.0-end-to-end-lean4-5-19>
  - Attached assets: `arxiv_submission.tar.gz`, `overleaf_project.zip`, `cert_5_19.json`
  - `LICENSE` (Apache-2.0) and updated `CITATION.cff` added cleanly on `main` (`c363e29`) without altering tag `v5.0-end-to-end-lean4-5-19`.

---

## 2. Zenodo DOI Minting (Automatic via GitHub Release on `v5.1`)

Zenodo automatically mints a permanent archival DOI **for every GitHub Release published *after* enabling the webhook**:

1. Sign in with GitHub at <https://zenodo.org/account/settings/github/>.
2. Click **Sync now** (if `rathmango/erdos-1066` does not appear immediately after turning public).
3. Flip the toggle **ON** next to `rathmango/erdos-1066`.
4. Once `v5.1-palomar` is pushed and audited, publish the GitHub Release `v5.1-palomar` → Zenodo automatically ingests `CITATION.cff` + `LICENSE` and mints both a **Concept DOI** (all versions) and a **Version DOI** (`10.5281/zenodo.XXXXXXX`) within 1–2 minutes.
5. *(Alternative if you also want a Zenodo record specifically for `v5.0`)*: Upload the `v5.0-end-to-end-lean4-5-19` source tarball + `cert_5_19.json` manually at <https://zenodo.org/uploads/new>.

---

## 3. Palomar Registry Submission (Headline `5/19` Theorem Only — `v5.1`)

- **Target theorem surface (`Challenge.lean` + `comparator.json`):** ONLY the three headline `5/19` theorems — ZERO intermediate lemmas:
  - `Erdos1066.lower_5_19 : (5 * n + 18) / 19 ≤ g n`
  - `Erdos1066.lower_5_19_mul : 5 * n ≤ 19 * g n`
  - `Erdos1066.lower_5_19_real : (5 : ℝ) * (n : ℝ) / 19 ≤ (g n : ℝ)`
- **Toolchain & structure (`v5.1-palomar`):** `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, `module` headers on every `.lean` file (`≤ 10,000` lines each), `LICENSE` (`Apache-2.0`), `Challenge.lean` (Mathlib-only imports), `Solution.lean`, `comparator.json`, `formalization.yaml` (v0.4), and `.github/workflows/palomar-preflight.yml`.
- **Submission flow:**
  1. Trigger **GitHub Actions → Palomar Preflight** (`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml`, `mode: full`, `execution_profile: palomar-standard-v1`) on the exact `v5.1-palomar` commit SHA → confirms `Comparator` + independent **NanoDa** kernel + Verso HTML rendering + `formalization.yaml` schema (`status: pass`).
  2. Submit the exact immutable 40-char commit SHA via <https://submit.palomar-registry.org/> (or the 5-step `gh` + `/api/submit` API after explicit author confirmation).
  3. Inspect the returned automated editorial review (`review_sha256`), confirm, and register to obtain the permanent `PALOMAR-2026-...` record URL.

---

## 4. arXiv Submission (`math.CO`, Cross-list `math.MG`, `cs.LO`)

1. Upload [`paper/overleaf_project.zip`](../paper/overleaf_project.zip) to Overleaf → **Recompile (`pdfLaTeX`)** and visually verify all 4 figures, tables (`tab:leaves`, `tab:prov`), and bookmarks (zero warnings/errors).
2. *(Optional after Zenodo + Palomar)* Add the minted Zenodo DOI and Palomar Registry ID to `paper/ARXIV_METADATA.txt` (Comments) and `paper/main.tex` (§6.1), then run `python3 paper/build_arxiv_bundle.py`.
3. Upload [`paper/arxiv_submission.tar.gz`](../paper/arxiv_submission.tar.gz) at <https://arxiv.org/submit>, copy-paste metadata from [`paper/ARXIV_METADATA.txt`](../paper/ARXIV_METADATA.txt), inspect the rendered PDF preview, and submit.

---

## 5. DeepMind `google-deepmind/formal-conjectures` Contribution

> Per `google-deepmind/formal-conjectures/CONTRIBUTING.md`:
> *"For formal proofs of research problems, the `formal_proof` mechanism should always link to a Palomar entry."*
> Sign the Google CLA once at <https://cla.developers.google.com/>, open an Issue first, then open a Pull Request updating `FormalConjectures/ErdosProblems/1066.lean`.

### Ready-to-File GitHub Issue Title & Body

**Title:** `Erdős Problem #1066: Add proved 5/19 lower bound variant and link Palomar formal proof`

**Body:**
```markdown
### Summary
We have proved and end-to-end formalized in Lean 4 the improved lower bound
$g(n) \ge \lceil 5n / 19 \rceil \approx 0.263158\, n$ for Erdős Problem #1066,
improving upon Pollack's $n/4$, Csizmadia's $9n/35$, and Swanepoel's $8n/31$.

- **Preprint (arXiv):** `https://arxiv.org/abs/<ARXIV_ID>` (self-contained proof + 912-leaf certificate + 50-digit interval certification)
- **Palomar Registry Entry:** `https://palomar-registry.org/entries/<PALOMAR_ID>` (verified by Lean kernel + NanoDa external kernel via Comparator; standard axioms `[propext, Classical.choice, Quot.sound]` only)
- **Repository & Archival Release:** `https://github.com/rathmango/erdos-1066` (Zenodo DOI: `https://doi.org/10.5281/zenodo.<ZENODO_ID>`)

### Proposed Update to `FormalConjectures/ErdosProblems/1066.lean`
1. Add the arXiv / DOI bibliographic reference to the module header.
2. Add the solved variant `erdos_1066.variants.lower_5_19` tagged with
   `@[category research solved, AMS 5 52, formal_proof using lean4 at "https://palomar-registry.org/entries/<PALOMAR_ID>"]`
   using the exact existing `Erdos1066.g` definition in `1066.lean`.

I have signed the Google CLA and am ready to open a PR once this issue is confirmed.
```

### Proposed Diff Snippet for `FormalConjectures/ErdosProblems/1066.lean`

```lean
/--
This lower bound has been further improved to $\lceil 5n / 19 \rceil$ by Jeong [Je26],
with an end-to-end Lean 4 formalization registered on Palomar.
-/
@[category research solved, AMS 5 52,
  formal_proof using lean4 at "https://palomar-registry.org/entries/<PALOMAR_ID>"]
theorem erdos_1066.variants.lower_5_19 (n : ℕ) : (5 / 19 : ℝ) * n ≤ (g n : ℝ) := by
  sorry
```

*(Note: our `Erdos1066.lower_5_19_real` proves `(5 : ℝ) * (n : ℝ) / 19 ≤ (g n : ℝ)`, which is definitionally/ring-equivalent to `(5 / 19 : ℝ) * n ≤ (g n : ℝ)`, and `Erdos1066.lower_5_19` proves the stronger integer ceiling `(5 * n + 18) / 19 ≤ g n`.)*

---

## 6. Mathematician Outreach & `erdosproblems.com/1066` Update

> **Replace `<ARXIV_URL>`, `<PALOMAR_URL>`, and `<ZENODO_DOI>` once live before sending.**

### A. Thomas Bloom (`thomas.bloom@manchester.ac.uk`) & `erdosproblems.com/1066` Comment

**Subject:** `Erdős Problem #1066: New lower bound g(n) >= ceil(5n/19) with end-to-end Lean 4 formalization`

```text
Dear Thomas,

I am writing to share a new lower bound on Erdős Problem #1066 (the minimum independence
number g(n) of penny / unit-distance graphs in R^2):

    g(n) >= ceil(5n / 19)  (~ 0.263158 n)   for all n >= 1,

improving the published 8n/31 bound of Swanepoel (2002) as well as recent 7n/27 and 6n/23
boundary-strip bounds.

- Preprint (self-contained proof, including Appendix A re-proving the k=5 boundary-strip
  reduction from scratch): <ARXIV_URL>
- End-to-end Lean 4 formalization (zero sorry, zero native_decide, standard axioms only,
  verified directly on the DeepMind FormalConjectures definition of g):
  Palomar Registry: <PALOMAR_URL>
  GitHub / Zenodo:  https://github.com/rathmango/erdos-1066  (<ZENODO_DOI>)

In addition to the proof of 5/19 (combining analytic boundary-limiting lemmas, 50-digit
outward-rounded interval certification + pure-kernel Lean 4 interval arithmetic, and a
912-leaf forcing certificate), Section 6 of the paper documents a triple structural barrier
showing that 5/19 is a zero-slack wall for outer-boundary strip deletion, and gives an exact
Q(sqrt(3), sqrt(1940987)) realization and Lean 4 formalization of the Pach–Tóth 5/16 upper
bound.

I would be very grateful if you could consider updating the current lower bound recorded on
https://www.erdosproblems.com/1066. Please let me know if any additional summary or
verification details would be helpful.

Best regards,
Mingyu Jeong
ORCID: 0009-0004-7781-2004
```

### B. Konrad Swanepoel (`k.swanepoel@lse.ac.uk`)

**Subject:** `Improved lower bound g(n) >= ceil(5n/19) for penny graphs (Erdős #1066) + Lean 4 proof`

```text
Dear Professor Swanepoel,

Building directly on your 2002 DCG framework for independence numbers of planar contact
graphs (g(n) >= 8n/31), I wanted to share a new preprint proving

    g(n) >= ceil(5n / 19)  (~ 0.263158 n)   for all n >= 1,

together with a complete, sorry-free, end-to-end Lean 4 formalization of the entire theorem
(including the planar outer-face curvature/defect inequality, single-break strip reduction,
analytic Class I caps, pure-kernel interval certificates for the rigid h=2 grain boundary,
and the 912-leaf iterated lattice-forcing case tree).

- Preprint: <ARXIV_URL>
- Palomar Registry (machine-checked): <PALOMAR_URL>
- Code, certificates & Lean 4 suite: https://github.com/rathmango/erdos-1066 (<ZENODO_DOI>)

Of particular geometric interest may be Section 6.3, which identifies a triple zero-slack
barrier at c = 5/19: 96 forcing witnesses (92 five-set and 4 ten-set) vanish simultaneously
for every c > 5/19, 86 leaves sit at exact 5/19, and both short-interval chord exclusion and
unilateral boundary runs stall at or below 5/19.

I would welcome any comments or corrections you might have.

With kind regards,
Mingyu Jeong
ORCID: 0009-0004-7781-2004
```

### C. Adrian Dumitrescu (`dumitres@uwm.edu` / `contact@algoresearch.org`) & Zsolt Lángi (`langi.zsolt@renyi.hu`)

**Subject:** `Lower bound g(n) >= ceil(5n/19) for penny graphs (Erdős #1066) + Lean 4 verification`

```text
Dear Professor Dumitrescu / Professor Lángi,

Given your work on unit-distance, packing, and penny-graph geometry, I wanted to share a
recent self-contained proof and end-to-end Lean 4 formalization of the improved lower bound

    g(n) >= ceil(5n / 19)  (~ 0.263158 n)   for all n >= 1

for the independence number of penny graphs in R^2 (Erdős Problem #1066), together with an
exact algebraic realization in Q(sqrt(3), sqrt(1940987)) of the Pach–Tóth 5/16 strip and a
verified triple barrier explaining why 5/19 is a zero-slack limit for outer-boundary strip
deletion.

- Preprint: <ARXIV_URL>
- Palomar Registry (Lean 4 + NanoDa verified): <PALOMAR_URL>
- Repository & verification suite: https://github.com/rathmango/erdos-1066 (<ZENODO_DOI>)

Any feedback or pointers to related literature would be very much appreciated.

Best regards,
Mingyu Jeong
ORCID: 0009-0004-7781-2004
```
