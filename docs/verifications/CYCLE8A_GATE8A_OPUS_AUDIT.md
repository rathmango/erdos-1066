# Cycle 8 — Gate 8A Independent Audit (Opus)
## Track A (arXiv/Overleaf bundles) + Track B-I (Pillar I Lean 4 modules)

- **Task:** `task_93dc0b498e1a`. **Base:** `13a4405` (`v3.0-paper-and-lean-layer1`) plus the uncommitted 8A delta.
- **Repository files modified by this audit:** none (`git status --short` is unchanged).
  - All builds and bundle rebuilds ran in an rsync copy at `/tmp/gate8a_audit/proj`, with `.lake/packages` symlinked.
  - Archives were extracted under `/tmp/gate8a_audit/{tarx,zipx}`.
- **Artifacts:** `/tmp/gate8a_audit/lake_build.log`, `/tmp/gate8a_audit/axioms.out`, `/tmp/gate8a_audit/proj/Gate8aAxioms.lean`.

## Verdict: **PASS**

| Severity | Count |
|---|---|
| BLOCKER | 0 |
| MAJOR | 0 |
| MINOR | 5 |
| NIT | 9 |

**Lean (Track B-I).**
- The 16-module suite builds cleanly in isolation: 3,215 jobs, 0 errors, 0 warnings.
- All 197 public theorems in the 4 new modules, plus 6 key definitions, depend only on `propext`, `Classical.choice` and `Quot.sound` (or a subset).
- The core definitions are mathematically faithful, with no sign or orientation bugs and no vacuous fields: `SimplePoly`, `inPoly`, `polyAngle`, `leftSideVal`, `OuterBoundary`, `alphaPlane`, `MinimalCounterexample`, `AnchoredStrip7`.
- The bridge to `Erdos1066.g` / `UnitDistancePlaneGraph` is exact.

**Bundles (Track A).**
- The arXiv and Overleaf bundles are clean and byte-match their sources.
- `main.bbl` matches `references.bib` and the `\cite` keys 1-to-1.
- Both abstracts are well under 1,920 characters.

The MINOR items are documentation or packaging issues, and none affects correctness. I recommend fixing M-1 and M-2 before the arXiv upload, and addressing M-3 and M-4 before Pillar II freezes its interfaces.

### Findings

| ID | Sev. | Area | Finding |
|---|---|---|---|
| M-1 | MINOR | Track A | `build_arxiv_bundle.py` is described as "Deterministic … reproducible", but **`arxiv_submission.tar.gz` is not byte-reproducible**. `tarfile.open(…, "w:gz")` writes the gzip header with the current time as mtime and the temp name `arxiv_submission.tar.tmp.tar`. Two rebuilds gave different SHA-256 values (committed `bd76aca8…`, rebuild 1 `94592099…`, rebuild 2 `a5f51689…`; gzip mtimes 1796004973 / 1796012062). The **uncompressed tar is identical** (`bdba4d07…`) and the zip **is** byte-deterministic (`c7718be3…` on every build). Fix: wrap the stream in `gzip.GzipFile(fileobj=…, mode="wb", mtime=0, filename="")` and write the tar with mode `"w|"` or `"w"`. |
| M-2 | MINOR | Track A | The `ARXIV_METADATA.txt` title is `A Self-Contained \lceil 5n/19 \rceil Lower Bound …`: TeX math **outside `$…$`**. Pasted into arXiv's title field it renders literally or as broken MathJax. Use `$\lceil 5n/19 \rceil$` (the abstract field already uses `$…$`). |
| M-3 | MINOR | Track B-I / brief | **`OuterBoundary X` has no "every vertex of X is on the boundary or strictly inside" field, and no `onBoundary` predicate exists anywhere in `Erdos1066/`** (grep finds 0 hits). The brief asserts both. The actual fields are `poly`, `mem_X`, `edge_dist_one`, `left_true`, `angle_sum`, `nb_in_sector` (O2) and `qExt_not_mem` (O3). For a 2-connected X, (O2) together with straight-line planarity does imply containment, and the same walk argument is used inside `exists_outer_boundary` to prove `Nodup`. But containment is **not exported**. Pillar I does not need it (A.3–A.6 use only O2/O3). If Pillar II/III needs exterior emptiness, add a lemma such as `∀ x ∈ X, x ∈ C.poly.boundary ∨ inPoly C.poly x = true`, or correct the brief. |
| M-4 | MINOR | Track B-I fwd-compat | `StripGeoContext` is **unconstrained**: `rNb`, `sNb : Fin 5 → Plane` and `h : BreakLoc` have no specification fields, so any `AnchoredStrip7` plus arbitrary points inhabits it (only `z_spec` carries content). That is acceptable as a header, but Pillar II must add, at minimum: rᵢ, sᵢ ∈ X; dist(qᵢ, rᵢ) = dist(qᵢ, sᵢ) = 1; rᵢ ≠ sᵢ; rᵢ, sᵢ ∉ {pᵢ, pᵢ₊₁, qᵢ₋₁, qᵢ₊₁}; the CCW cyclic order (q_{i+1}, sᵢ, rᵢ, q_{i−1}, pᵢ, pᵢ₊₁) around qᵢ; the break predicate `h = bᵢ ↔ sᵢ ≠ rᵢ₊₁` with uniqueness; and `tᵢ` when not a break. Otherwise downstream theorems taking a `StripGeoContext` hypothesis would be vacuously weak. |
| M-5 | MINOR | Track A consistency | The submission content is **stale relative to the current tree**. Paper §6.1 lists only the 12 Layer-1 modules. Remark 6.1 item (i) still calls Lemmas A.1 and A.3–A.6 (planarity, simple outer cycle, polygon angle sum) "unformalized", although 8A now formalizes them on `OuterBoundary` (`two_connected`, `penny_edges_*`, `exists_outer_boundary`, Theorem P1, `outer_deg3_ge_six`, `outer_defect_curvature`, `exists_anchored_strip_7`). The root `README.md` still says "(12 modules)" (`Erdos1066.lean` imports 16). This is an *understatement*, not an overclaim, and the plan is to update it at 8C. But if `arxiv_submission.tar.gz` is uploaded before 8C, the paper will not reflect the tagged code. Either hold the upload until 8C or add one sentence to Remark 6.1. |
| n-1 | NIT | Track A | `README_ARXIV.md` tells the reader to check table `tab:cert`; the labels are `tab:leaves` and `tab:prov`. |
| n-2 | NIT | Track A | `README_ARXIV.md` promises "zero `hyperref` bookmark warnings". No TeX engine is installed here (`pdflatex`, `latexmk`, `tectonic`, `xelatex`, `lualatex` are all absent), so I could not compile. One heading carries `\ref` (Appendix A title, `main.tex:442`). hyperref normally expands `\ref` in bookmarks, but please confirm on Overleaf. |
| n-3 | NIT | Track A | The `pfender2012` URL `https://mathoverflow.net/questions/92883` could not be confirmed from this environment (mathoverflow.net blocks our fetcher; web search returned no match). `README_ARXIV.md` calls all 8 entries "primary-source-verified"; please click-check this one manually. The other seven entries have plausible standard metadata (Erdős 1975, Ann. Mat. Pura Appl. (4) 103:99–108; Pollack JCTA 40:450; Csizmadia DCG 20:179–187; Swanepoel DCG 28:649–670; Pach–Tóth Geombinatorics 6:30–33). |
| n-4 | NIT | Track A | `ARXIV_METADATA.txt` License reads "arXiv.org perpetual … (or CC BY 4.0)"; pick one before submitting. The gzip FNAME field leaks the temp name `arxiv_submission.tar.tmp.tar` (harmless). |
| n-5 | NIT | Lean docs | The `Lower5_19_PolygonalJordan` module docstring items 4–5 advertise `polygon_angle_sum_ccw`, `outer_cycle_exists` and `penny_edges_disjoint`, none of which exist. The angle sum is `polygon_angle_sum_of_leftSideVal_true/_dichotomy` in `PolygonAngleSum`; the outer walk is `exists_outer_boundary` in `OuterFace`; the penny lemmas are `penny_edges_disjoint_aux` / `penny_edges_share_endpoint`. |
| n-6 | NIT | Lean docs | The `Lower5_19_OuterStrip` docstring cites `lemma_A_5_interval_defect`, which does not exist; the content lives in the private `no_short_{even,odd}_deg3_interval` / `no_short_odd_deg3_merged_next3`. It also says `outer_deg3_ge_six` gives `d₅ + 2d₆ + 6 ≤ d₃`, but the theorem states only `6 ≤ d₃` (the stronger form is `outer_defect_curvature` with `R = ∅`). |
| n-7 | NIT | brief | The brief lists `deg3_common_tri_apex`, `no_short_*` and `exists_right_anchored_nonconcave_run_7` as public theorems; all are `private`. The public count of 197 (90/41/22/44) is nevertheless correct, and the private lemmas are covered transitively by `exists_anchored_strip_7`'s axiom audit. `inPoly_split_xor` is not a standalone declaration; the XOR identity is a conjunct of `splitPoly_exists`. |
| n-8 | NIT | fwd-compat | `AnchoredStrip7` uses shifted indices (`p k` = paper p_{k−1}, `tau i` = paper τ_{i+1}), as documented. Paper-indexed wrapper accessors would reduce off-by-one risk in Pillar II. The strip is delivered for `M.reflect`, so Pillar II/III statements should be universally quantified over `M`. |
| n-9 | NIT | Track A | The arXiv metadata abstract uses `Erd\H{o}s`. arXiv's accent-macro support for `\H` is limited; the literal UTF-8 `ő` is safer. |

---

## Part 1 — Track A

| Check | Result |
|---|---|
| `python3 paper/lint_latex.py` | **PASS**, 0 errors (614 lines, abstract 1,387/1,920, 40 labels / 122 refs, 8/8 cited, `main.bbl` 1-to-1, 4 PDF figures) |
| `\pdfoutput=1` | line 1 ✓ |
| Package order | `geometry` loaded before `hyperref` ✓ |
| `\texorpdfstring` | in the title and every math-bearing section/subsection heading ✓ |
| Float specifiers | `[t]` for figures and `tab:leaves`; `[ht]` for `tab:prov` ✓ |
| Control sequences | Scan of `main.tex` found nothing non-standard (only `\arabic`, `\roman`, `\ni`, `\notin`, `\top` beyond the common set; `\Npess`, `\occ`, `\ext`, `\R`, `\Q`, `\Z`, `\C`, `\N`, `\RePart`, `\ImPart` are defined in the preamble) ✓ |
| Abstract lengths | `main.tex` 1,387 normalised (1,389 raw); `ARXIV_METADATA.txt` **1,323** chars (ASCII, no `\ref`/`~`) ✓ ≤ 1,920 |
| `arxiv_submission.tar.gz` | 6 members `main.tex, main.bbl, figures/fig1..4.pdf` (USTAR, mode 0644, uid/gid 0, empty uname, fixed mtime 2026-01-01). **All byte-identical** to `paper/` sources. No `.bib`, `.aux`, `.log`, `._*`, `.DS_Store` or `__MACOSX` ✓ |
| `overleaf_project.zip` | 7 members (adds `references.bib`), all byte-identical; no junk ✓ |
| `main.bbl` | `\bibitem` keys = `.bib` keys = cited keys (8). Ordered alphabetically as `amsplain` sorts (Bloom, Csizmadia, Erdős, Google DeepMind, Pach, Pfender, Pollack, Swanepoel). Braces balanced; `\url`/`\href` come from hyperref; entries end with periods; `\begin{thebibliography}{1}` ✓ |
| Determinism | zip ✓; **tar.gz ✗** (M-1) |

## Part 2 — Track B-I (Lean)

### 2.1 Build and axioms

- **Build.** `lake build` in the isolated copy: "Build completed successfully (3215 jobs)" in 4 min 36 s. 17 "Built Erdos1066…" lines (16 modules + root). `grep -ciE "warning|error"` returns **0**.
- **Axioms.** `#print axioms` on all **197** public theorems/lemmas (PolygonalJordan 90, PolygonAngleSum 41, OuterFace 22, OuterStrip 44), plus `exists_outer_boundary`, `exists_anchored_strip_7`, `MinimalCounterexample.reflect`, `rotateOuterBoundary`, `reflectOuterBoundary` and `pennyCycleToPoly`: **203 entries**.
  - 196 depend on `[propext, Classical.choice, Quot.sound]`.
  - 3 depend on `[propext, Quot.sound]`.
  - 4 depend on `[propext]`.
  - **0** depend on `sorryAx`, `Lean.ofReduceBool` or custom axioms.
- **Source grep.** No `sorry`, `admit`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `opaque` or `axiom` declarations in the 4 modules or `Erdos1066.lean` (docstring mentions only).

### 2.2 Semantic audit of the definitions

**`SimplePoly`.** Fields: `verts`, `len_ge : 3 ≤ length`, `nodup`, and `edges_disjoint`.
- `edges_disjoint` requires that for i ≠ j, non-adjacent **closed** edges are disjoint, and adjacent closed edges meet exactly in `{v_j}` when `next i = j`. The `next j = i` case follows from the symmetric instance.
- This is stronger than the brief's "open edges disjoint". `nodup` gives non-degenerate edges. When m = 3 every pair is adjacent and the conditions are consistent.
- Collinear (θ = π) vertices are allowed, and `remove_collinear_zero` handles them. No vacuous or degenerate field.

**`polyAngle`** = `ccwAngle(dir(vᵢ→vᵢ₊₁), dir(vᵢ→vᵢ₋₁))`, which lies in (0, 2π) (`polyAngle_mem_Ioo`).
- Orientation check: on the CCW unit square at (0,0), out-direction (1,0) and back-direction (0,1) give π/2, the interior angle ✓.
- So the CCW sum is (m−2)π, and reversal gives `2π − θ` (`reversePoly_polyAngle`), i.e. (m+2)π ✓.

**`inPoly`** = XOR over edges of the half-open east-ray rule `crossesRay` (`(x₁ < a₁) ≠ (x₁ < b₁)` and the crossing abscissa > x₀). This is standard and trig-free.
- `inPoly_locally_constant` holds off ∂P, which gives `inPoly_eq_of_isPreconnected` / `inPoly_segment_inv`.
- `inPoly_far_east/west = false`, so `false` is the unbounded-side value. Values on ∂P are arbitrary but never used as a semantic side value.

**`leftSideVal`** is the canonical left-sector value at vertex 0.
- `leftValAt_eq_leftSideVal`: the value is the same at every vertex.
- `rightSideVal_eq_not_leftSideVal`.
- `lexMin_angle_ne_pi_and_leftSideVal`: `leftSideVal = true ↔ θ(lex-min vertex) < π`. This is the correct CCW characterisation.

**Theorem P1.** `polygon_angle_sum_of_leftSideVal_true/false` and `polygon_angle_sum_dichotomy` give exactly (m−2)π / (m+2)π.
- The proof works by strong induction, using collinear removal and `splitPoly_exists`, which carries the pointwise XOR identity `inPoly P = xor (inPoly P₁) (inPoly P₂)` and the angle bookkeeping.
- It is kernel-checked.

**`OuterBoundary X`.** Fields: `poly`; `mem_X`; unit edges; `left_true`; `angle_sum`; (O2) every unit neighbour z of vᵢ satisfies `ccwAngle(out, z) ≤ polyAngle i`; (O3) `qExt(vᵢ, vᵢ₊₁) ∉ X`.
- (O2) is correctly oriented: all edges lie in the interior (left, CCW-from-next-to-prev) sector. This matches `nextOuterVert`, which takes the minimal CCW angle from the back edge; I checked a concrete square-plus-interior-neighbour example by hand.
- `exists_outer_boundary` has genuine, satisfiable hypotheses: nonempty, penny, δ ≥ 3, and the `UnitWalkAvoid` form of 2-connectivity. A 7-point hexagonal patch satisfies them.
- It returns all fields **proved**; the module contains no `axiom` or `sorry`. It is therefore neither vacuous nor based on a weakened structure, apart from the missing containment export (M-3).

**`chord_curvature_bound`.** For a unit chord vₐv_b (2 ≤ b−a ≤ m−2), it gives Σ_{a<j<b} deg(vⱼ) + 2 ≤ 4(b−a−1). This equals Lemma A.3 on the sub-polygon Q = vₐ…v_b: (b−a−1)π ≥ Σ(degⱼ−1)·π/3 + 2·π/3 ✓. The consequences `no_chord_of_at_most_one_deg3` and `no_chord_span2_of_deg_ge3` follow.

**Bridge.**
- `alphaPlane X = (UnitDistancePlaneGraph ↑X).indepNum`, proved by two-way injection of independent sets ✓.
- `lower_5_19_of_forall_alphaPlane` turns `∀ X penny, 5|X| ≤ 19·alphaPlane X` into `(5n+18)/19 ≤ g n`, i.e. ⌈5n/19⌉ ≤ g n. It uses `g`'s `sSup` membership with an explicit `BddAbove` witness (collinear integer points) and `Defs.lean`'s exact `g` / `UnitDistancePlaneGraph` ✓.

**`MinimalCounterexample`** = {X penny, 19α(X) < 5|X|, ∀ Y penny with |Y| < |X|, 5|Y| ≤ 19α(Y)}.
- `exists_minimal_counterexample` uses `Nat.find` ✓.
- `hmin_openNb` (Lemma 2.1): 19α(X) ≥ 19|T| + 19α(Y) ≥ 5|X| + 14|T| − 5|N(T)|, which gives 14|T| < 5|N(T)| ✓. `cor_2_2`, `deg_ge_three`, `deg_le_six` (via `unit_circle_card_le_six`) and `two_connected` (Lemma A.1, cut-vertex contradiction) follow.
- `reflect` preserves penny-ness, card, `alphaPlane` (`alphaPlane_image_reflectX`) and minimality (which quantifies over all Y, so it is unaffected) ✓.
- `reflectOuterBoundary` reverses the vertex order, keeping `leftSideVal = true` and polyAngle(i) = original polyAngle(m−1−i), and maps qExt to qExt (`reflectX_qExt`). `isTriEdge_reflect` and `isTriEdge_rotate` are consistent ✓.

**Lemma A.2 lifts.** `directed_lemma_A_2_plane(_strict)` is correctly framed: α_u is CCW from u→v, α_v is CCW from v→y to v→u (the CW angle from v→u), and the conclusions are ≥ π and, in the strict case, > π ✓.

**Lemma A.4 (`outer_defect_curvature`).** Hypotheses: 3 ≤ deg ≤ 6 on the boundary, and R a pairwise-disjoint family of index sets whose vertices have degree 4 with both incident boundary edges triangular and Σ(θ−π) ≥ π/3. Conclusion: d₅ + 2d₆ + b + |R| + 6 ≤ d₃.
- This generalises the paper: it does not require runs to be consecutive or anchored.
- It remains sound because deg-4 vertices with both edges triangular contribute excess disjoint from the non-triangular-edge gaps.
- `outer_deg3_ge_six` (6 ≤ d₃) is the R = ∅ case ✓.

**Lemmas A.5 + A.6.** `exists_right_anchored_nonconcave_run_7` (private) proves the existence of a right-anchored nonconcave triangular 7-run on a rotated boundary. `exists_anchored_strip_7` then reflects and rotates it into `AnchoredStrip7 M.reflect`, with index maps r ↦ 9−r for vertices and r ↦ 8−r for edges; I checked these line by line.

**`AnchoredStrip7` against Proposition 2.3(1)**, with vertex indices v₀…v₉ corresponding to p₋₁…p₈:

| Field | Encodes | Paper ✓ |
|---|---|---|
| `deg_p0` | deg v₁ = 3 | deg p₀ = 3 ✓ |
| `deg_mid` | deg v_{i+2} = 4 for i < 7 | deg p₁…p₇ = 4 ✓ |
| `tri_edges` | qInt(v_{j+1}, v_{j+2}) ∈ X for j < 8 | p_j p_{j+1} triangular, 0 ≤ j ≤ 7 ✓ |
| `anchor_pm1` | deg v₀ = 3 ∨ (deg v₀ = 4 ∧ v₀v₁ triangular) | anchor ✓ |
| `tau_nonneg` / `tau_sum_lt` | 0 ≤ θ(v_{i+2}) − π, Σ < π/3 | τ₁…τ₇ ≥ 0, Σ < π/3 ✓ |
| `pm1_nb_decomp` (theorem) | N(p₋₁) ⊆ {p₀, q₀} ∪ U, \|U\| ≤ 2 | ✓ (proves the apex of p₋₁p₀ equals q₀ via deg p₀ = 3) |

These fields, together with M's δ ≥ 3, Δ ≤ 6, `cor_2_2` and `hmin_openNb`, and C's (O2)/(O3) and `outer_vertex_angle_ge_deg`, are exactly what Lemmas A.7–A.12 consume:
- Re(p₋₁) < ½ follows because p₋₁ = qExt(p₀, p₁) is excluded by (O3).
- The e_j turning relations follow from `polyAngle` = π + τ_j.
- The Lemma A.8 independence sets come from A.7 and the degrees.

I found **no missing field** in `AnchoredStrip7` that blocks Pillar II. `BreakLoc` (5 constructors: none, b1–b4) matches h ∈ {none, 1, 2, 3, 4}. For `StripGeoContext`, see M-4.

## Reproduction

```bash
cd /tmp/gate8a_audit/proj && lake build && lake env lean Gate8aAxioms.lean
python3 /Users/mingyu/erdos-1066/paper/lint_latex.py
tar -tzvf /Users/mingyu/erdos-1066/paper/arxiv_submission.tar.gz; unzip -l /Users/mingyu/erdos-1066/paper/overleaf_project.zip
cd /tmp/gate8a_audit/proj && python3 paper/build_arxiv_bundle.py && shasum -a 256 paper/arxiv_submission.tar.gz   # differs per run (M-1)
```
