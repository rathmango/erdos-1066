# Cycle 8 — Gate 8B Independent Audit (Opus): Pillar II
## `Lower5_19_StripBreak`, `Lower5_19_ClassI`, `Lower5_19_ClassII`

- **Task:** `task_fa74af2f3248`. **Base:** `927afbb` (`v4.0-layer2-pillar1-and-arxiv`) plus the uncommitted 8B delta (3 new modules, 9,486 lines; `Erdos1066.lean` now imports 19 modules).
- **Repository files modified by this audit:** none (`git status --short` is unchanged). All builds and checks ran in `/tmp/gate8b_audit/proj`, with `.lake/packages` symlinked.
- **Artifacts:**
  - `/tmp/gate8b_audit/lake_build.log`
  - `/tmp/gate8b_audit/axioms.out`, `/tmp/gate8b_audit/proj/Gate8bAxioms.lean`
  - `/tmp/gate8b_audit/numcheck.py`

## Verdict: **PASS**

| Severity | Count |
|---|---|
| BLOCKER | 0 |
| MAJOR | 0 |
| MINOR | 2 |
| NIT | 5 |

- The 19-module suite builds cleanly in isolation: 3,218 jobs, exit 0, 0 errors, 0 warnings.
- All 221 public theorems and 12 key definitions depend only on `[propext, Classical.choice, Quot.sound]`.
- Every Pillar II statement I cross-checked is faithful to `paper/main.tex` and to the clauses of `Lower5_19_Cert.lean` it will be connected to. This covers `isSep`'s `baseSepPQT` / `lemB` / `pinL` / `pinR` / `lemD1` / `reSepOne` / `fnfOne` / `d2One`, the `initState` caps, the `refreshAll` D1/D2 caps, `pairSaving`, and the `applyD2Step` guards.
- The `τ₃` bracket and all 8 `memIv` enclosures are verified to 50 digits with no endpoint gaps.
- The two MINOR items are **Pillar III work items, not Pillar II defects**. Pillar III must still discharge some `initState` / `refreshAll` coordinate facts and certificate-trace facts that Pillar II does not provide; all are derivable from the Pillar II API.

---

## 1. Build, hygiene and axioms

- **Build.** `lake build` (isolated): "Build completed successfully (3218 jobs)", 4 min 52 s. 20 "Built Erdos1066…" lines (19 modules + root). `grep -ciE "warning|error"` returns **0**.
- **Source grep** over the 3 new files for `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `@[extern]`, `set_option` (including `maxHeartbeats` / `maxRecDepth`), `macro`, `elab`, `syntax` and `opaque`: **no hits**, apart from docstring mentions of "zero `sorry` / `native_decide`".
- **Public counts:** StripBreak 138 (+16 private), ClassI 41 (+18 private), ClassII 42 (+15 private), for **221** public theorems/lemmas.
- **`#print axioms`** on all 221 plus `StripBreakData`, `IsFlatRun`, `RigidH2Cfg`, `RigidH2Flat5Cfg`, `wStarPt`, `x1PinPt`, `StripBreakData.baseEmb`, `toStripGeoContext`, `outNbs`, `qOutAngle`, `toFrame` and `fromFrame`: **233 entries, all exactly `[propext, Classical.choice, Quot.sound]`; 0 nonstandard.** Private lemmas are covered transitively.
- **Kernel `decide`** is used only for integer interval checks, e.g. `tau3_8d_kernel_ok`, plus the Intervals certificates reused from Gate 7b.

## 2. `Lower5_19_StripBreak.lean`

### 2.1 Frames and indexing

**Frames.**
- `toFrame o e x = rotBack e (x−o)`, with `rotBack e u = (e₀u₀+e₁u₁, −e₁u₀+e₀u₁)`, is a proper rotation:
  - it preserves `cross2` (`rotBack_cross2`), `dot2`, `ccwAngle`, `qInt`/`qExt` and `rot60`/`rotNeg60`;
  - its inverse is `fromFrame o e y = o + rotFromX e y`;
  - it is an isometry (`toFrame_dist`);
  - `toFrame_latPt` gives `(r + s/2, s√3/2)`, identical to `rLat` in Intervals and to `latPt` in Soundness (e₂ = rot60 e₁).
- Orientation is CCW (interior on the left) throughout ✓.

**Paper-indexed accessors.**
- `pPt k` (−1..8), `qPt j = qInt pⱼ pⱼ₊₁` (0..7), `eVec`, `tau1 i` = τᵢ (1..7, 0 outside), `tPt i = qᵢ + rot60 eᵢ₊₁`. The last equals the paper's pᵢ + ω(eᵢ + eᵢ₊₁) ✓.
- `outNbs i = N(qᵢ) ∖ {pᵢ, pᵢ₊₁, qᵢ₋₁, qᵢ₊₁}`.
- `qOutAngle` is measured CCW from qᵢ→pᵢ₊₁.
- Hand check of `exists_ordered_outNbs` on a flat strip: tᵢ − qᵢ = ωeᵢ₊₁ gives 2π/3 − τᵢ₊₁, and tᵢ₋₁ − qᵢ = ω²eᵢ₋₁ gives π + τᵢ. Both are the extreme values of the stated ranges [2π/3 − τᵢ₊₁, 2π/3 + τᵢ] (for s) and [π − τᵢ₊₁, π + τᵢ] (for r) ✓.

### 2.2 `StripBreakData M` — all fields proved; no hidden assumptions

| Field | Meaning | ✓ |
|---|---|---|
| `zMask_lt`, `z0_iff` | `z0 zMask i ↔ τᵢ = 0` for 1 ≤ i ≤ 7; zMask is unique and equals `StripState.z` | ✓ |
| `outNbs_eq`, `s_ne_r`, `outAngle_gap` | Lemma A.8: exactly 2 outward neighbours, ordered s before r with gap ≥ π/3 | ✓ |
| `hOpt_valid` | `isValidHZ` holds: h ∈ {1..4} and `z_{h+1} = 0` | ✓ |
| `break_iff` | `hOpt = some i ↔ sᵢ ≠ rᵢ₊₁` (i = 1..4). Since `hOpt` is a single `Option`, this **encodes uniqueness** (Lemma A.12) | ✓ |

- **`exists_strip_break_data M : Nonempty (StripBreakData M.reflect)`.** It is built from Pillar I's `exists_anchored_strip_7` and kernel-checked with standard axioms, so no unproved assumption enters.
- The τ constraints (τₖ ≥ 0, Σ τₖ < π/3, and hence τₖ < π/3) come from `AnchoredStrip7`.
- `break_turn_sum`: τₕ + 2τₕ₊₁ + τₕ₊₂ ≥ π/3 and τₕ₊₁ > 0 (Lemma A.11).
- `break_strict_cross`: |sₕ − qₕ₊₁| > 1 and |rₕ₊₁ − qₕ| > 1, **strict** as the paper requires.
- `nonbreak_eq_tPt`: sᵢ = rᵢ₊₁ = tᵢ when i is not the break.
- `toStripGeoContext` now carries real data, closing Gate 8A M-4.

**Lemma A.7 / A.9 (`baseSepPQT_sound`).**
- The ranked, ordered case analysis (`baseSepPQT_eq_ranked`) reproduces `StripState.baseSepPQT` exactly:
  - p₋₁ vs any index ≥ 1;
  - p/p with gap ≥ 2;
  - p_a/q_b with a ∉ {b, b+1};
  - p/t always;
  - q/q with gap ≥ 2, or gap 1 with ¬z (via `dist_q_prev_eq_one_iff`);
  - q/t;
  - t/t with gap ≥ 2, or gap 1 with ¬(z ∧ z) (via `dist_t_succ_eq_one_iff`).
- `baseEmb` maps `.t i` only when `isTDef`, matching `initState` vertex creation.
- Exact neighbourhoods `unitNbs_p0`, `unitNbs_pi` (1..7) and `outNbs_card_le_two` (i ≤ 6, which covers the `q₆` cap) support the `initState` ext caps (p₀..p₇: 0; q₁..q₅: 0; q₆: 2) ✓.

## 3. `Lower5_19_ClassI.lean`

**`IsFlatRun B L R`** is `L < R ∧ R ≤ 7 ∧ ∀ L < j ≤ R, τⱼ = 0`, which is exactly `initState`'s `frOk`. In the frame (p_L, e_L), the coordinate lemmas give p_k = (k−L, 0) for k ∈ [L, R+1], q_k = (k−L, 1) for k ∈ [L, R], and t_k = (k−L, 2) for k ∈ [L, R). This matches `initState`'s `regCoord` ranges exactly ✓. `ClassI.reflectX` is an isometry (`reflectX_dist`); polar angles map θ ↦ π − θ ✓.

**Lemma 3.1.** `lemma_3_1_tPt_ext_le_two` gives |N(tᵢ) ∖ {qᵢ, qᵢ₊₁, rᵢ, sᵢ₊₁}| ≤ 2 for non-break i ∈ 1..4, at strip-data level, with no hypotheses beyond the strip data. When i−1 or i+1 is not the break, rᵢ and sᵢ₊₁ are the *points* tᵢ₋₁ and tᵢ₊₁, so this matches `rName` / `sName` ✓.

**Lemma 3.3 against `isSep` — exact coverage:**

| `isSep` clause | Lean | Match |
|---|---|---|
| `lemB` sₕ vs every PQT except qₕ, tₕ₋₁ (h ∈ {2,3}) | `B_sep_sh`: all p₋₁..p₈, all qⱼ (j ≠ h), tₖ (k ∉ {h−1, h}); tₕ does not exist at a break | ✓ |
| `lemB` rₕ₊₁ vs every PQT except qₕ₊₁, tₕ₊₁ | `B_sep_rhp1`: k ∉ {h, h+1} (tₕ undefined) | ✓ |
| `reSepOne` sₕ: (L = h+1 ∧ twoRe ≥ 2) ∨ (L > h+1 ∧ twoRe ≥ 5 − (L−h)) | `re_sep_sh` `hcond`, identical | ✓ |
| `reSepOne` rₕ₊₁: (R = h ∧ twoRe ≤ 2(R−L)) ∨ (R < h ∧ 2(R−L) + (h+1−R) − twoRe ≥ 3) | `re_sep_rhp1` `hcond`, identical | ✓ |
| `pinL` site (−1,2) in frame p_{h+1} vs qₕ | `pinL_sep_q` | ✓ |
| `pinR` site (h−L, 2) vs qₕ₊₁ with R = h | `pinR_sep_q` (`IsFlatRun B L h`) | ✓ |
| `fnfOne` (`flatSepNonflat`) | `flatSepNonflat_sound`, which is the **Bool function itself** lifted for every p/q/t with `baseEmb` | ✓ |
| both vertices have coordinates: `eisNorm2 > 1` | `dist_latPt_gt_one_of_gt` | ✓ |

**Lemma 3.2.** `lemma_3_2_sh_ext_le_two` and `lemma_3_2_rhp1_ext_le_two` hold for h ∈ {2,3} with only `hbrk`. They match the `initState` caps `minExt sₕ 2` / `minExt rₕ₊₁ 2`, and the pinned-break `refreshAll` cap `2 − extraK` with exclusion set {qₕ₊₁, tₕ₊₁, sₕ}.

All strict/non-strict boundary conditions are derived internally at strip-data level, so **nothing blocks instantiation**:
- θ_s ∈ (π/3 − τₕ₊₁, π/3 + τₕ] and θ_r ∈ [2π/3 − τₕ₊₁ − τₕ₊₂, 2π/3), via `break_theta_bounds`;
- a = |sₕ − qₕ₊₁| > 1 strict, via `break_strict_cross`;
- b = |sₕ − rₕ₊₁| ≥ 1 non-strict, via the penny condition, which correctly allows `srAdj`;
- τₕ + τₕ₊₁ + τₕ₊₂ < π/3.

`arc_cover_two_balls` matches the paper's Step 4: a ∈ (1, 2) and b ∈ [1, √3) ✓.

**Lemma 3.4 (D1).** `lemma_3_4_D1_rigid_h3` takes h = 3, τ₃ = 0, s₃r₄ ∈ E, s₃t₂ ∈ E and r₄t₄ ∈ E. It proves:
1. L* = latPt(p_L, e_L)(3−L, 3) for every flat run [L, 3];
2. |r₄ − L*| > 1 (the `isSep` `lemD1` pair);
3. if L* ∈ X, then |N(r₄) ∖ {q₄, t₄, s₃}| ≤ 1 (the `refreshAll` D1 cap).

These match `refreshAll`'s trigger (h = 3, sr, eL, eR, R = 3, (3−L, 3) present). τ₅ is unrestricted, i.e. it covers **all τ₅ ∈ [0, π/3)**: Φ = τ₄ + τ₅ ≥ π/6 follows from `break_turn_sum`, and ψ ∈ (−π/6, 0) is strict because τ₄ > 0 forces τ₅ < π/3. `rigid_h3_pin_s3` places s₃ at (3−L, 2), which is `initState`'s break-split `cPin` for h = 3 ✓. The certificate's h3_TT flat runs (0,3), (1,3) and (2,3) all have R = 3 ✓.

## 4. `Lower5_19_ClassII.lean`

**`τ₃` bracket (50-digit `mpmath`, `/tmp/gate8b_audit/numcheck.py`).**
- τ₃ = arccos(5/6) = 0.585685543457150959617757538477…
- τ₃ − 0.58568554 = 3.457e-9 and 0.58568555 − τ₃ = 6.543e-9 ✓.
- An exact `Int` replay of `cosInit20` plus 13 × `dblCos20` (S20 = 10²⁰) shows:
  - both chains stay non-negative;
  - both final enclosures contain the true cosines;
  - `5·S20 < 6·lo` holds with margin cos − 5/6 = 1.91e-9 against an enclosure error of 1.6e-10;
  - `6·hi < 5·S20` holds with margin 3.62e-9 against an error of 2.7e-11.
- Taylor remainder at t ≤ 6·10⁷ / (8192·10⁸) = 7.324e-5: Mathlib's bound t⁴·5/96 = **1.4988e-18 ≤ 150/S20 = 1.5e-18** ✓. This is tight but valid, and `cosInit20_sound` proves it.

**The 8 `memIv` enclosures** (worst case over τ₃ ∈ (0.58568554, 0.58568555)):

| Lemma | Required range | Enclosure | Margins (lo / hi) |
|---|---|---|---|
| `memIv_remHi_of_le` | [0, π/3 − τ₃] | [0, 0.461513] | 0 / 9.9e-7 |
| `memIv_iTau3_pi3Hi` | [τ₃, π/3] | [0.585685, 1.047198] | 5.4e-7 / 4.5e-7 |
| `memIv_pm1_cert12b` | [τ₃ + 2π/3, 2π] | [2.680079, 6.283186] | 1.6e-6 / 6.9e-7 |
| `memIv_r1_cert7` | [τ₃ + 2π/3, π] | [2.680080, 3.141593] | 6.4e-7 / 3.5e-7 |
| `memIv_r1_cert12b` | [τ₃ + 2π/3, π] | [2.680079, 3.141593] | 1.6e-6 / 3.5e-7 |
| `memIv_y_range` | [2π/3, 2π/3 + τ₃/2] | [yLo, yHi] | 1.0e-7 / 2.1e-6 |
| `memIv_x1_range` | [2π/3 + τ₃/2, 2π/3 + τ₃] | [x1Lo = 2.387237, x1Hi] | **8.7e-7** (the Gate 7 M-1 fix holds) / 3.5e-7 |
| `memIv_y1_range` | [π/3, π/3 + τ₃/2] | [y1Lo, y1Hi] | 5.5e-7 / 1.7e-6 |

The required ranges are the true geometric ones: ang(s₂−r₃) = π + τ₃/2 and ang(w*−s₂) = π/3 + τ₃/2, both proved in `rigid_h2_polar_vectors`. There are no endpoint gaps against Intervals.

**Rigid h = 2 frame.**
- `RigidH2Cfg` = h = 2, τ₂ = τ₄ = 0, s₂r₃ ∈ E, s₂t₁ ∈ E, r₃t₃ ∈ E.
- `rigid_h2_pin_tau3` proves s₂ = latPt(p₁, e₁)(1,2), r₃ = latPt(p₃, e₃)(−1,2), cos τ₃ = 5/6 and sin τ₃ = √11/6, and that e₂ is `polarVec τ₃` in frame (p₃, e₃), consistent with `rE2` and with e₂ = e₃ rotated by +τ₃.
- `rigid_h2_core_coords` / `flat5_coords` map every rigid vertex to `rP1..rT4`, `rS5`.
- **Certificate frame:** all 24 D2 leaves (Y1/Y2a/Y2b: `fr = (3,5)`; Znt/Zta/Ztb: `(3,6)`/`(3,7)`) have **L = 3**, so the D2 lattice frame is (p₃, e₃). This is exactly `latPt (B.pPt 3) (B.eVec 3)` in ClassII ✓.
- `rigid_h2_left_end_coords` (α_{e₀} ∈ [τ₃, π/3], with p₋₁ and r₁ angles) and `right_end_coords` (τ₆, φ = τ₆ + τ₇, α_{s₅}) supply exactly the Cert 12b/12c domains ✓.

**Lemma 4.1 against `pairSaving` (`Cert.lean` 616–623).**
- `pairSaving` needs h = 2, sr, eL, eR, z₂ = z₄ = 1 and z₅ = 0, which is `RigidH2Cfg` plus τ₅ > 0; Lean does not need τ₅ > 0.
- In `initState`, nb(t₃) = {q₃, q₄, r₃} and nb(t₄) = {q₄, q₅, s₅}, since there is no t₃t₄ edge when z₅ = 0.
- `lemma_4_1_pair_overlap` bounds |(N(t₃) ∖ {q₃, q₄, r₃, t₄}) ∪ (N(t₄) ∖ {q₄, q₅, t₃, s₅})| ≤ 3 = 2 + 2 − 1 ✓.
- `DetailedSoundModel.lemC_overlap` asks for extSet(t₃) ∩ extSet(t₄) ≠ ∅. This is dischargeable from the ≤ 3 bound by padding the smaller extSet with a point of the other (cardinality stays ≤ 2), so the observation is noted only.

**Lemma 4.2 / D2 against `applyD2Step` / `refreshAll` / `isSep`:**

| Certificate mechanism | Lean | Match |
|---|---|---|
| `d2Y1` / `d2Wstar` forced y ∈ N(r₃) ∖ nb(r₃) = ∖ {q₃, t₃, s₂, L₋₁,₃} (with (−1,3) present) | `d2_y_angle_enclosure`: αy ∈ [2π/3, 2π/3 + τ₃/2], and y ∼ s₂ ↔ y = w* | ✓ |
| `d2X1` forced x₁ ∈ N(s₂) ∖ {q₂, t₁, r₃, w*} | `d2_x1_angle_enclosure`: x₁ ∼ w* ↔ x₁ = x1pin | ✓ |
| Y1 caps `minExt s₂ 1`, `minExt L₋₁,₃ 1` ((−1,3), (−1,4), (0,3) present) | `d2_Y1_s2_cap`, `d2_Y1_Lm13_cap` (same exclusion sets) | ✓ |
| `minExt L₋₁,₃ (5 − occ)` (w*, (0,3) present) | `lemma_4_2_1_deg_Lm13_le_five_strip` (needs only w* ∈ X) | ✓ |
| w* caps 2 / 1 (with/without (−2,4)); Y2b with x₁ in nb | `d2_Y2a/Y2b_wstar_before/after_cap` | ✓ |
| `minExt t₁ 1` (Y2b/Ztb); nb(t₁) = {q₁, q₂, r₁, s₂} | `d2_Y2b_t1_cap` (same set) | ✓ |
| `d2Z` (ext s₂ = ext r₃ = 2, forcing) | `d2_Z_forces_wstar_and_y1` (`hcard1/2 = 2`, which is the equality-forcing output) | ✓ |
| `hasY1nt`: `setExt t₃ 0`, `setExt r₃ 0` | `d2_Znt_t3_zero` (needs L₀,₃ ∈ X: see m-2); r₃'s 2 extras are exactly {w*, y₁} | ✓ |
| `d2One` w* (all non-D2 except s₂, r₃; lattice except (−2,3)) | `d2_cert12_wstar_sep`: p₋₁..p₈, q₀..q₇, r₁, t₁, t₃, t₄, s₅ + all 16 `allD2LatCoords` | ✓ |
| `d2One` x₁ (all with coordinates; all others except nb, r₁, p₋₁, p₀, q₀) | `d2_cert12_x1pin_sep` (includes t₁), `d2_cert12_x1_sep` | ✓ |
| `d2One` y (except r₃, L₋₁,₃, s₂, r₁, s₅; coordinates ≠ (−2,3), (−2,4)) | `d2_cert12_y_sep` (lattice minus (−1,3), (−2,4)) | ✓ |
| `d2One` y₁nt (except r₃, D2; coordinates ∉ {(−1,3), (−1,4), (−2,3), (−2,4)}) | `d2_cert12_y1_sep` + `d2_Znt_y1_sep_L03_Lm25` | ✓ |
| Cert 12b/12c ends {p₋₁, p₀, q₀, p₇, p₈, q₆, q₇, s₅}, and {w*, y₁} vs r₁ | `d2_cert12_ends_sep` | ✓ |

**Excluded on purpose (handled by branch hypotheses):** (y, s₂) in Y1, (x₁, w*) in Y2a, (y₁, t₃) in Z_notouch, and `lemB`'s (sₕ, tₕ₋₁) when eL = false, (sₕ, rₕ₊₁) when ¬sr, (rₕ₊₁, tₕ₊₁) when eR = false. These follow from the bucket's adjacency facts plus the penny condition (dist ≥ 1 and ≠ 1). `sep_nonadj` needs only dist ≠ 1.

---

## 5. Findings

| ID | Sev. | Location | Finding and remediation |
|---|---|---|---|
| m-1 | **MINOR** (Pillar III work item) | Cert `initState` L.585–596; `refreshAll` L.395–440 | **Pillar II pins break and flank vertices only in special cases.** It provides `rigid_h3_pin_s3` (h = 3) and `rigid_h2_pin_tau3` (h = 2 under the full `RigidH2Cfg`). Pillar III must still prove the following `coord_eq` / `atCoord_eq` facts in general. Each is derivable in a few lines from `qOutAngle_s/r_bounds`, `outNbs_eq` and `OuterFace.common_unit_circle_other`, the same pattern ClassII uses at L.387–412. (a) `initState` break-split pin: sₕ = latPt(p_L, e_L)(h−L, 2) when eL holds and qₕ, tₕ₋₁ lie on the lattice (h = 2 needs flat [L, 2] with L ≤ 1, e.g. buckets h2_TF, h2_TT_dir with z₂ = 1). (b) rₕ₊₁ = latPt(p_{h+1}, e_{h+1})(−1, 2) when eR holds and flat [h+1, R ≥ h+2] (h ∈ {2,3}). (c) the `refreshAll` flank merges: site (−1,2) is r_L when L = 1 or L−1 = h; site (0,2) is r₁ when L = 0; site (R−L, 2) is s_R; site (5−L, 2) is s₅. (d) the `(−1,1)` / `(R−L+1,1)` caps (q_{L−1} or q_{R+1} lies within 2 sin(τ/2) < 1 of the site) and the extra-edge bookkeeping. Recommend a `Lower5_19_LatticeFlank.lean` helper module at the start of Pillar III. |
| m-2 | **MINOR** (Pillar III certificate-trace obligations) | Cert `refreshAll` L.509–510; `isSep` `d2One` L.355–380 | Some Pillar II lemmas need facts that the certificate rules use but do not guard. (a) `refreshAll` sets `ext(t₃) = 0` whenever `hasY1nt`, but `d2_Znt_t3_zero` needs `L₀,₃ ∈ X`. In all 4 Znt leaves, round 0 commits `lat 0 3` (lattice step at t₄) before the `d2Z` step (`replayRound` runs lattice steps first, then D2), so it holds, but Pillar III must prove it, e.g. by `decide` over `cert_h2_Znt`. (b) The `d2One` "all lattice vertices" clauses are covered by Lean only for `allD2LatCoords` and the named base vertices. Pillar III must check by `decide` that every lattice coordinate created in the 24 D2 leaves lies in `allD2LatCoords` ∪ {base coordinates} ∪ {(−2,3)}; the Python audit established this, but it is not in Lean. (c) `lemC_overlap` padding (§4) and the trivial branch-hypothesis separations listed above must be stated explicitly. |
| n-1 | NIT | `ClassI.lean` module docstring | It cites `dist_polarVec_arc_le` / `dist_polarVec_arc_lt`; the actual names are `dist_polarVec_upper_le` / `_lt` (L.1613, L.1678). |
| n-2 | NIT | `ClassII.lean` docstring §5 | It says the x₁ / y / y₁ lifts cover "all strip vertices … r₁, t₁, t₃, t₄, s₅". By design `d2_cert12_x1_sep` omits t₁ and r₁, `d2_cert12_y_sep` omits r₁, and `d2_cert12_y1_sep` omits t₃. This matches `isSep`'s exclusions, but the docstring overstates. |
| n-3 | NIT | `ClassII.lean:850` | `lemma_4_1_pair_overlap` is stated as a union of per-vertex differences, not the paper's (N(t₃) ∪ N(t₄)) ∖ {q₃, q₄, q₅, r₃, s₅}. The two are equivalent given the Lemma A.7/A.9 separations, and the Lean form is the one Pillar III needs; consider a one-line remark in the docstring. |
| n-4 | NIT | `ClassII.lean:137–178` | `cosInit20`'s +150 slack exceeds the Mathlib Taylor bound by only 0.08% (1.4988e-18 vs 1.5e-18). It is sound and proved, but `+200` would be more robust if the step count or scale ever changes. |
| n-5 | NIT | `StripBreak.lean:376–393` | The paper-indexed accessors return defaults outside their ranges (`pPt` returns p₋₁; `tau1` returns 0; `rPt`/`sPt` return index 1). This is safe because every lemma carries range hypotheses, but Pillar III should never rely on out-of-range values. |

## 6. Pillar III readiness summary

No statement in StripBreak, ClassI or ClassII has an undischargeable hypothesis, a frame or sign mismatch, or an exclusion set that disagrees with `Cert.lean`'s model neighbour lists. The remaining bridge consists of:
- the flank/pin/cap coordinate lemmas (m-1);
- the per-leaf `decide` facts (m-2);
- the general `DetailedSoundModel` construction and preservation planned for `Lower5_19_Invariant.lean` / `Lower5_19_Main.lean`.

## Reproduction

```bash
cd /tmp/gate8b_audit/proj && lake build && lake env lean Gate8bAxioms.lean
cd /Users/mingyu/erdos-1066 && uv run --directory experiments python /tmp/gate8b_audit/numcheck.py
```
