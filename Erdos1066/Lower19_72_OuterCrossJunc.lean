module

public import Erdos1066.Lower19_72_OuterV6Classes

@[expose] public section

/-!
# Cross-Junction Free Pairs and the Full v6 `hedge0` Bridge on `OuterBoundary C` (`19 / 72`)

Zero-`sorry`, zero-`native_decide` layer (Wave 3.75B) between the flank-bin / zone-certificate
calculus of `OuterV6Classes` and the interval classifier (`OuterClassify`, Wave 4). It replaces
the in-interval free-flank model of `OuterV6Classes` (`LFlankFree` / `RFlankFree`) by the
Python-faithful STRADDLING model: a v6 edge credit is paid by concavity on BOTH sides of the
degree-3 junction `u = deg3Idx C (cycNext r)`.

Indexing: `intConc C r j` is the concavity of the interior vertex `p_{j+1}` of interval `r`,
`intApex C r k = q_k` the apex over edge `k`, `D = intLen C r`, `r' = cycNext r`.

## Part 0: the plane law

At a `tri4`–`tri4` junction `u` the last inner apex `q_{D-2}(r)` and the first inner apex
`q_1(r')` are NOT consecutive: between them sits the shared junction apex `z`, a unit neighbour
of the THREE boundary vertices `p_{D-1}(r)`, `u`, `p_1(r')`. So `GeomBook.s2_s3_sum_bound` /
`outer_free_tri4_arccos` do not apply. With `s` the right-leaning upper neighbour of `q_{D-2}(r)`
and `t` the left-leaning upper neighbour of `q_1(r')`,

  `s = u - uVec θ + uVec (θ + x + 2π/3) + uVec (θ + π/3 + x')`,
  `t = u + uVec (θ + π/3) + uVec (θ + 2π/3 - y) + uVec (θ + π - y')`,

(`x, a₂` / `y, b₂` the near / far concavities of the left / right side, `0 ≤ x' ≤ x + a₂`,
`0 ≤ y' ≤ y + b₂`) and `1 ≤ dist s t`:

* `crossJunc_plane_arccos`: `arccos (5/6) ≤ x + a₂ + y + b₂` (sharp). Proof: in the frame of the
  junction bisector `dist s t ^ 2 = a ^ 2 + b ^ 2`; the point `(a, b)` lies in the polygon
  `a ≤ ρ cos (π/6 - φ)`, `(√3/2) a ± b/2 ≤ ρ cos φ`, `|b| ≤ ρ sin (π/6 + φ)` with
  `φ = (x + a₂ + y + b₂) / 2`, `ρ = 2√3 sin φ`, whose vertices lie on the circle of radius `ρ`.
  Triangle-inequality estimates only give `≈ 28.7°`.
* `crossJunc_plane_half_right` / `crossJunc_plane_half_left`: `π/6 ≤ x + a₂ + y + b₂ / 2` and
  `π/6 ≤ a₂ / 2 + x + y + b₂`: the FAR vertex of one side counts `1/2`. (The form with BOTH
  vertices of one side halved, `π/6 ≤ (a₂ + x) / 2 + y + b₂ / 2`, is false across a junction:
  `x = arccos (5/6)`, all else `0`.)

## Part 1: the junction on `C`

* `intVert_add_intLen`, `cleanAt_add_intLen`, `intConc_add_intLen`, `intApex_add_intLen`,
  `apexUpper_add_intLen`: the walk frame of `r` continued past `u` is the frame of `r'`.
* `TriJunction.geometry`, `TriJunction.half_turns`, `triJunction_frame`:
  `bdBetaIn u = bdAlphaOut u = π/3`, `polyAngle u = 2π/3`, heading jump `+π/3`,
  `bdFirstOutNb u = bdFirstInNb u`, shared apex `q_{D-1}(r) = q_0(r')`.
* `CrossFreeAt C r n`, `crossJunc_freePair_ge`, `crossJunc_freePair_gt_335`: the straddling
  unmerged free pair is worth `> 335` tenth-degrees on the LAST two interior vertices of `r` and
  the FIRST two interior vertices of `r'`.

## Part 2: flank witnesses and `JuncEdge`

Slack model (zero double counting): the exposed slack of a flank is its consumed concavity `e`
(a `ConcCredit` on a flank window, `RFreeAt.concCredit`, `LFreeAt.concCredit`,
`R1TauAt.concCredit`, `L1TauAt.concCredit`) minus the reserve `ρ` kept by the node weight
(`zoneCert_of_flank_reserves`); this is the model of `M1LeftSide` / `M1RightSide` /
`M1Side.reserve`. `JuncEdge C r w sR sL` has one constructor per branch of the Python
`legal_out` table and `JuncEdge.hedge0` proves `-(w) * ddeg ≤ sR + sL`:

| branch                               | `w`                 | constructor / lemma               |
|--------------------------------------|---------------------|-----------------------------------|
| `em = 1, 2`, no credit               | `0`                 | `zero`                            |
| `(R_free, L_free, 0)`                | `-335`              | `freeFree`                        |
| `(R_free, L_1tau, 0)`                | `-265` / `-264`     | `free_l1tau`, `free_l1tau_264`    |
| `(R_1tau, L_free, 0)`                | `-265` / `-264`     | `r1tau_free`, `r1tau_free_264`    |
| `(R_free, L_2tau)`, `(R_2tau, L_free)` | `-277`            | `free_l2tau`, `r2tau_free`        |
| `(R_free / R_1tau, M1)`              | `-290 / -210`, `-140 / -60` | `sideM1` via `m1_lo_juncEdges`, `m1_hi_juncEdges` |
| `(M1, L_free / L_1tau)`              | `-290 / -210`, `-140 / -60` | `m1Side` via `m1_lo_juncEdges`, `m1_hi_juncEdges` |

The `1τ` laws use the half-weighted junction bound plus the in-interval half bound of the node's
own `τ` (`freePair_conc_ge`): `600 = 335 (node) + 265 (edge)`. For the `h = 3` `12τ` flanks the
node-side input is the inner half-credit `π/6 ≤ τ'_2 / 2 + inner` (an in-interval statement).

## Part 3: the Wave-4 interface

`hedge0_of_outerBoundary_v6`, `cyclic_v6_edge_credit_sum_ge_3600`,
`mkOuterAssignment_of_v6FlankBins`, `exists_outerAssignment_of_v6FlankBins`: per-interval
`ZoneCert`s, `hiT` excesses, flank bins (`flankBin_exists_mem`) and per-junction `JuncEdge`s give
a complete `OuterAssignment M C` with no `hedge0` hypothesis.
-/

namespace Erdos1066.Lower19_72.OuterCrossJunc

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.IntervalKernel
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterStripClass
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterM1
open Erdos1066.Lower19_72.OuterV6Classes

/-! ## Part 0: The sharp plane inequality across a `tri4`–`tri4` junction -/

section PlaneLaw

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

/-- **Polygon-in-disk lemma (upper half).** A point `(a, b)` of the first quadrant cut out by the
three half-planes `a ≤ ρ cos (π/6 - φ)`, `(√3/2) a + b/2 ≤ ρ cos φ`, `b ≤ ρ sin (π/6 + φ)`
(`ρ = 2√3 sin φ`, `s = sin φ`, `k = cos φ`) lies in the disk of radius `ρ`. -/
private lemma poly_disk_pos {a b s k r3 : ℝ} (hr3 : r3 ^ 2 = 3) (hr3pos : 0 < r3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hk : 0 < k) (hsk : s ^ 2 + k ^ 2 = 1)
    (h1 : a ≤ 3 * s * k + r3 * s ^ 2)
    (h2 : r3 / 2 * a + b / 2 ≤ 2 * r3 * s * k)
    (h3 : b ≤ r3 * s * k + 3 * s ^ 2) :
    a ^ 2 + b ^ 2 ≤ 12 * s ^ 2 := by
  have hrk : 0 < r3 * k := mul_pos hr3pos hk
  have hrs : 0 ≤ r3 * s := mul_nonneg hr3pos.le hs
  have hC1 : 0 < r3 / 2 * k + s / 2 := by linarith
  have hS3 : 0 < k / 2 + r3 / 2 * s := by linarith
  by_cases hA : b * (r3 / 2 * k + s / 2) < a * (k / 2 - r3 / 2 * s)
  · -- polar angle below `π/6 - φ`: the vertical side `a ≤ ρ cos (π/6 - φ)` decides
    have e1 : (b * (r3 / 2 * k + s / 2)) ^ 2 ≤ (a * (k / 2 - r3 / 2 * s)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hb hC1.le) hA.le 2
    have h1' : a ≤ 2 * r3 * s * (r3 / 2 * k + s / 2) := by
      have : 2 * r3 * s * (r3 / 2 * k + s / 2) = 3 * s * k + r3 * s ^ 2 := by
        linear_combination (s * k) * hr3
      linarith
    have e2 : a ^ 2 ≤ (2 * r3 * s * (r3 / 2 * k + s / 2)) ^ 2 := pow_le_pow_left₀ ha h1' 2
    have e3 : a ^ 2 * (r3 / 2 * k + s / 2) ^ 2 + a ^ 2 * (k / 2 - r3 / 2 * s) ^ 2 = a ^ 2 := by
      linear_combination (a ^ 2 * (k ^ 2 + s ^ 2) / 4) * hr3 + a ^ 2 * hsk
    have e4 : (2 * r3 * s * (r3 / 2 * k + s / 2)) ^ 2 =
        12 * s ^ 2 * (r3 / 2 * k + s / 2) ^ 2 := by
      linear_combination (4 * s ^ 2 * (r3 / 2 * k + s / 2) ^ 2) * hr3
    have key : (a ^ 2 + b ^ 2) * (r3 / 2 * k + s / 2) ^ 2 ≤
        12 * s ^ 2 * (r3 / 2 * k + s / 2) ^ 2 := by
      linarith [e1, e2, e3, e4]
    exact le_of_mul_le_mul_right key (by positivity)
  · by_cases hC : a * (k / 2 + r3 / 2 * s) < b * (r3 / 2 * k - s / 2)
    · -- polar angle above `π/6 + φ`: the horizontal side `b ≤ ρ sin (π/6 + φ)` decides
      have e1 : (a * (k / 2 + r3 / 2 * s)) ^ 2 ≤ (b * (r3 / 2 * k - s / 2)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ha hS3.le) hC.le 2
      have h3' : b ≤ 2 * r3 * s * (k / 2 + r3 / 2 * s) := by
        have : 2 * r3 * s * (k / 2 + r3 / 2 * s) = r3 * s * k + 3 * s ^ 2 := by
          linear_combination (s ^ 2) * hr3
        linarith
      have e2 : b ^ 2 ≤ (2 * r3 * s * (k / 2 + r3 / 2 * s)) ^ 2 := pow_le_pow_left₀ hb h3' 2
      have e3 : b ^ 2 * (r3 / 2 * k - s / 2) ^ 2 + b ^ 2 * (k / 2 + r3 / 2 * s) ^ 2 = b ^ 2 := by
        linear_combination (b ^ 2 * (k ^ 2 + s ^ 2) / 4) * hr3 + b ^ 2 * hsk
      have e4 : (2 * r3 * s * (k / 2 + r3 / 2 * s)) ^ 2 =
          12 * s ^ 2 * (k / 2 + r3 / 2 * s) ^ 2 := by
        linear_combination (4 * s ^ 2 * (k / 2 + r3 / 2 * s) ^ 2) * hr3
      have key : (a ^ 2 + b ^ 2) * (k / 2 + r3 / 2 * s) ^ 2 ≤
          12 * s ^ 2 * (k / 2 + r3 / 2 * s) ^ 2 := by
        linarith [e1, e2, e3, e4]
      exact le_of_mul_le_mul_right key (by positivity)
    · -- polar angle in `[π/6 - φ, π/6 + φ]`: the slanted side decides
      rw [not_lt] at hA hC
      have hB1 : (-(a / 2) + r3 / 2 * b) * k ≤ (r3 / 2 * a + b / 2) * s := by
        have : (-(a / 2) + r3 / 2 * b) * k - (r3 / 2 * a + b / 2) * s =
            b * (r3 / 2 * k - s / 2) - a * (k / 2 + r3 / 2 * s) := by ring
        linarith
      have hB2 : -((r3 / 2 * a + b / 2) * s) ≤ (-(a / 2) + r3 / 2 * b) * k := by
        have : -((-(a / 2) + r3 / 2 * b) * k) - (r3 / 2 * a + b / 2) * s =
            a * (k / 2 - r3 / 2 * s) - b * (r3 / 2 * k + s / 2) := by ring
        linarith
      have e1 : ((-(a / 2) + r3 / 2 * b) * k) ^ 2 ≤ ((r3 / 2 * a + b / 2) * s) ^ 2 :=
        sq_le_sq' hB2 hB1
      have ha' : 0 ≤ r3 / 2 * a + b / 2 := by
        have := mul_nonneg hr3pos.le ha
        linarith
      have e2 : (r3 / 2 * a + b / 2) ^ 2 ≤ (2 * r3 * s * k) ^ 2 := pow_le_pow_left₀ ha' h2 2
      have e3 : (r3 / 2 * a + b / 2) ^ 2 + (-(a / 2) + r3 / 2 * b) ^ 2 = a ^ 2 + b ^ 2 := by
        linear_combination ((a ^ 2 + b ^ 2) / 4) * hr3
      have e4 : (2 * r3 * s * k) ^ 2 = 12 * s ^ 2 * k ^ 2 := by
        linear_combination (4 * s ^ 2 * k ^ 2) * hr3
      have e5 : (r3 / 2 * a + b / 2) ^ 2 * k ^ 2 + (r3 / 2 * a + b / 2) ^ 2 * s ^ 2 =
          (r3 / 2 * a + b / 2) ^ 2 := by
        linear_combination (r3 / 2 * a + b / 2) ^ 2 * hsk
      have key : (a ^ 2 + b ^ 2) * k ^ 2 ≤ 12 * s ^ 2 * k ^ 2 := by
        have e6 : (a ^ 2 + b ^ 2) * k ^ 2 =
            (r3 / 2 * a + b / 2) ^ 2 * k ^ 2 + ((-(a / 2) + r3 / 2 * b) * k) ^ 2 := by
          rw [← e3]; ring
        have e7 : ((r3 / 2 * a + b / 2) * s) ^ 2 = (r3 / 2 * a + b / 2) ^ 2 * s ^ 2 := by ring
        linarith [e1, e2, e4, e5, e6, e7]
      exact le_of_mul_le_mul_right key (by positivity)

/-- **Polygon-in-disk lemma**, both signs of `b`. -/
private lemma poly_disk {a b s k r3 : ℝ} (hr3 : r3 ^ 2 = 3) (hr3pos : 0 < r3)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hk : 0 < k) (hsk : s ^ 2 + k ^ 2 = 1)
    (h1 : a ≤ 3 * s * k + r3 * s ^ 2)
    (h2 : r3 / 2 * a + b / 2 ≤ 2 * r3 * s * k) (h2' : r3 / 2 * a - b / 2 ≤ 2 * r3 * s * k)
    (h3 : b ≤ r3 * s * k + 3 * s ^ 2) (h3' : -b ≤ r3 * s * k + 3 * s ^ 2) :
    a ^ 2 + b ^ 2 ≤ 12 * s ^ 2 := by
  rcases le_total 0 b with hb | hb
  · exact poly_disk_pos hr3 hr3pos ha hb hs hk hsk h1 h2 h3
  · have h := poly_disk_pos hr3 hr3pos ha (neg_nonneg.mpr hb) hs hk hsk h1 (by linarith) h3'
    have e : (-b) ^ 2 = b ^ 2 := by ring
    linarith

/-- The four component bounds behind the polygon-in-disk argument. With `c = x + a₂`,
`d = y + b₂` the caps on the phase offsets `x' ≤ c`, `y' ≤ d` and `c + d ≤ π/3`, the rotated
components `a` (along the junction bisector) and `b` of the difference of the two free neighbours
satisfy the three polygon constraints for `φ = (c + d) / 2`. -/
private lemma cj_bounds {x x' c y y' d : ℝ}
    (hx0 : 0 ≤ x) (hxc : x ≤ c) (hx'0 : 0 ≤ x') (hx'c : x' ≤ c)
    (hy0 : 0 ≤ y) (hyd : y ≤ d) (hy'0 : 0 ≤ y') (hy'd : y' ≤ d)
    (hT : c + d ≤ Real.pi / 3) :
    0 ≤ Real.sqrt 3 + Real.sin x + Real.sin y - Real.sin (Real.pi / 3 - x') -
        Real.sin (Real.pi / 3 - y') ∧
    Real.sqrt 3 + Real.sin x + Real.sin y - Real.sin (Real.pi / 3 - x') -
        Real.sin (Real.pi / 3 - y') ≤
      3 * Real.sin ((c + d) / 2) * Real.cos ((c + d) / 2) +
        Real.sqrt 3 * Real.sin ((c + d) / 2) ^ 2 ∧
    Real.sqrt 3 / 2 * (Real.sqrt 3 + Real.sin x + Real.sin y - Real.sin (Real.pi / 3 - x') -
        Real.sin (Real.pi / 3 - y')) +
      (Real.cos y - Real.cos x + Real.cos (Real.pi / 3 - y') - Real.cos (Real.pi / 3 - x')) / 2 ≤
      2 * Real.sqrt 3 * Real.sin ((c + d) / 2) * Real.cos ((c + d) / 2) ∧
    Real.cos y - Real.cos x + Real.cos (Real.pi / 3 - y') - Real.cos (Real.pi / 3 - x') ≤
      Real.sqrt 3 * Real.sin ((c + d) / 2) * Real.cos ((c + d) / 2) +
        3 * Real.sin ((c + d) / 2) ^ 2 := by
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ c := le_trans hx0 hxc
  have hd0 : 0 ≤ d := le_trans hy0 hyd
  obtain ⟨r3, hr3def⟩ : ∃ r3 : ℝ, r3 = Real.sqrt 3 := ⟨_, rfl⟩
  have hr3 : r3 ^ 2 = 3 := by rw [hr3def]; exact sqrt3_sq
  have hr3pos : 0 < r3 := by rw [hr3def]; exact sqrt3_pos
  have hs3 : Real.sin (Real.pi / 3) = r3 / 2 := by rw [hr3def, Real.sin_pi_div_three]
  have hc3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hs6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hc6 : Real.cos (Real.pi / 6) = r3 / 2 := by rw [hr3def, Real.cos_pi_div_six]
  rw [← hr3def]
  -- half-angle atoms
  obtain ⟨σc, hσc⟩ : ∃ σc : ℝ, σc = Real.sin (c / 2) := ⟨_, rfl⟩
  obtain ⟨κc, hκc⟩ : ∃ κc : ℝ, κc = Real.cos (c / 2) := ⟨_, rfl⟩
  obtain ⟨σd, hσd⟩ : ∃ σd : ℝ, σd = Real.sin (d / 2) := ⟨_, rfl⟩
  obtain ⟨κd, hκd⟩ : ∃ κd : ℝ, κd = Real.cos (d / 2) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = Real.sin ((c + d) / 2) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Real.cos ((c + d) / 2) := ⟨_, rfl⟩
  rw [← hSdef, ← hKdef]
  have hp : σc ^ 2 + κc ^ 2 = 1 := by rw [hσc, hκc]; exact Real.sin_sq_add_cos_sq _
  have hq : σd ^ 2 + κd ^ 2 = 1 := by rw [hσd, hκd]; exact Real.sin_sq_add_cos_sq _
  have hSK : S ^ 2 + K ^ 2 = 1 := by rw [hSdef, hKdef]; exact Real.sin_sq_add_cos_sq _
  have hσc0 : 0 ≤ σc := by
    rw [hσc]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hσd0 : 0 ≤ σd := by
    rw [hσd]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hSc : Real.sin c = 2 * σc * κc := by
    rw [hσc, hκc]
    have := Real.sin_two_mul (c / 2)
    rwa [show 2 * (c / 2) = c by ring] at this
  have hCc : Real.cos c = 1 - 2 * σc ^ 2 := by
    have := Real.cos_two_mul (c / 2)
    rw [show 2 * (c / 2) = c by ring, ← hκc] at this
    linarith
  have hSd : Real.sin d = 2 * σd * κd := by
    rw [hσd, hκd]
    have := Real.sin_two_mul (d / 2)
    rwa [show 2 * (d / 2) = d by ring] at this
  have hCd : Real.cos d = 1 - 2 * σd ^ 2 := by
    have := Real.cos_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring, ← hκd] at this
    linarith
  have hS : S = σc * κd + κc * σd := by
    rw [hSdef, hσc, hκc, hσd, hκd, show (c + d) / 2 = c / 2 + d / 2 by ring, Real.sin_add]
  have hK : K = κc * κd - σc * σd := by
    rw [hKdef, hσc, hκc, hσd, hκd, show (c + d) / 2 = c / 2 + d / 2 by ring, Real.cos_add]
  have hsinT : Real.sin (c + d) = 2 * S * K := by
    rw [hSdef, hKdef]
    have := Real.sin_two_mul ((c + d) / 2)
    rwa [show 2 * ((c + d) / 2) = c + d by ring] at this
  have hcosT : Real.cos (c + d) = 1 - 2 * S ^ 2 := by
    have := Real.cos_two_mul ((c + d) / 2)
    rw [show 2 * ((c + d) / 2) = c + d by ring, ← hKdef] at this
    linarith
  -- expansions at `x'`, `y'`
  have exs : Real.sin (Real.pi / 3 - x') = r3 / 2 * Real.cos x' - 1 / 2 * Real.sin x' := by
    rw [Real.sin_sub, hs3, hc3]
  have exc : Real.cos (Real.pi / 3 - x') = 1 / 2 * Real.cos x' + r3 / 2 * Real.sin x' := by
    rw [Real.cos_sub, hs3, hc3]
  have eys : Real.sin (Real.pi / 3 - y') = r3 / 2 * Real.cos y' - 1 / 2 * Real.sin y' := by
    rw [Real.sin_sub, hs3, hc3]
  have eyc : Real.cos (Real.pi / 3 - y') = 1 / 2 * Real.cos y' + r3 / 2 * Real.sin y' := by
    rw [Real.cos_sub, hs3, hc3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `0 ≤ a`
    have m1 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
    have m2 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith)
    have m3 : Real.sin (Real.pi / 3 - x') ≤ r3 / 2 := by
      rw [← hs3]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have m4 : Real.sin (Real.pi / 3 - y') ≤ r3 / 2 := by
      rw [← hs3]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith
  · -- `a ≤ ρ cos (π/6 - φ)`
    have n1 : Real.sin x ≤ Real.sin c :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxc
    have n2 : Real.sin y ≤ Real.sin d :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hyd
    have n3 : Real.sin (Real.pi / 3 - c) ≤ Real.sin (Real.pi / 3 - x') :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have n4 : Real.sin (Real.pi / 3 - d) ≤ Real.sin (Real.pi / 3 - y') :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have e3c : Real.sin (Real.pi / 3 - c) = r3 / 2 * Real.cos c - 1 / 2 * Real.sin c := by
      rw [Real.sin_sub, hs3, hc3]
    have e3d : Real.sin (Real.pi / 3 - d) = r3 / 2 * Real.cos d - 1 / 2 * Real.sin d := by
      rw [Real.sin_sub, hs3, hc3]
    have hK0 : 0 ≤ r3 * K - 3 * S := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0 ≤ Real.pi / 6 - (c + d) / 2 by linarith) (by linarith)
      rw [Real.sin_sub, hs6, hc6, ← hSdef, ← hKdef] at h
      have h2 := mul_nonneg hr3pos.le h
      have h3 : r3 * (1 / 2 * K - r3 / 2 * S) = r3 * K / 2 - 3 * S / 2 := by
        linear_combination (-S / 2) * hr3
      linarith
    have hid : 3 * S * K + r3 * S ^ 2 -
        (3 * σc * κc + 3 * σd * κd + r3 * (σc ^ 2 + σd ^ 2)) =
        2 * σc * σd * (r3 * K - 3 * S) := by
      rw [hS, hK]
      linear_combination (3 * σc * κc + r3 * σc ^ 2) * hq + (3 * σd * κd + r3 * σd ^ 2) * hp
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hσc0) hσd0) hK0
    have hr1 : r3 * σc ^ 2 = r3 / 2 * (1 - Real.cos c) := by rw [hCc]; ring
    have hr2 : r3 * σd ^ 2 = r3 / 2 * (1 - Real.cos d) := by rw [hCd]; ring
    linarith
  · -- slanted side
    have o1 : Real.sin (x - Real.pi / 6) ≤ Real.sin (c - Real.pi / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have o2 : Real.sin (y + Real.pi / 6) ≤ Real.sin (d + Real.pi / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have o3 : Real.cos c ≤ Real.cos x' :=
      Real.cos_le_cos_of_nonneg_of_le_pi hx'0 (by linarith) hx'c
    have o4 : Real.sin (y' - Real.pi / 6) ≤ Real.sin (d - Real.pi / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_sub, hs6, hc6, Real.sin_sub, hs6, hc6] at o1
    rw [Real.sin_add, hs6, hc6, Real.sin_add, hs6, hc6] at o2
    rw [Real.sin_sub, hs6, hc6, Real.sin_sub, hs6, hc6] at o4
    have hE : Real.cos (Real.pi / 3 - c / 2) ≤ Real.cos (c / 2 + d) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_sub, hs3, hc3, Real.cos_add, hCd, hSd, ← hσc, ← hκc] at hE
    have hid2 : 2 * r3 * S * K - (r3 * σc * κc + 3 * σc ^ 2 + 2 * r3 * σd * κd) =
        2 * r3 * σc * ((κc * (1 - 2 * σd ^ 2) - σc * (2 * σd * κd)) -
          (1 / 2 * κc + r3 / 2 * σc)) := by
      rw [hS, hK]
      linear_combination (2 * r3 * σc * κc) * hq + (2 * r3 * σd * κd) * hp + σc ^ 2 * hr3
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr3pos.le) hσc0)
      (sub_nonneg.mpr hE)
    have q1 : r3 * (r3 * Real.cos x') = 3 * Real.cos x' := by
      linear_combination Real.cos x' * hr3
    have q2 : r3 * (r3 * Real.cos y') = 3 * Real.cos y' := by
      linear_combination Real.cos y' * hr3
    have q3 : r3 * r3 = 3 := by linear_combination hr3
    have hb1 : r3 * (2 * σc * κc) = 2 * (r3 * σc * κc) := by ring
    have hb2 : r3 * (2 * σd * κd) = 2 * (r3 * σd * κd) := by ring
    rw [exs, exc, eys, eyc]
    rw [hSc, hCc] at o1
    rw [hSd, hCd] at o2 o4
    rw [hCc] at o3
    linarith [o1, o2, o3, o4, hid2, hnn, q1, q2, q3, hb1, hb2]
  · -- horizontal side
    have p1 : Real.cos y ≤ 1 := Real.cos_le_one y
    have p2 : Real.cos c ≤ Real.cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hxc
    have p3 : Real.cos (c + d) ≤ Real.cos c :=
      Real.cos_le_cos_of_nonneg_of_le_pi hc0 (by linarith) (by linarith)
    have p4 : Real.cos (Real.pi / 3 - y') ≤ Real.cos (Real.pi / 3 - (c + d)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have p5 : 1 / 2 ≤ Real.cos (Real.pi / 3 - x') := by
      rw [← hc3]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have e4 : Real.cos (Real.pi / 3 - (c + d)) =
        1 / 2 * Real.cos (c + d) + r3 / 2 * Real.sin (c + d) := by
      rw [Real.cos_sub, hs3, hc3]
    rw [e4, hsinT, hcosT] at p4
    rw [hcosT] at p3
    have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
    have hb : r3 / 2 * (2 * S * K) = r3 * S * K := by ring
    linarith

/-- Squared distance between the two free neighbours across a `tri4`–`tri4` junction, in the
frame of the junction bisector: `cjF x x' y y' = a ^ 2 + b ^ 2`. -/
private noncomputable def cjF (x x' y y' : ℝ) : ℝ :=
  (Real.sqrt 3 + Real.sin x + Real.sin y - Real.sin (Real.pi / 3 - x') -
      Real.sin (Real.pi / 3 - y')) ^ 2 +
    (Real.cos y - Real.cos x + Real.cos (Real.pi / 3 - y') -
      Real.cos (Real.pi / 3 - x')) ^ 2

/-- Mirror symmetry of the junction (reflection in the bisector swaps the two sides). -/
private lemma cjF_swap (x x' y y' : ℝ) : cjF y y' x x' = cjF x x' y y' := by
  unfold cjF; ring

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  rw [not_le] at hc
  nlinarith

/-- **Exact plane identity.** With `u` the degree-3 junction vertex, `θ` the heading of the
incoming edge, `s` the right-leaning upper neighbour of the last inner apex of the left interval
and `t` the left-leaning upper neighbour of the first inner apex of the right interval. -/
private lemma cj_dist_sq (u : Plane) (θ x x' y y' : ℝ) :
    dist (u - uVec θ + uVec (θ + x + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 + x'))
        (u + uVec (θ + Real.pi / 3) + uVec (θ + 2 * Real.pi / 3 - y) +
          uVec (θ + Real.pi - y')) ^ 2 = cjF x x' y y' := by
  have key : ∀ D0 D1 cψ sψ a b : ℝ, sψ ^ 2 + cψ ^ 2 = 1 → D0 * cψ + D1 * sψ = -a →
      D1 * cψ - D0 * sψ = -b → D0 ^ 2 + D1 ^ 2 = a ^ 2 + b ^ 2 := by
    intro D0 D1 cψ sψ a b hsc hA hB
    linear_combination (D0 * cψ + D1 * sψ - a) * hA + (D1 * cψ - D0 * sψ - b) * hB -
      (D0 ^ 2 + D1 ^ 2) * hsc
  have tθ : Real.cos θ * Real.cos (θ + Real.pi / 6) + Real.sin θ * Real.sin (θ + Real.pi / 6) =
      Real.sqrt 3 / 2 := by
    rw [← Real.cos_sub, show θ - (θ + Real.pi / 6) = -(Real.pi / 6) by ring, Real.cos_neg,
      Real.cos_pi_div_six]
  have tx : Real.cos (θ + x + 2 * Real.pi / 3) * Real.cos (θ + Real.pi / 6) +
      Real.sin (θ + x + 2 * Real.pi / 3) * Real.sin (θ + Real.pi / 6) = -Real.sin x := by
    rw [← Real.cos_sub, show θ + x + 2 * Real.pi / 3 - (θ + Real.pi / 6) = x + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  have tx' : Real.cos (θ + Real.pi / 3 + x') * Real.cos (θ + Real.pi / 6) +
      Real.sin (θ + Real.pi / 3 + x') * Real.sin (θ + Real.pi / 6) =
      Real.sin (Real.pi / 3 - x') := by
    rw [← Real.cos_sub, show θ + Real.pi / 3 + x' - (θ + Real.pi / 6) =
      Real.pi / 2 - (Real.pi / 3 - x') by ring, Real.cos_pi_div_two_sub]
  have tp : Real.cos (θ + Real.pi / 3) * Real.cos (θ + Real.pi / 6) +
      Real.sin (θ + Real.pi / 3) * Real.sin (θ + Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [← Real.cos_sub, show θ + Real.pi / 3 - (θ + Real.pi / 6) = Real.pi / 6 by ring,
      Real.cos_pi_div_six]
  have ty : Real.cos (θ + 2 * Real.pi / 3 - y) * Real.cos (θ + Real.pi / 6) +
      Real.sin (θ + 2 * Real.pi / 3 - y) * Real.sin (θ + Real.pi / 6) = Real.sin y := by
    rw [← Real.cos_sub, show θ + 2 * Real.pi / 3 - y - (θ + Real.pi / 6) = Real.pi / 2 - y by ring,
      Real.cos_pi_div_two_sub]
  have ty' : Real.cos (θ + Real.pi - y') * Real.cos (θ + Real.pi / 6) +
      Real.sin (θ + Real.pi - y') * Real.sin (θ + Real.pi / 6) =
      -Real.sin (Real.pi / 3 - y') := by
    rw [← Real.cos_sub, show θ + Real.pi - y' - (θ + Real.pi / 6) =
      (Real.pi / 3 - y') + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have uθ : Real.sin θ * Real.cos (θ + Real.pi / 6) - Real.cos θ * Real.sin (θ + Real.pi / 6) =
      -(1 / 2) := by
    rw [← Real.sin_sub, show θ - (θ + Real.pi / 6) = -(Real.pi / 6) by ring, Real.sin_neg,
      Real.sin_pi_div_six]
  have ux : Real.sin (θ + x + 2 * Real.pi / 3) * Real.cos (θ + Real.pi / 6) -
      Real.cos (θ + x + 2 * Real.pi / 3) * Real.sin (θ + Real.pi / 6) = Real.cos x := by
    rw [← Real.sin_sub, show θ + x + 2 * Real.pi / 3 - (θ + Real.pi / 6) = x + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  have ux' : Real.sin (θ + Real.pi / 3 + x') * Real.cos (θ + Real.pi / 6) -
      Real.cos (θ + Real.pi / 3 + x') * Real.sin (θ + Real.pi / 6) =
      Real.cos (Real.pi / 3 - x') := by
    rw [← Real.sin_sub, show θ + Real.pi / 3 + x' - (θ + Real.pi / 6) =
      Real.pi / 2 - (Real.pi / 3 - x') by ring, Real.sin_pi_div_two_sub]
  have up : Real.sin (θ + Real.pi / 3) * Real.cos (θ + Real.pi / 6) -
      Real.cos (θ + Real.pi / 3) * Real.sin (θ + Real.pi / 6) = 1 / 2 := by
    rw [← Real.sin_sub, show θ + Real.pi / 3 - (θ + Real.pi / 6) = Real.pi / 6 by ring,
      Real.sin_pi_div_six]
  have uy : Real.sin (θ + 2 * Real.pi / 3 - y) * Real.cos (θ + Real.pi / 6) -
      Real.cos (θ + 2 * Real.pi / 3 - y) * Real.sin (θ + Real.pi / 6) = Real.cos y := by
    rw [← Real.sin_sub, show θ + 2 * Real.pi / 3 - y - (θ + Real.pi / 6) = Real.pi / 2 - y by ring,
      Real.sin_pi_div_two_sub]
  have uy' : Real.sin (θ + Real.pi - y') * Real.cos (θ + Real.pi / 6) -
      Real.cos (θ + Real.pi - y') * Real.sin (θ + Real.pi / 6) =
      Real.cos (Real.pi / 3 - y') := by
    rw [← Real.sin_sub, show θ + Real.pi - y' - (θ + Real.pi / 6) =
      (Real.pi / 3 - y') + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold cjF
  refine key _ _ (Real.cos (θ + Real.pi / 6)) (Real.sin (θ + Real.pi / 6)) _ _
    (Real.sin_sq_add_cos_sq _) ?_ ?_
  · linear_combination -tθ + tx + tx' - tp - ty - ty'
  · linear_combination -uθ + ux + ux' - up - uy - uy'

/-- **Sharp squared-distance bound.** -/
private lemma cjF_le {x x' c y y' d : ℝ}
    (hx0 : 0 ≤ x) (hxc : x ≤ c) (hx'0 : 0 ≤ x') (hx'c : x' ≤ c)
    (hy0 : 0 ≤ y) (hyd : y ≤ d) (hy'0 : 0 ≤ y') (hy'd : y' ≤ d)
    (hT : c + d ≤ Real.pi / 3) :
    cjF x x' y y' ≤ 12 * Real.sin ((c + d) / 2) ^ 2 := by
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ c := le_trans hx0 hxc
  have hd0 : 0 ≤ d := le_trans hy0 hyd
  obtain ⟨h0, h1, h2, h3⟩ := cj_bounds hx0 hxc hx'0 hx'c hy0 hyd hy'0 hy'd hT
  obtain ⟨-, -, h2', h3'⟩ := cj_bounds hy0 hyd hy'0 hy'd hx0 hxc hx'0 hx'c
    (show d + c ≤ Real.pi / 3 by linarith)
  rw [add_comm d c] at h2' h3'
  have hs : 0 ≤ Real.sin ((c + d) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hk : 0 < Real.cos ((c + d) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold cjF
  exact poly_disk sqrt3_sq sqrt3_pos h0 hs hk (Real.sin_sq_add_cos_sq _) h1 h2
    (by linarith) h3 (by linarith)

/-- **Sharp `arccos (5/6)` law in the bisector frame.** -/
private lemma cj_arccos_core {x x' y y' a₂ b₂ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a₂) (hy : 0 ≤ y)
    (hb : 0 ≤ b₂) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ x + a₂) (hy'0 : 0 ≤ y') (hy'1 : y' ≤ y + b₂)
    (hd : 1 ≤ cjF x x' y y') : Real.arccos (5 / 6) ≤ x + a₂ + y + b₂ := by
  have hpi := Real.pi_pos
  rcases le_or_gt (x + a₂ + y + b₂) (Real.pi / 3) with hT | hT
  · have h1 := cjF_le hx (show x ≤ x + a₂ by linarith) hx'0 hx'1 hy
      (show y ≤ y + b₂ by linarith) hy'0 hy'1 (show x + a₂ + (y + b₂) ≤ Real.pi / 3 by linarith)
    have hc2 := Real.cos_two_mul ((x + a₂ + (y + b₂)) / 2)
    rw [show 2 * ((x + a₂ + (y + b₂)) / 2) = x + a₂ + y + b₂ by ring] at hc2
    have hsc := Real.sin_sq_add_cos_sq ((x + a₂ + (y + b₂)) / 2)
    have hcos : Real.cos (x + a₂ + y + b₂) ≤ 5 / 6 := by linarith
    calc Real.arccos (5 / 6) ≤ Real.arccos (Real.cos (x + a₂ + y + b₂)) :=
          Real.arccos_le_arccos hcos
      _ = x + a₂ + y + b₂ := Real.arccos_cos (by linarith) (by linarith)
  · have := arccos_five_sixths_lt_deg
    linarith

/-- Right-side displacement bound: with the left side undisturbed, the free neighbour `t` is
within `2 sin (y + b₂ / 2)` of its rest position. -/
private lemma cjF_right_le {y y' b₂ : ℝ} (hy0 : 0 ≤ y) (hb0 : 0 ≤ b₂) (hy'0 : 0 ≤ y')
    (hy'1 : y' ≤ y + b₂) (hT : y + b₂ ≤ Real.pi / 3) :
    cjF 0 0 y y' ≤ 4 * Real.sin (y + b₂ / 2) ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨r3, hr3def⟩ : ∃ r3 : ℝ, r3 = Real.sqrt 3 := ⟨_, rfl⟩
  have hr3 : r3 ^ 2 = 3 := by rw [hr3def]; exact sqrt3_sq
  have hr3pos : 0 < r3 := by rw [hr3def]; exact sqrt3_pos
  have hs3 : Real.sin (Real.pi / 3) = r3 / 2 := by rw [hr3def, Real.sin_pi_div_three]
  have hc3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hs6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hc6 : Real.cos (Real.pi / 6) = r3 / 2 := by rw [hr3def, Real.cos_pi_div_six]
  unfold cjF
  rw [← hr3def, Real.sin_zero, Real.cos_zero, sub_zero, hs3, hc3]
  -- atoms
  obtain ⟨sy, hsy⟩ : ∃ sy : ℝ, sy = Real.sin y := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : ℝ, cy = Real.cos y := ⟨_, rfl⟩
  obtain ⟨sφ, hsφ⟩ : ∃ sφ : ℝ, sφ = Real.sin (Real.pi / 3 - y') := ⟨_, rfl⟩
  obtain ⟨cφ, hcφ⟩ : ∃ cφ : ℝ, cφ = Real.cos (Real.pi / 3 - y') := ⟨_, rfl⟩
  obtain ⟨sΦ, hsΦ⟩ : ∃ sΦ : ℝ, sΦ = Real.sin (Real.pi / 3 - (y + b₂)) := ⟨_, rfl⟩
  obtain ⟨cΦ, hcΦ⟩ : ∃ cΦ : ℝ, cΦ = Real.cos (Real.pi / 3 - (y + b₂)) := ⟨_, rfl⟩
  obtain ⟨sY, hsY⟩ : ∃ sY : ℝ, sY = Real.sin (y + b₂) := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ cY : ℝ, cY = Real.cos (y + b₂) := ⟨_, rfl⟩
  obtain ⟨sm, hsm⟩ : ∃ sm : ℝ, sm = Real.sin (y + b₂ / 2) := ⟨_, rfl⟩
  obtain ⟨cm, hcm⟩ : ∃ cm : ℝ, cm = Real.cos (y + b₂ / 2) := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ sh : ℝ, sh = Real.sin (b₂ / 2) := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ℝ, ch = Real.cos (b₂ / 2) := ⟨_, rfl⟩
  rw [← hsy, ← hcy, ← hsφ, ← hcφ, ← hsm]
  have hy2 : sy ^ 2 + cy ^ 2 = 1 := by rw [hsy, hcy]; exact Real.sin_sq_add_cos_sq _
  have hφ2 : sφ ^ 2 + cφ ^ 2 = 1 := by rw [hsφ, hcφ]; exact Real.sin_sq_add_cos_sq _
  have hΦ2 : sΦ ^ 2 + cΦ ^ 2 = 1 := by rw [hsΦ, hcΦ]; exact Real.sin_sq_add_cos_sq _
  have hY2 : sY ^ 2 + cY ^ 2 = 1 := by rw [hsY, hcY]; exact Real.sin_sq_add_cos_sq _
  have hm2 : sm ^ 2 + cm ^ 2 = 1 := by rw [hsm, hcm]; exact Real.sin_sq_add_cos_sq _
  -- Step 1: monotonicity in the phase offset `y'`
  have step1 : (3 / 2 - cy) * cΦ + (r3 / 2 + sy) * sΦ ≤ (3 / 2 - cy) * cφ + (r3 / 2 + sy) * sφ := by
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (Real.pi / 3 - y' + (Real.pi / 3 - (y + b₂))) / 2 := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (Real.pi / 3 - y' - (Real.pi / 3 - (y + b₂))) / 2 := ⟨_, rfl⟩
    have hcc : cφ - cΦ = -2 * Real.sin μ * Real.sin δ := by
      rw [hcφ, hcΦ, hμ, hδ]; exact Real.cos_sub_cos _ _
    have hss : sφ - sΦ = 2 * Real.sin δ * Real.cos μ := by
      rw [hsφ, hsΦ, hμ, hδ]; exact Real.sin_sub_sin _ _
    have hδ0 : 0 ≤ Real.sin δ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hδ]; linarith) (by rw [hδ]; linarith)
    have hμ0 : 0 ≤ μ := by rw [hμ]; linarith
    have hμ1 : μ ≤ Real.pi / 3 - y / 2 := by rw [hμ]; linarith
    have hsum : Real.sin (y + μ) = sy * Real.cos μ + cy * Real.sin μ := by
      rw [hsy, hcy, Real.sin_add]
    have hmono : Real.sin μ ≤ Real.sin (y + μ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hcos : 0 ≤ Real.cos (μ + Real.pi / 6) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_add, hs6, hc6] at hcos
    have hN : 0 ≤ (r3 / 2 + sy) * Real.cos μ - (3 / 2 - cy) * Real.sin μ := by linarith
    have hprod := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ0) hN
    have hφeq : cφ = cΦ + -2 * Real.sin μ * Real.sin δ := by linarith
    have hseq : sφ = sΦ + 2 * Real.sin δ * Real.cos μ := by linarith
    rw [hφeq, hseq]
    linarith
  -- Step 2: the extreme offset `y' = y + b₂`
  have hΦs : sΦ = r3 / 2 * cY - 1 / 2 * sY := by
    rw [hsΦ, hcY, hsY, Real.sin_sub, hs3, hc3]
  have hΦc : cΦ = 1 / 2 * cY + r3 / 2 * sY := by
    rw [hcΦ, hcY, hsY, Real.cos_sub, hs3, hc3]
  have E1 : (r3 / 2 + sy - sΦ) ^ 2 + (cΦ - (3 / 2 - cy)) ^ 2 =
      5 - 3 * cY - 3 * cy + (cY * cy + sY * sy) - r3 * (sY - sy) + r3 * (sY * cy - cY * sy) := by
    rw [hΦs, hΦc]
    linear_combination (1 / 2 - cY / 2) * hr3 + hy2 + (r3 ^ 2 / 4 + 1 / 4) * hY2
  have hcbb : cY * cy + sY * sy = 2 * ch ^ 2 - 1 := by
    have h1 := Real.cos_sub (y + b₂) y
    rw [show y + b₂ - y = 2 * (b₂ / 2) by ring, Real.cos_two_mul] at h1
    rw [hcY, hcy, hsY, hsy, hch]; linarith
  have hsbb : sY * cy - cY * sy = 2 * sh * ch := by
    have h1 := Real.sin_sub (y + b₂) y
    rw [show y + b₂ - y = 2 * (b₂ / 2) by ring, Real.sin_two_mul] at h1
    rw [hcY, hcy, hsY, hsy, hch, hsh]; linarith
  have hcc2 : cY + cy = 2 * cm * ch := by
    have h1 := Real.cos_add_cos (y + b₂) y
    rw [show (y + b₂ + y) / 2 = y + b₂ / 2 by ring, show (y + b₂ - y) / 2 = b₂ / 2 by ring] at h1
    rw [hcY, hcy, hcm, hch]; exact h1
  have hss2 : sY - sy = 2 * sh * cm := by
    have h1 := Real.sin_sub_sin (y + b₂) y
    rw [show (y + b₂ + y) / 2 = y + b₂ / 2 by ring, show (y + b₂ - y) / 2 = b₂ / 2 by ring] at h1
    rw [hsY, hsy, hcm, hsh]; exact h1
  have E2 : (r3 / 2 + sy - sΦ) ^ 2 + (cΦ - (3 / 2 - cy)) ^ 2 =
      4 - 6 * cm * ch + 2 * ch ^ 2 - 2 * r3 * sh * cm + 2 * r3 * sh * ch := by
    linear_combination E1 - 3 * hcc2 + hcbb - r3 * hss2 + r3 * hsbb
  have E3 : 4 * sm ^ 2 - (4 - 6 * cm * ch + 2 * ch ^ 2 - 2 * r3 * sh * cm + 2 * r3 * sh * ch) =
      4 * ((ch - cm) * (cm - (1 / 2 * ch + r3 / 2 * sh))) := by
    linear_combination 4 * hm2
  have hmh : cm ≤ ch := by
    rw [hcm, hch]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hmh' : 1 / 2 * ch + r3 / 2 * sh ≤ cm := by
    have h1 : Real.cos (Real.pi / 3 - b₂ / 2) ≤ Real.cos (y + b₂ / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_sub, hs3, hc3] at h1
    rw [hcm, hch, hsh]; exact h1
  have hpos := mul_nonneg (sub_nonneg.mpr hmh) (sub_nonneg.mpr hmh')
  have hlhs : (r3 + 0 + sy - r3 / 2 - sφ) ^ 2 + (cy - 1 + cφ - 1 / 2) ^ 2 =
      (r3 / 2 + sy) ^ 2 + (3 / 2 - cy) ^ 2 + 1 -
        2 * ((3 / 2 - cy) * cφ + (r3 / 2 + sy) * sφ) := by
    linear_combination hφ2
  have hrhs : (r3 / 2 + sy - sΦ) ^ 2 + (cΦ - (3 / 2 - cy)) ^ 2 =
      (r3 / 2 + sy) ^ 2 + (3 / 2 - cy) ^ 2 + 1 -
        2 * ((3 / 2 - cy) * cΦ + (r3 / 2 + sy) * sΦ) := by
    linear_combination hΦ2
  linarith

/-- **Half-weighted `π/6` law in the bisector frame**: the far vertex of the right side counts
with weight `1/2`. -/
private lemma cj_half_core {x x' y y' a₂ b₂ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a₂) (hy : 0 ≤ y)
    (hb : 0 ≤ b₂) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ x + a₂) (hy'0 : 0 ≤ y') (hy'1 : y' ≤ y + b₂)
    (hd : 1 ≤ cjF x x' y y') : Real.pi / 6 ≤ x + a₂ + y + b₂ / 2 := by
  have hpi := Real.pi_pos
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨r3, hr3def⟩ : ∃ r3 : ℝ, r3 = Real.sqrt 3 := ⟨_, rfl⟩
  have hr3 : r3 ^ 2 = 3 := by rw [hr3def]; exact sqrt3_sq
  have hr3pos : 0 < r3 := by rw [hr3def]; exact sqrt3_pos
  have e1 := cj_dist_sq (0 : Plane) 0 x x' y y'
  have e2 := cj_dist_sq (0 : Plane) 0 x x' 0 0
  have e3 := cj_dist_sq (0 : Plane) 0 0 0 y y'
  have e4 := cj_dist_sq (0 : Plane) 0 0 0 0 0
  obtain ⟨P, hP⟩ : ∃ P : Plane, P = (0 : Plane) - uVec 0 + uVec (0 + x + 2 * Real.pi / 3) +
      uVec (0 + Real.pi / 3 + x') := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Plane, T = (0 : Plane) + uVec (0 + Real.pi / 3) +
      uVec (0 + 2 * Real.pi / 3 - y) + uVec (0 + Real.pi - y') := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Plane, O = (0 : Plane) + uVec (0 + Real.pi / 3) +
      uVec (0 + 2 * Real.pi / 3 - 0) + uVec (0 + Real.pi - 0) := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ S0 : Plane, S0 = (0 : Plane) - uVec 0 + uVec (0 + 0 + 2 * Real.pi / 3) +
      uVec (0 + Real.pi / 3 + 0) := ⟨_, rfl⟩
  rw [← hP, ← hTdef] at e1
  rw [← hP, ← hO] at e2
  rw [← hS0, ← hTdef] at e3
  rw [← hS0, ← hO] at e4
  -- the rest positions coincide
  have h00 : cjF 0 0 0 0 = 0 := by
    unfold cjF
    rw [Real.sin_zero, Real.cos_zero, sub_zero, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hSO : S0 = O := by
    rw [h00] at e4
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e4)
  -- left displacement
  have hc0 : 0 ≤ x + a₂ := by linarith
  have hσ0 : 0 ≤ Real.sin ((x + a₂) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hU : dist P O ≤ 2 * r3 * Real.sin ((x + a₂) / 2) := by
    have h1 := cjF_le hx (show x ≤ x + a₂ by linarith) hx'0 hx'1 (le_refl (0 : ℝ))
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
      (show x + a₂ + 0 ≤ Real.pi / 3 by linarith)
    rw [add_zero] at h1
    apply le_of_sq_le_sq_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr3pos.le) hσ0)
    rw [e2]
    have : (2 * r3 * Real.sin ((x + a₂) / 2)) ^ 2 = 12 * Real.sin ((x + a₂) / 2) ^ 2 := by
      linear_combination (4 * Real.sin ((x + a₂) / 2) ^ 2) * hr3
    linarith
  -- right displacement
  have hm0 : 0 ≤ Real.sin (y + b₂ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hV : dist S0 T ≤ 2 * Real.sin (y + b₂ / 2) := by
    have h1 := cjF_right_le hy hb hy'0 hy'1 (by linarith)
    apply le_of_sq_le_sq_nonneg (mul_nonneg (by norm_num) hm0)
    rw [e3]
    have : (2 * Real.sin (y + b₂ / 2)) ^ 2 = 4 * Real.sin (y + b₂ / 2) ^ 2 := by ring
    linarith
  have h1 : 1 ≤ dist P T := by
    apply le_of_sq_le_sq_nonneg dist_nonneg
    rw [e1]; linarith
  have htri : dist P T ≤ dist P O + dist O T := dist_triangle P O T
  rw [hSO] at hV
  -- the concave estimate `2√3 sin (c/2) + 2 sin (π/6 - c) ≤ 1`
  have hlt : Real.sin (y + b₂ / 2) < Real.sin (Real.pi / 6 - (x + a₂)) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hp := Real.sin_sq_add_cos_sq ((x + a₂) / 2)
  have hκ0 : 0 ≤ Real.cos ((x + a₂) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hκ1 : Real.cos ((x + a₂) / 2) ≤ 1 := Real.cos_le_one _
  have hσ1 : Real.sin ((x + a₂) / 2) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hr3le : r3 ≤ 2 := by nlinarith
  have hrσ : r3 * Real.sin ((x + a₂) / 2) ≤ 1 := by nlinarith
  have hS2 := Real.sin_two_mul ((x + a₂) / 2)
  have hC2 := Real.cos_two_mul ((x + a₂) / 2)
  rw [show 2 * ((x + a₂) / 2) = x + a₂ by ring] at hS2 hC2
  have hexp : Real.sin (Real.pi / 6 - (x + a₂)) =
      1 / 2 * Real.cos (x + a₂) - r3 / 2 * Real.sin (x + a₂) := by
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, hr3def]
  have hprod := mul_nonneg (sub_nonneg.mpr hκ1)
    (show 0 ≤ 1 + Real.cos ((x + a₂) / 2) - r3 * Real.sin ((x + a₂) / 2) by linarith)
  have hF : 2 * r3 * Real.sin ((x + a₂) / 2) + 2 * Real.sin (Real.pi / 6 - (x + a₂)) ≤ 1 := by
    rw [hexp, hS2, hC2]
    nlinarith
  linarith

end PlaneLaw

/-- **Sharp cross-junction plane law (`arccos (5/6)`).** `u` is the degree-3 junction vertex,
`θ` the heading of the incoming boundary edge (the outgoing edge has heading `θ + π/3`),
`x, a₂` the concavities of the last two interior vertices of the left interval (nearest first),
`y, b₂` those of the first two interior vertices of the right interval, and `x', y'` the phase
offsets of the two free neighbours. If the neighbours are at distance `≥ 1`, the four
concavities sum to at least `arccos (5/6)`. -/
theorem crossJunc_plane_arccos {u : Plane} {θ x a₂ y b₂ x' y' : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a₂)
    (hy : 0 ≤ y) (hb : 0 ≤ b₂) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ x + a₂) (hy'0 : 0 ≤ y')
    (hy'1 : y' ≤ y + b₂)
    (hd : 1 ≤ dist (u - uVec θ + uVec (θ + x + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 + x'))
        (u + uVec (θ + Real.pi / 3) + uVec (θ + 2 * Real.pi / 3 - y) +
          uVec (θ + Real.pi - y'))) :
    Real.arccos (5 / 6) ≤ x + a₂ + y + b₂ := by
  refine cj_arccos_core hx ha hy hb hx'0 hx'1 hy'0 hy'1 ?_
  rw [← cj_dist_sq u θ]
  nlinarith

/-- **Half-weighted cross-junction plane law, right far vertex halved:**
`π/6 ≤ x + a₂ + y + b₂ / 2`. -/
theorem crossJunc_plane_half_right {u : Plane} {θ x a₂ y b₂ x' y' : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a₂) (hy : 0 ≤ y) (hb : 0 ≤ b₂) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ x + a₂)
    (hy'0 : 0 ≤ y') (hy'1 : y' ≤ y + b₂)
    (hd : 1 ≤ dist (u - uVec θ + uVec (θ + x + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 + x'))
        (u + uVec (θ + Real.pi / 3) + uVec (θ + 2 * Real.pi / 3 - y) +
          uVec (θ + Real.pi - y'))) :
    Real.pi / 6 ≤ x + a₂ + y + b₂ / 2 := by
  refine cj_half_core hx ha hy hb hx'0 hx'1 hy'0 hy'1 ?_
  rw [← cj_dist_sq u θ]
  nlinarith

/-- **Half-weighted cross-junction plane law, left far vertex halved:**
`π/6 ≤ a₂ / 2 + x + y + b₂`. -/
theorem crossJunc_plane_half_left {u : Plane} {θ x a₂ y b₂ x' y' : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a₂) (hy : 0 ≤ y) (hb : 0 ≤ b₂) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ x + a₂)
    (hy'0 : 0 ≤ y') (hy'1 : y' ≤ y + b₂)
    (hd : 1 ≤ dist (u - uVec θ + uVec (θ + x + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 + x'))
        (u + uVec (θ + Real.pi / 3) + uVec (θ + 2 * Real.pi / 3 - y) +
          uVec (θ + Real.pi - y'))) :
    Real.pi / 6 ≤ a₂ / 2 + x + y + b₂ := by
  have h := cj_half_core hy hb hx ha hy'0 hy'1 hx'0 hx'1 (by
    rw [cjF_swap, ← cj_dist_sq u θ]
    nlinarith)
  linarith

/-! ## Part 1: Cyclic junction geometry on `OuterBoundary C` -/

section Junction

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 1.1 Frame transport past the junction -/

/-- The walk frame of interval `r` continued past its last vertex is the frame of the next
interval: `p_{D + j}(r) = p_j(r')`. -/
lemma intVert_add_intLen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) :
    intVert C r (intLen C r + j) = intVert C (cycNext (numIntervals_pos C) r) j := by
  have h2 : shiftVert C (shiftVert C (deg3Idx C r) (intLen C r)) j =
      shiftVert C (deg3Idx C r) (intLen C r + j) := shiftVert_add C (deg3Idx C r) (intLen C r) j
  rw [shiftVert_intLen] at h2
  exact h2.symm

lemma cleanAt_add_intLen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) :
    CleanAt C r (intLen C r + m) ↔ CleanAt C (cycNext (numIntervals_pos C) r) m := by
  unfold CleanAt
  rw [Nat.add_assoc, intVert_add_intLen, intVert_add_intLen]

lemma intConc_add_intLen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) :
    intConc C r (intLen C r + m) = intConc C (cycNext (numIntervals_pos C) r) m := by
  unfold intConc
  rw [Nat.add_assoc, intVert_add_intLen]

lemma intApex_add_intLen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :
    intApex C r (intLen C r + k) = intApex C (cycNext (numIntervals_pos C) r) k := by
  unfold intApex
  rw [Nat.add_assoc, intVert_add_intLen, intVert_add_intLen]

lemma apexUpper_add_intLen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) :
    apexUpper C r (intLen C r + m) = apexUpper C (cycNext (numIntervals_pos C) r) m := by
  unfold apexUpper
  rw [show intLen C r + m + 1 = intLen C r + (m + 1) by omega,
    show intLen C r + m + 2 = intLen C r + (m + 2) by omega,
    intApex_add_intLen, intApex_add_intLen, intApex_add_intLen, intVert_add_intLen,
    intVert_add_intLen]

/-- A clean interior position is not the junction: `CleanAt C r m` forces `m + 1 ≠ D`. -/
lemma cleanAt_succ_ne_intLen {m : ℕ} (h : CleanAt C r m) : m + 1 ≠ intLen C r := by
  intro hm
  have h4 := h.1
  rw [hm, intVert_last, deg3Idx_deg] at h4
  omega

/-! ### 1.2 The `tri4`–`tri4` degree-3 junction -/

/-- `TriJunction C r`: both boundary edges at the degree-3 junction vertex
`u = deg3Idx C (cycNext r)` between interval `r` and its cyclic successor are triangular. -/
def TriJunction (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
    isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))

/-- **Junction characterization (flank angles and shared apex).** At a `tri4`–`tri4` junction
`u`: `bdBetaIn u = bdAlphaOut u = π/3`, the polygon angle is exactly `2π/3`, the unique interior
neighbour is both `bdFirstOutNb` and `bdFirstInNb`, and it is the common equilateral apex
`z = qInt p_{D-1}(r) u = qInt u p_1(r')` of the two incident boundary triangles. -/
theorem TriJunction.geometry (h : TriJunction C r) :
    bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) = Real.pi / 3 ∧
    bdAlphaOut M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) = Real.pi / 3 ∧
    C.poly.polyAngle (deg3Idx C (cycNext (numIntervals_pos C) r)) = 2 * Real.pi / 3 ∧
    bdFirstOutNb M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) =
      bdFirstInNb M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
    qInt (C.poly.v (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
        (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) =
      qInt (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)))
        (C.poly.v (C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r)))) := by
  have hdeg := deg3Idx_deg C (cycNext (numIntervals_pos C) r)
  have hsh := tri_deg3_shared_apex M.hX C _ hdeg h.1 h.2
  exact ⟨bdBetaIn_eq_pi_div_three_of_isTri M.hX C _ hdeg.ge h.1,
    bdAlphaOut_eq_pi_div_three_of_isTri M.hX C _ hdeg.ge h.2, hsh.2,
    (bdDeg3_angle_eq M.hX C _ hdeg).1, hsh.1⟩

/-- Each of the two intervals meeting at a `tri4`–`tri4` junction receives the half-turn
`π/2 - π/3 = π/6` from the junction vertex. -/
theorem TriJunction.half_turns (h : TriJunction C r) :
    Real.pi / 2 - bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) = Real.pi / 6 ∧
    Real.pi / 2 - bdAlphaOut M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) =
      Real.pi / 6 := by
  obtain ⟨hβ, hα, -⟩ := h.geometry
  rw [hβ, hα]
  constructor <;> ring

/-- **Junction characterization in the walk frame of `r`** (`D = intLen C r = k + 1`, junction
vertex `u = p_{k+1}`): the last apex of `r` and the first apex of `r'` coincide
(`q_k(r) = q_{k+1}(r) = q_0(r')`), lie in `M.X`, the concavity at `u` is `-π/3` (the heading
turns by exactly `+π/3`), and the shared apex `z` is a unit neighbour of the THREE boundary
vertices `p_k`, `u = p_{k+1}`, `p_{k+2}`. -/
theorem triJunction_frame {k : ℕ} (hlen : intLen C r = k + 1) (h : TriJunction C r) :
    intApex C r k = intApex C r (k + 1) ∧
    intApex C r (k + 1) = intApex C (cycNext (numIntervals_pos C) r) 0 ∧
    intApex C r k ∈ M.X ∧
    intConc C r k = -(Real.pi / 3) ∧
    walkAngle C (deg3Idx C r) (k + 1) = walkAngle C (deg3Idx C r) k + Real.pi / 3 ∧
    dist (C.poly.v (intVert C r k)) (intApex C r k) = 1 ∧
    dist (C.poly.v (intVert C r (k + 1))) (intApex C r k) = 1 ∧
    dist (C.poly.v (intVert C r (k + 2))) (intApex C r k) = 1 := by
  have hu : intVert C r (k + 1) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [← hlen]; exact intVert_last C r
  have hsh := tri_deg3_shared_apex M.hX C _ (deg3Idx_deg C (cycNext (numIntervals_pos C) r))
    h.1 h.2
  rw [← hu, intVert_prev_succ, intVert_next] at hsh
  have hapex : intApex C r k = intApex C r (k + 1) := hsh.1
  have htri : isTriEdge M.X C (intVert C r k) := by
    rw [← intVert_prev_succ C r k, hu]; exact h.1
  have hconc : intConc C r k = -(Real.pi / 3) := by
    unfold intConc; rw [hsh.2]; ring
  have hd1 : dist (C.poly.v (intVert C r k)) (C.poly.v (intVert C r (k + 1))) = 1 := by
    have h1 := C.edge_dist_one (intVert C r k)
    rwa [intVert_next] at h1
  have hd2 : dist (C.poly.v (intVert C r (k + 1))) (C.poly.v (intVert C r (k + 1 + 1))) = 1 := by
    have h1 := C.edge_dist_one (intVert C r (k + 1))
    rwa [intVert_next] at h1
  refine ⟨hapex, ?_, intApex_mem htri, hconc, ?_, (qInt_dists hd1).1, (qInt_dists hd1).2, ?_⟩
  · have h0 := intApex_add_intLen C r 0
    rw [hlen] at h0
    exact h0
  · have hw := intConc_eq_walkAngle_sub C r k
    linarith
  · rw [hapex]
    exact (qInt_dists hd2).2

/-! ### 1.3 The straddling free pair -/

/-- **`CrossFreeAt C r n`: the straddling (`R_free | L_free`, unmerged) free pair** across the
junction between `r` (`D = n + 3`) and `r' = cycNext r`. The last inner apex `q_{D-2}(r)` and
the first inner apex `q_1(r')` each have two upper unit neighbours, the last two interior
vertices of `r` and the first two interior vertices of `r'` are clean (degree `4`, both edges
triangular; in particular the junction is `tri4`–`tri4`), and the two upper-neighbour sets are
disjoint (Python `em = 0`: `s_{u-2} ≠ r_{u+1}`). Every clause is a statement about unit
distances, degrees, and membership in `M.X`. -/
structure CrossFreeAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop where
  hlen : intLen C r = n + 3
  hRA : CleanAt C r n
  hRB : CleanAt C r (n + 1)
  hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0
  hLB : CleanAt C (cycNext (numIntervals_pos C) r) 1
  hR2 : 2 ≤ (apexUpper C r n).card
  hL2 : 2 ≤ (apexUpper C (cycNext (numIntervals_pos C) r) 0).card
  hdisj : Disjoint (apexUpper C r n) (apexUpper C (cycNext (numIntervals_pos C) r) 0)

namespace CrossFreeAt

variable {n : ℕ}

/-- A straddling free pair sits on a `tri4`–`tri4` junction. -/
theorem triJunction (h : CrossFreeAt C r n) : TriJunction C r := by
  have hu : intVert C r (n + 3) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [← h.hlen]; exact intVert_last C r
  refine ⟨?_, ?_⟩
  · rw [← hu, intVert_prev_succ]; exact h.hRB.2.1
  · have := h.hLA.2.2
    rwa [intVert_zero] at this

/-- The right interval of a straddling free pair has at least two interior vertices. -/
theorem three_le_intLen_next (h : CrossFreeAt C r n) :
    3 ≤ intLen C (cycNext (numIntervals_pos C) r) := by
  have h0 := intLen_pos C (cycNext (numIntervals_pos C) r)
  have h1 := cleanAt_succ_ne_intLen h.hLA
  have h2 := cleanAt_succ_ne_intLen h.hLB
  omega

end CrossFreeAt

/-- **Cross-junction free-pair law (`crossJunc_freePair_ge`).** For a straddling free pair the
concavities `τ_{D-2}, τ_{D-1}` of the last two interior vertices of `r` and `τ'_1, τ'_2` of the
first two interior vertices of `r'` satisfy
* the sharp sum bound `arccos (5/6) ≤ τ_{D-2} + τ_{D-1} + τ'_1 + τ'_2`, and
* the two half-weighted `π/6` bounds, in which the far vertex of one side counts `1/2`
  (the other half stays available to an in-interval `1τ` / `2τ` pair of that side). -/
theorem crossJunc_freePair_ge {n : ℕ} (h : CrossFreeAt C r n) :
    Real.arccos (5 / 6) ≤ intConc C r n + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 ∧
    Real.pi / 6 ≤ intConc C r n + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 / 2 ∧
    Real.pi / 6 ≤ intConc C r n / 2 + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 := by
  -- transport the right interval into the frame of `r`
  have hLA : CleanAt C r (n + 3) := by
    have := (cleanAt_add_intLen C r 0).mpr h.hLA
    rw [h.hlen] at this; exact this
  have hLB : CleanAt C r (n + 4) := by
    have := (cleanAt_add_intLen C r 1).mpr h.hLB
    rw [h.hlen] at this; exact this
  have hUp : apexUpper C r (n + 3) = apexUpper C (cycNext (numIntervals_pos C) r) 0 := by
    have := apexUpper_add_intLen C r 0
    rw [h.hlen] at this; exact this
  have hc0 : intConc C r (n + 3) = intConc C (cycNext (numIntervals_pos C) r) 0 := by
    have := intConc_add_intLen C r 0
    rw [h.hlen] at this; exact this
  have hc1 : intConc C r (n + 4) = intConc C (cycNext (numIntervals_pos C) r) 1 := by
    have := intConc_add_intLen C r 1
    rw [h.hlen] at this; exact this
  rw [← hc0, ← hc1]
  have hL2 : 2 ≤ (apexUpper C r (n + 3)).card := by rw [hUp]; exact h.hL2
  -- concavities and headings
  have hx := cleanAt_conc_nonneg h.hRB
  have ha := cleanAt_conc_nonneg h.hRA
  have hy := cleanAt_conc_nonneg hLA
  have hb := cleanAt_conc_nonneg hLB
  obtain ⟨-, -, -, -, hjump, -⟩ := triJunction_frame (k := n + 2) h.hlen h.triJunction
  have hw1 := intConc_eq_walkAngle_sub C r (n + 1)
  have hw3 := intConc_eq_walkAngle_sub C r (n + 3)
  -- edges
  have e1 : C.poly.v (intVert C r (n + 2)) - C.poly.v (intVert C r (n + 1)) =
      uVec (walkAngle C (deg3Idx C r) (n + 1)) := edge_uVec_eq C (deg3Idx C r) (n + 1)
  have e2 : C.poly.v (intVert C r (n + 3)) - C.poly.v (intVert C r (n + 2)) =
      uVec (walkAngle C (deg3Idx C r) (n + 2)) := edge_uVec_eq C (deg3Idx C r) (n + 2)
  have e3 : C.poly.v (intVert C r (n + 4)) - C.poly.v (intVert C r (n + 3)) =
      uVec (walkAngle C (deg3Idx C r) (n + 3)) := edge_uVec_eq C (deg3Idx C r) (n + 3)
  have e4 : C.poly.v (intVert C r (n + 5)) - C.poly.v (intVert C r (n + 4)) =
      uVec (walkAngle C (deg3Idx C r) (n + 4)) := edge_uVec_eq C (deg3Idx C r) (n + 4)
  -- the two extreme free neighbours
  obtain ⟨s, hs, -, -, a₀, -, hsr, -, ⟨ha₀_lo, ha₀_hi⟩, -⟩ :=
    apexUpper_two_extremes h.hRA h.hRB h.hR2
  obtain ⟨-, -, t, ht, -, a₁, -, htr, -, ⟨ha₁_lo, ha₁_hi⟩⟩ :=
    apexUpper_two_extremes hLA hLB hL2
  have hne : s ≠ t := by
    intro hst
    have hd := h.hdisj
    rw [← hUp] at hd
    exact Finset.disjoint_left.mp hd hs (hst ▸ ht)
  have hdist : 1 ≤ dist s t :=
    M.hX (Finset.mem_coe.mpr (apexUpper_mem_X hs)) (Finset.mem_coe.mpr (apexUpper_mem_X ht)) hne
  -- standard form
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = walkAngle C (deg3Idx C r) (n + 2) := ⟨_, rfl⟩
  have hW1 : walkAngle C (deg3Idx C r) (n + 1) = θ + intConc C r (n + 1) := by
    rw [hθ]; linarith
  have hW3 : walkAngle C (deg3Idx C r) (n + 3) = θ + Real.pi / 3 := by
    rw [hθ]; exact hjump
  have hW4 : walkAngle C (deg3Idx C r) (n + 4) = θ + Real.pi / 3 - intConc C r (n + 3) := by
    rw [← hW3]; linarith
  rw [← hθ] at e2
  rw [hW1] at e1 hsr
  rw [hW3] at e3
  rw [hW4] at e4 htr
  have hp2 : C.poly.v (intVert C r (n + 2)) = C.poly.v (intVert C r (n + 3)) - uVec θ := by
    rw [← e2, sub_sub_cancel]
  have hp4 : C.poly.v (intVert C r (n + 4)) =
      C.poly.v (intVert C r (n + 3)) + uVec (θ + Real.pi / 3) := by
    rw [← e3]; abel
  have hs_form : s = C.poly.v (intVert C r (n + 3)) - uVec θ +
      uVec (θ + intConc C r (n + 1) + 2 * Real.pi / 3) +
      uVec (θ + Real.pi / 3 + (intConc C r (n + 1) + a₀ - Real.pi / 3)) := by
    rw [hsr]
    unfold intApex
    rw [qInt_eq_add_uVec_right e1, hp2,
      show θ + intConc C r (n + 1) + a₀ =
        θ + Real.pi / 3 + (intConc C r (n + 1) + a₀ - Real.pi / 3) by ring]
  have ht_form : t = C.poly.v (intVert C r (n + 3)) + uVec (θ + Real.pi / 3) +
      uVec (θ + 2 * Real.pi / 3 - intConc C r (n + 3)) +
      uVec (θ + Real.pi - (2 * Real.pi / 3 - a₁ + intConc C r (n + 3))) := by
    rw [htr]
    unfold intApex
    rw [qInt_eq_add_uVec_left e4, hp4,
      show θ + Real.pi / 3 - intConc C r (n + 3) + Real.pi / 3 =
        θ + 2 * Real.pi / 3 - intConc C r (n + 3) by ring,
      show θ + Real.pi / 3 - intConc C r (n + 3) + a₁ =
        θ + Real.pi - (2 * Real.pi / 3 - a₁ + intConc C r (n + 3)) by ring]
  rw [hs_form, ht_form] at hdist
  have hx'0 : 0 ≤ intConc C r (n + 1) + a₀ - Real.pi / 3 := by linarith
  have hx'1 : intConc C r (n + 1) + a₀ - Real.pi / 3 ≤ intConc C r (n + 1) + intConc C r n := by
    linarith
  have hy'0 : 0 ≤ 2 * Real.pi / 3 - a₁ + intConc C r (n + 3) := by linarith
  have hy'1 : 2 * Real.pi / 3 - a₁ + intConc C r (n + 3) ≤
      intConc C r (n + 3) + intConc C r (n + 4) := by linarith
  have k1 := crossJunc_plane_arccos hx ha hy hb hx'0 hx'1 hy'0 hy'1 hdist
  have k2 := crossJunc_plane_half_right hx ha hy hb hx'0 hx'1 hy'0 hy'1 hdist
  have k3 := crossJunc_plane_half_left hx ha hy hb hx'0 hx'1 hy'0 hy'1 hdist
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`crossJunc_freePair_gt_335`:** the straddling free pair is worth strictly more than
`335` tenth-degrees of concavity, all of it on the last two interior vertices of `r` and the
first two interior vertices of `r'`. -/
theorem crossJunc_freePair_gt_335 {n : ℕ} (h : CrossFreeAt C r n) :
    (335 : ℝ) * ddeg < intConc C r n + intConc C r (n + 1) +
        intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 :=
  lt_of_lt_of_le arccos_five_sixths_gt_335_ddeg (crossJunc_freePair_ge h).1

end Junction

/-! ## Part 2: Flank witnesses, cross-junction edge certificates, and the `hedge0` bridge -/

section Bridge

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 2.1 Per-interval flank witnesses and their concavity credits -/

/-- **Right free flank (`R_free`, Python `st_M == "2"`)** of interval `r` (`D = n + 3`): the last
two interior vertices are clean and the last inner apex `q_{D-2}` has two upper neighbours. -/
def RFreeAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  intLen C r = n + 3 ∧ CleanAt C r n ∧ CleanAt C r (n + 1) ∧ 2 ≤ (apexUpper C r n).card

/-- **Left free flank (`L_free`, Python `st_1 == "2"`)** of interval `r`: the first two interior
vertices are clean and the first inner apex `q_1` has two upper neighbours. -/
def LFreeAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  CleanAt C r 0 ∧ CleanAt C r 1 ∧ 2 ≤ (apexUpper C r 0).card

/-- **Right `1τ` flank (`R_1tau`)** of interval `r` (`D = k + 5`): a right free flank whose
neighbouring inner apex pair `(q_{D-4}, q_{D-3})` is an in-interval free pair (the node's `τ`). -/
def R1TauAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : Prop :=
  FreePairAt C r k ∧ RFreeAt C r (k + 2)

/-- **Left `1τ` flank (`L_1tau`)** of interval `r`: a left free flank whose neighbouring inner
apex pair `(q_2, q_3)` is an in-interval free pair (the node's `τ`). -/
def L1TauAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  LFreeAt C r ∧ FreePairAt C r 1

/-- Two per-interval free flanks and the junction's unmerged bit give the straddling pair. -/
theorem crossFreeAt_of_flanks {n : ℕ} (hR : RFreeAt C r n)
    (hL : LFreeAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint (apexUpper C r n) (apexUpper C (cycNext (numIntervals_pos C) r) 0)) :
    CrossFreeAt C r n :=
  ⟨hR.1, hR.2.1, hR.2.2.1, hL.1, hL.2.1, hR.2.2.2, hL.2.2, hd⟩

theorem CrossFreeAt.rFree {n : ℕ} (h : CrossFreeAt C r n) : RFreeAt C r n :=
  ⟨h.hlen, h.hRA, h.hRB, h.hR2⟩

theorem CrossFreeAt.lFree {n : ℕ} (h : CrossFreeAt C r n) :
    LFreeAt C (cycNext (numIntervals_pos C) r) :=
  ⟨h.hLA, h.hLB, h.hL2⟩

/-- A left free flank lives in an interval with at least two interior vertices. -/
theorem LFreeAt.three_le_intLen (h : LFreeAt C r) : 3 ≤ intLen C r := by
  have h0 := intLen_pos C r
  have h1 := cleanAt_succ_ne_intLen h.1
  have h2 := cleanAt_succ_ne_intLen h.2.1
  omega

/-- A left `1τ` flank lives in an interval with at least four interior vertices. -/
theorem L1TauAt.five_le_intLen (h : L1TauAt C r) : 5 ≤ intLen C r := by
  have h0 := h.1.three_le_intLen
  have h3 := cleanAt_succ_ne_intLen h.2.2.1
  have h4 := cleanAt_succ_ne_intLen h.2.2.2.1
  omega

/-- Concavity credit of a right free flank on the LAST two interior vertices. -/
theorem RFreeAt.concCredit {n : ℕ} (h : RFreeAt C r n) :
    ConcCredit C r (win C r n 2) (intConc C r n + intConc C r (n + 1)) := by
  refine concCredit_window (by rw [h.1]; omega) (fun k hk1 hk2 => ?_) ?_
  · have hk : k = n ∨ k = n + 1 := by omega
    rcases hk with rfl | rfl
    · exact h.2.1
    · exact h.2.2.1
  · simp [Finset.sum_range_succ]

/-- Concavity credit of a left free flank on the FIRST two interior vertices. -/
theorem LFreeAt.concCredit (h : LFreeAt C r) :
    ConcCredit C r (win C r 0 2) (intConc C r 0 + intConc C r 1) := by
  have h3 := h.three_le_intLen
  refine concCredit_window (by omega) (fun k hk1 hk2 => ?_) ?_
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · exact h.1
    · exact h.2.1
  · simp [Finset.sum_range_succ]

/-- Concavity credit of a right `1τ` flank on the LAST four interior vertices. -/
theorem R1TauAt.concCredit {k : ℕ} (h : R1TauAt C r k) :
    ConcCredit C r (win C r k 4)
      (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3)) := by
  refine concCredit_window (by rw [h.2.1]; omega) (fun j hj1 hj2 => ?_) ?_
  · have hj : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2.1
    · exact h.1.2.2.1
    · exact h.2.2.2.1
  · simp [Finset.sum_range_succ]

/-- Concavity credit of a left `1τ` flank on the FIRST four interior vertices. -/
theorem L1TauAt.concCredit (h : L1TauAt C r) :
    ConcCredit C r (win C r 0 4)
      (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) := by
  have h5 := h.five_le_intLen
  refine concCredit_window (by omega) (fun j hj1 hj2 => ?_) ?_
  · have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  · simp [Finset.sum_range_succ]

/-- The node's own `τ` inside a right `1τ` flank: `arccos (5/6)` on the flank window, and the
inner half-credit `π/6 ≤ τ_{D-4} + τ_{D-3} + τ_{D-2} / 2` left over for the junction. -/
theorem R1TauAt.bounds {k : ℕ} (h : R1TauAt C r k) :
    Real.arccos (5 / 6) ≤
      intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) ∧
    Real.pi / 6 ≤ (intConc C r k + intConc C r (k + 1)) + intConc C r (k + 2) / 2 := by
  obtain ⟨⟨hA, hB, hD, h2L, h2R, hdj⟩, hF⟩ := h
  have hb := freePair_conc_ge hA hB hD h2L h2R hdj
  have h0 := cleanAt_conc_nonneg hA
  have h3 : 0 ≤ intConc C r (k + 3) := cleanAt_conc_nonneg hF.2.2.1
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- The node's own `τ` inside a left `1τ` flank: `arccos (5/6)` on the flank window, and the
inner half-credit `π/6 ≤ τ'_2 / 2 + (τ'_3 + τ'_4)` left over for the junction. -/
theorem L1TauAt.bounds (h : L1TauAt C r) :
    Real.arccos (5 / 6) ≤ intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 ∧
    Real.pi / 6 ≤ intConc C r 1 / 2 + (intConc C r 2 + intConc C r 3) := by
  obtain ⟨hF, hA, hB, hD, h2L, h2R, hdj⟩ := h
  have hb : Real.arccos (5 / 6) ≤ intConc C r 1 + intConc C r 2 + intConc C r 3 ∧
      Real.pi / 6 ≤ intConc C r 1 / 2 + intConc C r 2 + intConc C r 3 / 2 :=
    freePair_conc_ge hA hB hD h2L h2R hdj
  have h0 := cleanAt_conc_nonneg hF.1
  have h3 : 0 ≤ intConc C r 3 := cleanAt_conc_nonneg hD
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- **Cross-junction `1τ` law, `(R_free, L_1tau)`:** the junction pair and the node's `τ` of
`r'` together are worth `π/3 = 600` tenth-degrees on the last two interior vertices of `r` and
the first four of `r'`. -/
theorem crossJunc_free_l1tau_ge {n : ℕ} (h : CrossFreeAt C r n)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r)) :
    Real.pi / 3 ≤ intConc C r n + intConc C r (n + 1) +
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 +
        intConc C (cycNext (numIntervals_pos C) r) 2 +
        intConc C (cycNext (numIntervals_pos C) r) 3) := by
  have h1 := (crossJunc_freePair_ge h).2.1
  have h2 := hτ.bounds.2
  linarith

/-- **Cross-junction `1τ` law, `(R_1tau, L_free)`:** `π/3` on the last four interior vertices
of `r` and the first two of `r'`. -/
theorem crossJunc_r1tau_free_ge {k : ℕ} (h : CrossFreeAt C r (k + 2)) (hτ : R1TauAt C r k) :
    Real.pi / 3 ≤ intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) +
      intConc C r (k + 3) +
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1) := by
  have h1 := (crossJunc_freePair_ge h).2.2
  have h2 := hτ.bounds.2
  linarith

/-- **Zone certificate of a flank node with reserves (zero double counting).** Three pairwise
disjoint concavity credits on ANY structural family: the two flank credits `eL`, `eR` (the full
consumed flank concavities) of which the node keeps `ρL`, `ρR` tenth-degrees for its own weight,
and an interior credit `cM`. The exposed slacks are `eL - ρL`, `eR - ρR`. -/
theorem zoneCert_of_flank_reserves {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    {SL SM SR : Finset (Fin (intLen C r - 1))} {eL cM eR : ℝ}
    (hL : ConcCredit C r SL eL) (hM : ConcCredit C r SM cM) (hR : ConcCredit C r SR eR)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR)
    {W ρL ρR : ℤ} (hρL0 : 0 ≤ ρL) (hρR0 : 0 ≤ ρR)
    (hρL : (ρL : ℝ) * ddeg ≤ eL) (hρR : (ρR : ℝ) * ddeg ≤ eR)
    (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (W : ℝ) * ddeg) :
    ZoneCert C r (W - ρL - ρR) (eL - (ρL : ℝ) * ddeg) (eR - (ρR : ℝ) * ddeg) := by
  have hdd := ddeg_pos
  have hL0 : 0 ≤ eL :=
    le_trans (mul_nonneg (by exact_mod_cast hρL0) hdd.le) hρL
  have hR0 : 0 ≤ eR :=
    le_trans (mul_nonneg (by exact_mod_cast hρR0) hdd.le) hρR
  have h0 : ZoneCert C r W eL eR := ZoneCert.of_credits hfam hL hM hR hLM hLR hMR hL0 hR0 hW
  exact (h0.reserveL hρL).reserveR hρR

/-! ### 2.2 The cross-junction edge certificate -/

/-- **`JuncEdge C r w sR sL`: certified v6 edge credit `w` (tenth-degrees, `≤ 0`) of the junction
between `r` and `r' = cycNext r`**, against the exposed right slack `sR` of `r` and the exposed
left slack `sL` of `r'`. One constructor per branch of the Python `legal_out` table; every
constructor carries graph-geometric witnesses and lower bounds of the slacks by the consumed
flank concavity minus the node reserve (so nothing is counted twice). -/
inductive JuncEdge (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℤ → ℝ → ℝ → Prop
  /-- `em = 1` (`tri4_merged`), `em = 2` (`m1_sel`), and every flank pair without credit:
  `w = 0`. -/
  | zero {sR sL : ℝ} (hR : 0 ≤ sR) (hL : 0 ≤ sL) : JuncEdge C r 0 sR sL
  /-- `(R_free, L_free, em = 0)`: `w = -335`. -/
  | freeFree {n : ℕ} {sR sL : ℝ} (h : CrossFreeAt C r n)
      (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
      (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) : JuncEdge C r (-335) sR sL
  /-- `(R_free, L_1tau / L_2tau, em = 0)`: the left flank of `r'` carries an inner half-credit
  `π/6 ≤ τ'_2 / 2 + inner` and the node `r'` reserves `ρ`; `-w ≤ 600 - ρ`. -/
  | freeTau {n : ℕ} {w : ℤ} {sR sL inner ρ : ℝ} (h : CrossFreeAt C r n)
      (hin : Real.pi / 6 ≤ intConc C (cycNext (numIntervals_pos C) r) 1 / 2 + inner)
      (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
      (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 + inner - ρ ≤ sL)
      (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdge C r w sR sL
  /-- `(R_1tau / R_2tau, L_free, em = 0)`: the right flank of `r` carries an inner half-credit
  `π/6 ≤ inner + τ_{D-2} / 2` and the node `r` reserves `ρ`; `-w ≤ 600 - ρ`. -/
  | tauFree {n : ℕ} {w : ℤ} {sR sL inner ρ : ℝ} (h : CrossFreeAt C r n)
      (hin : Real.pi / 6 ≤ inner + intConc C r n / 2)
      (hR : inner + intConc C r n + intConc C r (n + 1) - ρ ≤ sR)
      (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
        intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL)
      (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdge C r w sR sL
  /-- `(R_free / R_1tau, M1)`: the successor `r'` is an `M1` corner whose left side of kind `k`
  consumes the concavity `e` of `r`; `cost` is `m1_brk_cost` / `m1_1tau_cost` of the corner and
  `sL` its left slack from `m1_lo_edge_credits` / `m1_hi_edge_credits`. -/
  | sideM1 {k : M1Side} {cost : ℤ} {e sR sL : ℝ}
      (hcorner : M1Corner C (cycNext (numIntervals_pos C) r)) (hside : M1LeftSide C r k e)
      (hcred : ((cost + k.reserve : ℤ) : ℝ) * ddeg ≤ e + sL)
      (hR : e - (k.reserve : ℝ) * ddeg ≤ sR) : JuncEdge C r (-cost) sR sL
  /-- `(M1, L_free / L_1tau)`: `r` is an `M1` corner whose right side of kind `k` consumes the
  concavity `e` of `r'`. -/
  | m1Side {k : M1Side} {cost : ℤ} {e sR sL : ℝ}
      (hcorner : M1Corner C r) (hside : M1RightSide C r k e)
      (hcred : ((cost + k.reserve : ℤ) : ℝ) * ddeg ≤ sR + e)
      (hL : e - (k.reserve : ℝ) * ddeg ≤ sL) : JuncEdge C r (-cost) sR sL

namespace JuncEdge

variable {w : ℤ} {sR sL : ℝ}

/-- **Soundness of every v6 edge credit:** `-(w) * ddeg ≤ sR + sL`. -/
theorem hedge0 (h : JuncEdge C r w sR sL) : -(w : ℝ) * ddeg ≤ sR + sL := by
  have hdd := ddeg_pos
  cases h with
  | zero hR hL =>
    simp only [Int.cast_zero, neg_zero, zero_mul]
    linarith
  | freeFree h hR hL =>
    have h1 := crossJunc_freePair_gt_335 h
    push_cast
    linarith
  | freeTau h hin hR hL hw =>
    have h1 := (crossJunc_freePair_ge h).2.1
    linarith
  | tauFree h hin hR hL hw =>
    have h1 := (crossJunc_freePair_ge h).2.2
    linarith
  | sideM1 hcorner hside hcred hR =>
    push_cast at hcred ⊢
    linarith
  | m1Side hcorner hside hcred hL =>
    push_cast at hcred ⊢
    linarith

/-- No credit: any two zone certificates meet in a `zero` edge. -/
theorem zero_of_zoneCerts {W W' : ℤ} {a b : ℝ} (hz : ZoneCert C r W a sR)
    (hz' : ZoneCert C (cycNext (numIntervals_pos C) r) W' sL b) : JuncEdge C r 0 sR sL :=
  zero hz.hR0 hz'.hL0

/-- Larger exposed slacks keep the certificate. -/
theorem mono (h : JuncEdge C r w sR sL) {sR' sL' : ℝ} (hR' : sR ≤ sR') (hL' : sL ≤ sL') :
    JuncEdge C r w sR' sL' := by
  cases h with
  | zero hR hL => exact zero (le_trans hR hR') (le_trans hL hL')
  | freeFree h hR hL => exact freeFree h (le_trans hR hR') (le_trans hL hL')
  | freeTau h hin hR hL hw => exact freeTau h hin (le_trans hR hR') (le_trans hL hL') hw
  | tauFree h hin hR hL hw => exact tauFree h hin (le_trans hR hR') (le_trans hL hL') hw
  | sideM1 hcorner hside hcred hR =>
    exact sideM1 hcorner hside (by linarith) (le_trans hR hR')
  | m1Side hcorner hside hcred hL =>
    exact m1Side hcorner hside (by linarith) (le_trans hL hL')

/-- `(R_free, L_1tau, em = 0)` at any admissible reserve `ρ` of the node `r'`. -/
theorem free_l1tau_of {n : ℕ} {ρ : ℝ} (h : CrossFreeAt C r n)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - ρ ≤ sL)
    (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdge C r w sR sL :=
  freeTau (inner := intConc C (cycNext (numIntervals_pos C) r) 2 +
    intConc C (cycNext (numIntervals_pos C) r) 3) h hτ.bounds.2 hR (by linarith) hw

/-- `(R_1tau, L_free, em = 0)` at any admissible reserve `ρ` of the node `r`. -/
theorem r1tau_free_of {k : ℕ} {ρ : ℝ} (h : CrossFreeAt C r (k + 2)) (hτ : R1TauAt C r k)
    (hR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) - ρ ≤
      sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL)
    (hw : -(w : ℝ) * ddeg ≤ Real.pi / 3 - ρ) : JuncEdge C r w sR sL :=
  tauFree (inner := intConc C r k + intConc C r (k + 1)) h hτ.bounds.2 (by linarith) hL hw

/-- **`(R_free, L_1tau, 0)` of `clean_h1` (`l1tau_cost = -265`):** reserve `335`. -/
theorem free_l1tau {n : ℕ} (h : CrossFreeAt C r n)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (335 : ℝ) * ddeg ≤ sL) :
    JuncEdge C r (-265) sR sL :=
  free_l1tau_of h hτ hR hL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_free, L_1tau, 0)` of `ch2A` (`l1tau_cost = -264`):** reserve `336`. -/
theorem free_l1tau_264 {n : ℕ} (h : CrossFreeAt C r n)
    (hτ : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (336 : ℝ) * ddeg ≤ sL) :
    JuncEdge C r (-264) sR sL :=
  free_l1tau_of h hτ hR hL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_1tau, L_free, 0)` of `clean_h1` (`r1tau_cost = -265`):** reserve `335`. -/
theorem r1tau_free {k : ℕ} (h : CrossFreeAt C r (k + 2)) (hτ : R1TauAt C r k)
    (hR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (335 : ℝ) * ddeg ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) :
    JuncEdge C r (-265) sR sL :=
  r1tau_free_of h hτ hR hL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_1tau, L_free, 0)` of `ch2A` (`r1tau_cost = -264`):** reserve `336`. -/
theorem r1tau_free_264 {k : ℕ} (h : CrossFreeAt C r (k + 2)) (hτ : R1TauAt C r k)
    (hR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (336 : ℝ) * ddeg ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) :
    JuncEdge C r (-264) sR sL :=
  r1tau_free_of h hτ hR hL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_free, L_2tau, 0)` of `h = 3` (`l2tau_tri_cost = -277`):** node weight `-323`, i.e.
reserve `323`, with the `12τ` flank's inner half-credit `π/6 ≤ τ'_2 / 2 + inner`. -/
theorem free_l2tau {n : ℕ} {inner : ℝ} (h : CrossFreeAt C r n)
    (hin : Real.pi / 6 ≤ intConc C (cycNext (numIntervals_pos C) r) 1 / 2 + inner)
    (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 + inner - (323 : ℝ) * ddeg ≤ sL) :
    JuncEdge C r (-277) sR sL :=
  freeTau h hin hR hL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

/-- **`(R_2tau, L_free, 0)` of `h = 3` (`r2tau_tri_cost = -277`):** reserve `323`, with the
`12τ` flank's inner half-credit `π/6 ≤ inner + τ_{D-2} / 2`. -/
theorem r2tau_free {n : ℕ} {inner : ℝ} (h : CrossFreeAt C r n)
    (hin : Real.pi / 6 ≤ inner + intConc C r n / 2)
    (hR : inner + intConc C r n + intConc C r (n + 1) - (323 : ℝ) * ddeg ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) :
    JuncEdge C r (-277) sR sL :=
  tauFree h hin hR hL (by rw [pi_div_three_eq_ddeg]; push_cast; linarith)

end JuncEdge

/-! ### 2.3 `M1` corners: node certificate and both adjacent edges -/

/-- **`M1_lo` (`dm1 ≤ 17.0°`, `W = 0`) with BOTH adjacent edge certificates.** For any realized
side kinds there are corner slacks with the node certificate `ZoneCert C r 0 slL slR`, the left
edge `(R_free / R_1tau, M1)` at `m1_brk_cost = -290` / `m1_1tau_cost = -210` and the right edge
`(M1, L_free / L_1tau)` at the same costs, against ANY flank slacks dominating the consumed
concavity minus the flank reserve. -/
theorem m1_lo_juncEdges {rL r : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSide C rL kL eL) (hsR : M1RightSide C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
      (∀ sR : ℝ, eL - (kL.reserve : ℝ) * ddeg ≤ sR →
        JuncEdge C rL (-kL.creditLo) sR slL) ∧
      (∀ sL : ℝ, eR - (kR.reserve : ℝ) * ddeg ≤ sL →
        JuncEdge C r (-kR.creditLo) slR sL) := by
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_lo_edge_credits hr h hdm hsL hsR
  subst hr
  exact ⟨slL, slR, ⟨h1, h2, h3⟩, fun sR hsR' => JuncEdge.sideM1 h hsL h4 hsR',
    fun sL hsL' => JuncEdge.m1Side h hsR h5 hsL'⟩

/-- **`M1_hi` (`17.0° ≤ dm1 ≤ 30.0°`, `W = -170`) with BOTH adjacent edge certificates**
(`m1_brk_cost = -140`, `m1_1tau_cost = -60`). -/
theorem m1_hi_juncEdges {rL r : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSide C rL kL eL) (hsR : M1RightSide C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
      (∀ sR : ℝ, eL - (kL.reserve : ℝ) * ddeg ≤ sR →
        JuncEdge C rL (-kL.creditHi) sR slL) ∧
      (∀ sL : ℝ, eR - (kR.reserve : ℝ) * ddeg ≤ sL →
        JuncEdge C r (-kR.creditHi) slR sL) := by
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_hi_edge_credits hr h hdm_lo hdm_hi hsL hsR
  subst hr
  exact ⟨slL, slR, ⟨h1, h2, h3⟩, fun sR hsR' => JuncEdge.sideM1 h hsL h4 hsR',
    fun sL hsL' => JuncEdge.m1Side h hsR h5 hsL'⟩

/-- The v6 `M1` edge-cost table realized by `JuncEdge` (`M1_lo`: `-290 / -210`, `M1_hi`:
`-140 / -60`, no credit against `m1_0`). -/
theorem m1_juncEdge_costs :
    -M1Side.free.creditLo = -290 ∧ -M1Side.oneTau.creditLo = -210 ∧
    -M1Side.free.creditHi = -140 ∧ -M1Side.oneTau.creditHi = -60 ∧
    -M1Side.none.creditLo = 0 ∧ -M1Side.none.creditHi = 0 := by decide

end Bridge

/-! ## Part 3: The `hedge0`-free assignment interface for Wave 4 -/

/-- **Full cross-junction `hedge0` bridge (`hedge0_of_outerBoundary_v6`).** If every junction of
`C` carries a `JuncEdge` certificate for its v6 edge credit, the edge hypothesis `hedge0` of
`mkOuterAssignment_of_flankBins` / `cyclic_flankBin_edge_credit_sum_ge_3600` holds. -/
theorem hedge0_of_outerBoundary_v6 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (w_e_orig : Fin (numIntervals C) → ℤ) (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hedge : ∀ r, JuncEdge C r (w_e_orig r) (slR₀ r) (slL₀ (cycNext (numIntervals_pos C) r))) :
    ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r) :=
  fun r => (hedge r).hedge0

/-- **Master cyclic theorem without `hedge0`:** zone certificates, `hiT` excesses, flank bins and
junction certificates give the turn-sum bound and `3600 ≤ ∑ (W_hi + w_e_sound)`. -/
theorem cyclic_v6_edge_credit_sum_ge_3600 {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (W_lo w_e_orig Δ bLo bHi : Fin (numIntervals C) → ℤ)
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hzone : ∀ r, ZoneCert C r (W_lo r) (slL₀ r) (slR₀ r))
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hbin : ∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r))
    (hedge : ∀ r, JuncEdge C r (w_e_orig r) (slR₀ r) (slL₀ (cycNext (numIntervals_pos C) r))) :
    (∑ r : Fin (numIntervals C), intervalTurn C r ≤
      ∑ r : Fin (numIntervals C),
        (((W_lo r - Δ r) + min 0 (w_e_orig r + (Δ r - bLo r) +
          bHi (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) * ddeg) ∧
    (3600 ≤ ∑ r : Fin (numIntervals C),
      ((W_lo r - Δ r) + min 0 (w_e_orig r + (Δ r - bLo r) +
        bHi (cycNext (numIntervals_pos C) r)))) :=
  cyclic_flankBin_edge_credit_sum_ge_3600 C W_lo w_e_orig Δ bLo bHi slL₀ slR₀
    (fun r => (hzone r).hL0) (fun r => (hzone r).hR0) hΔ (fun r => (hzone r).hzone) hhiT hbin
    (hedge0_of_outerBoundary_v6 C w_e_orig slL₀ slR₀ hedge)

/-- **`mkOuterAssignment_of_v6FlankBins`: a complete `OuterAssignment M C` with ZERO residual
`hedge0` hypothesis.** Inputs per interval: the node index and weight, a zone certificate
`ZoneCert C r (W_lo r) (slL₀ r) (slR₀ r)`, the `hiT` excess `Δ r` with its turn bound, a flank
bin; per junction: a `JuncEdge` certificate. -/
noncomputable def mkOuterAssignment_of_v6FlankBins {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig Δ bLo bHi : Fin (numIntervals C) → ℤ)
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hW_eq : ∀ r, W_node (I r) = W_lo r - Δ r)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hzone : ∀ r, ZoneCert C r (W_lo r) (slL₀ r) (slR₀ r))
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hbin : ∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r))
    (hedge : ∀ r, JuncEdge C r (w_e_orig r) (slR₀ r) (slL₀ (cycNext (numIntervals_pos C) r))) :
    OuterAssignment M C :=
  mkOuterAssignment_of_flankBins C I emSeq rightAnc leftAnc W_node W_lo w_e_orig Δ bLo bHi
    slL₀ slR₀ hI_lt hE_lt hR_lt hW_lo hW_hi hW_eq (fun r => (hzone r).hL0)
    (fun r => (hzone r).hR0) hΔ (fun r => (hzone r).hzone) hhiT hbin
    (hedge0_of_outerBoundary_v6 C w_e_orig slL₀ slR₀ hedge)

/-- **Existential form with bin covers (`exists_outerAssignment_of_v6FlankBins`):** per-interval
bin covers `bins r` of `[0, Δ r]` (`flankBin_exists_mem` picks the bins) and junction
certificates give bins `(bLo r, bHi r) ∈ bins r` and an `OuterAssignment` with the given nodes and
the flank-bin deducted edge credits; no `hedge0` hypothesis remains. -/
theorem exists_outerAssignment_of_v6FlankBins {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig Δ : Fin (numIntervals C) → ℤ)
    (bins : Fin (numIntervals C) → List (ℤ × ℤ))
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hW_eq : ∀ r, W_node (I r) = W_lo r - Δ r)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hcov : ∀ r, RealBinsCover (Δ r) (bins r))
    (hzone : ∀ r, ZoneCert C r (W_lo r) (slL₀ r) (slR₀ r))
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hedge : ∀ r, JuncEdge C r (w_e_orig r) (slR₀ r) (slL₀ (cycNext (numIntervals_pos C) r))) :
    ∃ (bLo bHi : Fin (numIntervals C) → ℤ) (A : OuterAssignment M C),
      (∀ r, (bLo r, bHi r) ∈ bins r) ∧
      (∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r)) ∧
      A.I = I ∧ A.emSeq = emSeq ∧ A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧
      A.W_node = W_node ∧
      ∀ r, A.w_e r =
        min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext (numIntervals_pos C) r)) :=
  exists_outerAssignment_of_flankBins C I emSeq rightAnc leftAnc W_node W_lo w_e_orig Δ bins
    slL₀ slR₀ hI_lt hE_lt hR_lt hW_lo hW_hi hW_eq (fun r => (hzone r).hL0)
    (fun r => (hzone r).hR0) hΔ hcov (fun r => (hzone r).hzone) hhiT
    (hedge0_of_outerBoundary_v6 C w_e_orig slL₀ slR₀ hedge)

end Erdos1066.Lower19_72.OuterCrossJunc
