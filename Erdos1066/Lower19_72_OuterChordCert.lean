module

public import Erdos1066.Lower5_19_Intervals
public import Erdos1066.Lower19_72_OuterWindowSound

@[expose] public section

/-!
# Continuum Interval-Arithmetic Chord-Certificate Verifier (`19 / 72`)

Zero-`sorry`, zero-`native_decide` pure-kernel verifier certifying chord-freeness over the full
real continuum `∏ [T_lo, T_hi]` for every active window rule `(la, seq, ra)`:

1. **Precomputed `0.1°` (`ddeg`) Certified Cosine Table (`Section 1`):**
   Uses read-only `Lower5_19.Intervals.ivCosSin` (`ivS = 10^6`) ONCE at compile time (`181 + 10`
   entries verified by `decide`) to evaluate `cosLB_ddeg` and `cosRangeMin_ddeg` in `O(1)` kernel
   steps with `< 7 × 10⁻⁴` error for ALL angles `d ∈ [0, 1800]`.
2. **Exact `k = 2` `tri4–tri4` Corner-Neighbor Offset Lemmas (`Section 2`):**
   Proves `0 ≤ -cos (γ - φ)` / `0 ≤ cos (γ - φ)` for ALL corner neighbors `u_5`, `w_A`, `w_B`
   on the pair-local `k2_tri4` bisector (`T_L ≤ 5π/6`, `T_R ≤ 5π/6`, `span ≤ π`).
3. **Continuum Box-Interval Verifier (`Section 3`):**
   `PairCert` (`.triK2`, `.ancM1`, `.optPhi phi`, `.split idx mid left right`) using the
   re-zeroed-at-`i+1` virtual-junction interval propagator (`a_i = -600`, `b_{i+1} = 0` exact!),
   proving `checkPairCert_sound` over ALL real tuples `T_eff(m) ∈ [teLo_m, teHi_m]`.
4. **Direct Geometric Separation Bridge onto `OuterBoundary M.X` (`Section 4`):**
   Turns `checkPairCert` into `1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y` for ALL non-modeled
   selectable vertex pairs `{p, q, t, u_5, w_A, w_B}` + `la/ra = tri4` anchors!
-/

namespace Erdos1066.Lower19_72.OuterChordCert

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterGeomChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterM1ExactOffset
open Erdos1066.Lower19_72.OuterWindowSound

/-! ## Section 1: Pure-Kernel `0.1°` (`ddeg`) Certified Cosine Table -/

/-- Outward-rounded `Iv` enclosure of `(d : ℝ) * ddeg = d * π / 1800` for `d ≥ 0`. -/
def ddegToIv (d : Int) : Iv :=
  (divFloor (d * 3141592) 1800, divCeil (d * 3141593) 1800)

lemma memIv_ddegToIv {d : Int} (hd : 0 ≤ d) :
    memIv (ddegToIv d) ((d : ℝ) * ddeg) := by
  have hpi := memIv_pi
  have hS := ivS_pos
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1800 : (0 : Int) < 1800 := by decide
  have h1800R : (0 : ℝ) < (1800 : ℝ) := by norm_num
  constructor
  · dsimp only [ddegToIv, ddeg]
    have hfl := divFloor_le (d * 3141592) 1800 h1800
    have hdiv := div_le_div_of_nonneg_right hfl (le_of_lt hS)
    have hpi1 : (3141592 : ℝ) / (ivS : ℝ) ≤ Real.pi := hpi.1
    have hmul : (d : ℝ) * ((3141592 : ℝ) / (ivS : ℝ)) / 1800 ≤ (d : ℝ) * (Real.pi / 1800) := by
      have : (d : ℝ) * ((3141592 : ℝ) / (ivS : ℝ)) ≤ (d : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left hpi1 hdR
      linarith [div_le_div_of_nonneg_right this (le_of_lt h1800R)]
    have hcast : ((d * 3141592 : Int) : ℝ) / (1800 : Int) / (ivS : ℝ) =
        (d : ℝ) * ((3141592 : ℝ) / (ivS : ℝ)) / 1800 := by push_cast; ring
    linarith
  · dsimp only [ddegToIv, ddeg]
    have hcl := le_divCeil (d * 3141593) 1800 h1800
    have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have hpi2 : Real.pi ≤ (3141593 : ℝ) / (ivS : ℝ) := hpi.2
    have hmul : (d : ℝ) * (Real.pi / 1800) ≤ (d : ℝ) * ((3141593 : ℝ) / (ivS : ℝ)) / 1800 := by
      have : (d : ℝ) * Real.pi ≤ (d : ℝ) * ((3141593 : ℝ) / (ivS : ℝ)) :=
        mul_le_mul_of_nonneg_left hpi2 hdR
      linarith [div_le_div_of_nonneg_right this (le_of_lt h1800R)]
    have hcast : ((d * 3141593 : Int) : ℝ) / (1800 : Int) / (ivS : ℝ) =
        (d : ℝ) * ((3141593 : ℝ) / (ivS : ℝ)) / 1800 := by push_cast; ring
    linarith

/-- Precomputed 2-level (`12 × 16`) certified `(cos, sin)` enclosures for `0°, 1°, ..., 180°`. -/
def cosDegTab : List (List IvPt) := [
  [((1000000, 1000000), (0, 0)), ((999670, 999875), (17151, 17537)), ((999226, 999449), (34617, 35005)), ((998492, 998720), (52073, 52467)), ((997426, 997683), (69447, 69843)), ((996097, 996350), (86871, 87269)), ((994385, 994706), (104257, 104671)), ((992433, 992759), (121561, 121969)), ((990119, 990505), (138877, 139297)), ((987486, 987859), (156145, 156577)), ((984667, 985053), (173393, 173825)), ((981450, 981890), (190501, 190949)), ((977992, 978396), (207615, 208075)), ((974190, 974596), (224677, 225127)), ((970125, 970536), (241613, 242061)), ((965774, 966182), (258525, 258981))],
  [((961077, 961491), (275361, 275823)), ((956128, 956579), (292103, 292601)), ((950846, 951282), (308705, 309185)), ((945349, 945789), (325287, 325767)), ((939522, 939987), (341753, 342263)), ((933408, 933860), (358061, 358559)), ((926999, 927506), (374319, 374843)), ((920312, 920789), (390433, 390979)), ((913372, 913844), (406399, 406917)), ((906112, 906590), (422305, 422829)), ((898560, 899058), (438065, 438585)), ((890770, 891259), (453699, 454239)), ((882709, 883230), (469145, 469701)), ((874390, 874921), (484483, 485065)), ((865818, 866328), (499723, 500257)), ((856978, 857497), (514723, 515283))],
  [((847795, 848314), (529601, 530161)), ((838406, 838979), (544355, 544939)), ((828792, 829373), (558921, 559515)), ((818919, 819462), (573257, 573833)), ((808742, 809298), (587483, 588069)), ((798387, 798979), (601533, 602159)), ((787785, 788331), (615359, 615929)), ((776883, 777439), (629033, 629611)), ((765756, 766374), (642485, 643101)), ((754405, 755018), (655779, 656399)), ((742865, 743474), (668811, 669461)), ((731081, 731680), (681723, 682337)), ((719023, 719662), (694405, 695049)), ((706825, 707416), (706797, 707413)), ((694344, 695003), (719005, 719709)), ((681686, 682324), (731009, 731661))],
  [((668878, 669529), (742775, 743455)), ((655767, 656418), (754361, 755029)), ((642514, 643165), (765741, 766421)), ((629010, 629646), (776853, 777507)), ((615359, 616022), (787665, 788339)), ((601482, 602163), (798309, 799015)), ((587450, 588108), (808727, 809397)), ((573278, 573944), (818829, 819513)), ((558864, 559536), (828711, 829397)), ((544275, 544991), (838367, 839101)), ((529517, 530231), (847681, 848425)), ((514726, 515424), (856829, 857537)), ((499693, 500372), (865715, 866411)), ((484452, 485143), (874295, 874999)), ((469162, 469867), (882633, 883345)), ((453634, 454346), (890669, 891387))],
  [((437980, 438704), (898455, 899185)), ((422250, 422893), (905989, 906631)), ((406368, 407093), (913253, 913983)), ((390443, 391186), (920145, 920893)), ((374271, 375028), (926837, 927603)), ((358037, 358789), (933167, 933925)), ((341652, 342411), (939291, 940059)), ((325178, 325958), (945143, 945933)), ((308673, 309449), (950685, 951467)), ((291985, 292726), (955917, 956665)), ((275258, 276080), (960845, 961677)), ((258425, 259212), (965521, 966313)), ((241559, 242334), (969927, 970705)), ((224527, 225353), (973973, 974803)), ((207466, 208265), (977749, 978551)), ((190352, 191289), (981135, 982081))],
  [((173274, 174071), (984447, 985249)), ((156015, 156834), (987331, 988155)), ((138692, 139526), (989845, 990681)), ((121434, 122251), (992127, 992945)), ((104080, 105026), (994063, 995011)), ((86759, 87585), (995795, 996623)), ((69355, 70254), (997147, 998047)), ((51941, 52773), (998231, 999063)), ((34441, 35302), (999019, 999879)), ((17054, 17979), (999403, 1000000)), ((-412, 447), (999551, 1000000)), ((-17906, -17032), (999467, 1000000)), ((-35393, -34525), (998977, 999843)), ((-52783, -51851), (998177, 999109)), ((-70207, -69321), (997135, 998021)), ((-87668, -86767), (995753, 996653))],
  [((-105004, -104067), (994063, 994997)), ((-122271, -121364), (992131, 993037)), ((-139602, -138699), (989819, 990723)), ((-156903, -156053), (987277, 988127)), ((-174067, -173155), (984395, 985305)), ((-191254, -190360), (981179, 982071)), ((-208421, -207493), (977715, 978641)), ((-225371, -224478), (973947, 974839)), ((-242361, -241480), (969837, 970715)), ((-259326, -258453), (965529, 966399)), ((-276053, -275167), (960841, 961725)), ((-292764, -291872), (955875, 956765)), ((-309489, -308574), (950607, 951515)), ((-326028, -325098), (945087, 946011)), ((-342471, -341536), (939277, 940205)), ((-358876, -357893), (933071, 934049))],
  [((-375081, -374148), (926719, 927647)), ((-391208, -390272), (920049, 920979)), ((-407212, -406169), (913017, 914049)), ((-423073, -422135), (905849, 906779)), ((-438827, -437952), (898337, 899207)), ((-454474, -453438), (890523, 891557)), ((-469981, -468997), (882463, 883443)), ((-485278, -484362), (874175, 875085)), ((-500485, -499513), (865545, 866513)), ((-515552, -514564), (856659, 857641)), ((-530380, -529425), (847581, 848529)), ((-545164, -544196), (838189, 839151)), ((-559641, -558704), (828605, 829539)), ((-574118, -573095), (818627, 819649)), ((-588277, -587316), (808509, 809465)), ((-602344, -601326), (798125, 799143))],
  [((-616096, -615114), (787523, 788501)), ((-629849, -628848), (776667, 777663)), ((-643208, -642324), (765603, 766487)), ((-656545, -655569), (754199, 755167)), ((-669594, -668676), (742689, 743605)), ((-682539, -681589), (730839, 731789)), ((-695112, -694153), (718915, 719867)), ((-707583, -706666), (706657, 707571)), ((-719839, -718868), (694173, 695141)), ((-731871, -730842), (681501, 682517)), ((-743628, -742667), (668623, 669575)), ((-755135, -754207), (655607, 656531)), ((-766584, -765586), (642267, 643265)), ((-777599, -776633), (628851, 629811)), ((-788557, -787488), (615129, 616191)), ((-799153, -798174), (601277, 602253))],
  [((-809426, -808458), (587323, 588287)), ((-819640, -818696), (573117, 574055)), ((-829527, -828581), (558711, 559653)), ((-839112, -838219), (544163, 545057)), ((-848527, -847613), (529417, 530333)), ((-857634, -856666), (514567, 515533)), ((-866464, -865560), (499553, 500455)), ((-875109, -874173), (484347, 485275)), ((-883363, -882473), (468973, 469863)), ((-891468, -890491), (453511, 454487)), ((-899290, -898280), (437911, 438911)), ((-906728, -905852), (422159, 423033)), ((-914009, -913142), (406297, 407163)), ((-920944, -920017), (390285, 391207)), ((-927618, -926654), (374137, 375095)), ((-934016, -933103), (357873, 358785))],
  [((-940157, -939288), (341547, 342415)), ((-945946, -945022), (325169, 326089)), ((-951491, -950591), (308611, 309509)), ((-956758, -955890), (291893, 292761)), ((-961688, -960840), (275129, 275973)), ((-966344, -965460), (258423, 259303)), ((-970764, -969841), (241469, 242389)), ((-974796, -973925), (224495, 225363)), ((-978611, -977645), (207481, 208447)), ((-982070, -981120), (190353, 191299)), ((-985263, -984405), (173199, 174053)), ((-988136, -987237), (155925, 156823)), ((-990672, -989806), (138765, 139629)), ((-993019, -992126), (121429, 122321)), ((-994992, -994114), (104049, 104927)), ((-996614, -995772), (86807, 87651))],
  [((-998011, -997129), (69333, 70209)), ((-999080, -998214), (51907, 52773)), ((-999702, -998954), (34581, 35363)), ((-999929, -999414), (17073, 17893)), ((-1000000, -999602), (-399, 413)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0))]
]

/-- Precomputed certified `(cos, sin)` enclosures for `0.0°, 0.1°, ..., 0.9°`. -/
def cosTenthTab : List IvPt := [
  ((1000000, 1000000), (0, 0)), ((999808, 1000000), (1473, 1857)), ((999805, 999999), (3201, 3585)),
  ((999799, 999994), (4929, 5313)), ((999790, 999987), (6721, 7105)), ((999777, 999975), (8449, 8833)),
  ((999765, 999963), (10177, 10561)), ((999745, 999945), (11905, 12289)), ((999723, 999928), (13697, 14081)),
  ((999704, 999905), (15425, 15809))
]

def lookupDegCS (q : Nat) : IvPt :=
  (cosDegTab.getD (q / 16) []).getD (q % 16) ((0, 0), (0, 0))

def lookupTenthCS (r : Nat) : IvPt :=
  cosTenthTab.getD r ((0, 0), (0, 0))

def ivPtContains (outer inner : IvPt) : Bool :=
  decide (outer.1.1 ≤ inner.1.1) && decide (inner.1.2 ≤ outer.1.2) &&
  decide (outer.2.1 ≤ inner.2.1) && decide (inner.2.2 ≤ outer.2.2)

set_option maxRecDepth 16384 in
theorem cosDegTab_check :
    (List.range 181).all (fun k =>
      ivPtContains (lookupDegCS k) (ivCosSin (ddegToIv (10 * (k : Int))))) = true := by
  decide

set_option maxRecDepth 16384 in
theorem cosTenthTab_check :
    (List.range 10).all (fun r =>
      ivPtContains (lookupTenthCS r) (ivCosSin (ddegToIv (r : Int)))) = true := by
  decide

private lemma memPt_of_ivPtContains {outer inner : IvPt} {p : Plane}
    (h : ivPtContains outer inner = true) (hp : memPt inner p) : memPt outer p := by
  unfold ivPtContains at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨memIv_mono hp.1 h1 h2, memIv_mono hp.2 h3 h4⟩

private lemma ddegToIv_bd {d : Int} (h0 : 0 ≤ d) (h18 : d ≤ 1800) :
    -64 * ivS ≤ (ddegToIv d).1 ∧ (ddegToIv d).2 ≤ 64 * ivS := by
  have hlo : (0 : Int) ≤ (ddegToIv d).1 := by
    dsimp only [ddegToIv, divFloor]
    exact Int.ediv_nonneg (by omega) (by decide)
  have hhi : (ddegToIv d).2 ≤ 4000000 := by
    dsimp only [ddegToIv, divCeil]
    set num : Int := d * 3141593 + 1800 - 1
    have hmul : num ≤ 4000000 * 1800 := by dsimp only [num]; omega
    have h1 : 1800 * Int.ediv num 1800 + Int.emod num 1800 = num := Int.mul_ediv_add_emod num 1800
    have h2 : 0 ≤ Int.emod num 1800 := Int.emod_nonneg num (by decide : (1800 : Int) ≠ 0)
    omega
  dsimp only [ivS] at *
  omega

/-- Pure-kernel certified lower bound on `cos ((d : ℝ) * ddeg)` in scale `ivS = 10^6` for `0 ≤ d ≤ 1800`. -/
def cosLB_ddeg (d : Int) : Int :=
  if d ≤ 0 then ivS
  else if 1800 ≤ d then -ivS
  else
    let q : Nat := (d / 10).toNat
    let r : Nat := (d % 10).toNat
    let cs1 := lookupDegCS q
    let cs2 := lookupTenthCS r
    (ivSub (ivMul cs1.1 cs2.1) (ivMul cs1.2 cs2.2)).1

theorem cosLB_ddeg_le {d : Int} (h0 : 0 ≤ d) (h18 : d ≤ 1800) :
    (cosLB_ddeg d : ℝ) / (ivS : ℝ) ≤ Real.cos ((d : ℝ) * ddeg) := by
  unfold cosLB_ddeg
  by_cases hd0 : d ≤ 0
  · have hdeq : d = 0 := by omega
    subst hdeq
    simp
  · simp only [hd0, ↓reduceIte]
    by_cases hd18 : 1800 ≤ d
    · simp only [hd18, ↓reduceIte]
      rw [Int.cast_neg, neg_div, div_self (ne_of_gt ivS_pos)]
      exact Real.neg_one_le_cos _
    · simp only [hd18, ↓reduceIte]
      set q : Nat := (d / 10).toNat
      set r : Nat := (d % 10).toNat
      have hq_lt : q < 181 := by omega
      have hr_lt : r < 10 := by omega
      have hd_eq : d = 10 * (q : Int) + (r : Int) := by
        have h1 := Int.mul_ediv_add_emod d 10
        have hq0 : 0 ≤ d / 10 := Int.ediv_nonneg (by omega) (by decide)
        have hr0 : 0 ≤ d % 10 := Int.emod_nonneg d (by decide)
        have hqc : (q : Int) = d / 10 := Int.toNat_of_nonneg hq0
        have hrc : (r : Int) = d % 10 := Int.toNat_of_nonneg hr0
        omega
      have hq10_le : 10 * (q : Int) ≤ 1800 := by omega
      have hq_ok := List.all_eq_true.mp cosDegTab_check q (List.mem_range.mpr hq_lt)
      have hr_ok := List.all_eq_true.mp cosTenthTab_check r (List.mem_range.mpr hr_lt)
      have hcs1 : memPt (lookupDegCS q)
          !₂[Real.cos (((10 * (q : Int) : Int) : ℝ) * ddeg), Real.sin (((10 * (q : Int) : Int) : ℝ) * ddeg)] :=
        memPt_of_ivPtContains hq_ok
          (memPt_ivCosSin (memIv_ddegToIv (by omega)) (ddegToIv_bd (by omega) hq10_le))
      have hcs2 : memPt (lookupTenthCS r)
          !₂[Real.cos (((r : Int) : ℝ) * ddeg), Real.sin (((r : Int) : ℝ) * ddeg)] :=
        memPt_of_ivPtContains hr_ok
          (memPt_ivCosSin (memIv_ddegToIv (by omega)) (ddegToIv_bd (by omega) (by omega)))
      have hsub := memIv_sub (memIv_mul hcs1.1 hcs2.1) (memIv_mul hcs1.2 hcs2.2)
      have hcos_add : Real.cos ((d : ℝ) * ddeg) =
          Real.cos (((10 * (q : Int) : Int) : ℝ) * ddeg) * Real.cos (((r : Int) : ℝ) * ddeg) -
          Real.sin (((10 * (q : Int) : Int) : ℝ) * ddeg) * Real.sin (((r : Int) : ℝ) * ddeg) := by
        rw [← Real.cos_add]
        have hcast : (d : ℝ) = ((10 * (q : Int) : Int) : ℝ) + ((r : Int) : ℝ) := by exact_mod_cast hd_eq
        exact congrArg Real.cos (by rw [hcast, add_mul])
      rw [hcos_add]
      exact hsub.1

/-- Pure-kernel certified lower bound on `min_{θ ∈ [a·ddeg, b·ddeg]} cos (θ - phi·ddeg)` in scale `ivS`. -/
def cosRangeMin_ddeg (a b phi : Int) : Int :=
  let lo := a - phi
  let hi := b - phi
  if hi < lo then ivS
  else if -1800 ≤ lo && hi ≤ 1800 then
    cosLB_ddeg (max (-lo) hi)
  else if 1800 < lo && hi ≤ 5400 then
    cosLB_ddeg (max (-(lo - 3600)) (hi - 3600))
  else if -5400 ≤ lo && hi < -1800 then
    cosLB_ddeg (max (-(lo + 3600)) (hi + 3600))
  else -ivS

private lemma cos_ge_of_abs_le_ddeg {t : ℝ} {M : Int}
    (hM0 : 0 ≤ M) (hM18 : M ≤ 1800)
    (ht1 : -((M : ℝ) * ddeg) ≤ t) (ht2 : t ≤ (M : ℝ) * ddeg) :
    (cosLB_ddeg M : ℝ) / (ivS : ℝ) ≤ Real.cos t := by
  have hd_pos := ddeg_pos
  have hMpi : (M : ℝ) * ddeg ≤ Real.pi := by
    have hMle : (M : ℝ) ≤ 1800 := by exact_mod_cast hM18
    unfold ddeg; nlinarith [Real.pi_pos]
  have htabs : |t| ≤ (M : ℝ) * ddeg := abs_le.mpr ⟨ht1, ht2⟩
  have hcos_abs : Real.cos ((M : ℝ) * ddeg) ≤ Real.cos t := by
    rw [← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hMpi htabs
  exact le_trans (cosLB_ddeg_le hM0 hM18) hcos_abs

theorem cosRangeMin_ddeg_le {a b phi : Int} {θ : ℝ}
    (hlo : (a : ℝ) * ddeg ≤ θ) (hhi : θ ≤ (b : ℝ) * ddeg) :
    (cosRangeMin_ddeg a b phi : ℝ) / (ivS : ℝ) ≤ Real.cos (θ - (phi : ℝ) * ddeg) := by
  have hd_pos := ddeg_pos
  have hab : a ≤ b := by
    have h1 : (a : ℝ) * ddeg ≤ (b : ℝ) * ddeg := le_trans hlo hhi
    exact_mod_cast (le_of_mul_le_mul_right h1 hd_pos)
  unfold cosRangeMin_ddeg
  have hnot_lt : ¬(b - phi < a - phi) := by omega
  simp only [hnot_lt, ↓reduceIte]
  have ht_lo : ((a - phi : Int) : ℝ) * ddeg ≤ θ - (phi : ℝ) * ddeg := by
    push_cast; linarith
  have ht_hi : θ - (phi : ℝ) * ddeg ≤ ((b - phi : Int) : ℝ) * ddeg := by
    push_cast; linarith
  by_cases h1 : (-1800 ≤ a - phi && b - phi ≤ 1800) = true
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    set M := max (-(a - phi)) (b - phi)
    have hM0 : 0 ≤ M := by omega
    have hM18 : M ≤ 1800 := by omega
    have hloM : -(M : ℝ) ≤ ((a - phi : Int) : ℝ) := by exact_mod_cast (by omega : -M ≤ a - phi)
    have hhiM : ((b - phi : Int) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b - phi ≤ M)
    exact cos_ge_of_abs_le_ddeg hM0 hM18
      (by nlinarith) (by nlinarith)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (1800 < a - phi && b - phi ≤ 5400) = true
    · simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      set M := max (-((a - phi) - 3600)) ((b - phi) - 3600)
      have hM0 : 0 ≤ M := by omega
      have hM18 : M ≤ 1800 := by omega
      have h2pi : (3600 : ℝ) * ddeg = 2 * Real.pi := by unfold ddeg; ring
      rw [← Real.cos_sub_two_pi (θ - (phi : ℝ) * ddeg)]
      have hloM : -(M : ℝ) ≤ ((a - phi - 3600 : Int) : ℝ) := by exact_mod_cast (by omega : -M ≤ a - phi - 3600)
      have hhiM : ((b - phi - 3600 : Int) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b - phi - 3600 ≤ M)
      have ht_lo' : ((a - phi - 3600 : Int) : ℝ) * ddeg ≤ θ - (phi : ℝ) * ddeg - 2 * Real.pi := by
        push_cast; linarith
      have ht_hi' : θ - (phi : ℝ) * ddeg - 2 * Real.pi ≤ ((b - phi - 3600 : Int) : ℝ) * ddeg := by
        push_cast; linarith
      exact cos_ge_of_abs_le_ddeg hM0 hM18 (by nlinarith) (by nlinarith)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (-5400 ≤ a - phi && b - phi < -1800) = true
      · simp only [h3, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        set M := max (-((a - phi) + 3600)) ((b - phi) + 3600)
        have hM0 : 0 ≤ M := by omega
        have hM18 : M ≤ 1800 := by omega
        have h2pi : (3600 : ℝ) * ddeg = 2 * Real.pi := by unfold ddeg; ring
        rw [← Real.cos_add_two_pi (θ - (phi : ℝ) * ddeg)]
        have hloM : -(M : ℝ) ≤ ((a - phi + 3600 : Int) : ℝ) := by exact_mod_cast (by omega : -M ≤ a - phi + 3600)
        have hhiM : ((b - phi + 3600 : Int) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b - phi + 3600 ≤ M)
        have ht_lo' : ((a - phi + 3600 : Int) : ℝ) * ddeg ≤ θ - (phi : ℝ) * ddeg + 2 * Real.pi := by
          push_cast; linarith
        have ht_hi' : θ - (phi : ℝ) * ddeg + 2 * Real.pi ≤ ((b - phi + 3600 : Int) : ℝ) * ddeg := by
          push_cast; linarith
        exact cos_ge_of_abs_le_ddeg hM0 hM18 (by nlinarith) (by nlinarith)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_neg, neg_div, div_self (ne_of_gt ivS_pos)]
        exact Real.neg_one_le_cos _

/-! ## Section 2: Exact `k = 2` `tri4–tri4` Corner-Neighbor Offset Lemmas (`u_5, w_A, w_B`) -/

/-- Left corner neighbor (`u_5` or `w_B`) has non-negative projection offset `-cos(γ - φ) ≥ 0`
on the pair-local `k2_tri4` bisector `φ = (min θ₀ β_lo + max α₂ (θ₀ + π/3)) / 2`! -/
theorem k2_tri4_left_intNb_offset_nonneg {θ₀ α₂ β_lo γ : ℝ}
    (hα0 : θ₀ ≤ α₂) (hβlo : (θ₀ + Real.pi / 3) - β_lo ≤ 5 * Real.pi / 6)
    (_hspan : max α₂ (θ₀ + Real.pi / 3) - min θ₀ β_lo ≤ Real.pi)
    (hγlo : α₂ + 2 * Real.pi / 3 ≤ γ) (hγhi : γ ≤ θ₀ + 7 * Real.pi / 6) :
    let φ := (min θ₀ β_lo + max α₂ (θ₀ + Real.pi / 3)) / 2
    0 ≤ -Real.cos (γ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_ge : θ₀ - Real.pi / 2 ≤ min θ₀ β_lo := le_min (by linarith) (by linarith)
  have hlo_le : min θ₀ β_lo ≤ θ₀ := min_le_left _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α₂ (θ₀ + Real.pi / 3) := le_max_right _ _
  have hφ_hi : φ ≤ α₂ + Real.pi / 6 := by
    dsimp only [φ]
    rcases le_total α₂ (θ₀ + Real.pi / 3) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  have hφ_lo : θ₀ - Real.pi / 12 ≤ φ := by dsimp only [φ]; linarith
  rw [show γ - φ = (γ - Real.pi - φ) + Real.pi by ring, Real.cos_add_pi, neg_neg]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- Right corner neighbor (`u_5` or `w_A`) has non-negative projection offset `cos(γ - φ) ≥ 0`
on the pair-local `k2_tri4` bisector `φ = (min θ₀ β₁ + max α_hi (θ₀ + π/3)) / 2`! -/
theorem k2_tri4_right_intNb_offset_nonneg {θ₀ α_hi β₁ γ : ℝ}
    (hαhi : α_hi - θ₀ ≤ 5 * Real.pi / 6) (hβhi : β₁ ≤ θ₀ + Real.pi / 3)
    (_hspan : max α_hi (θ₀ + Real.pi / 3) - min θ₀ β₁ ≤ Real.pi)
    (hγlo : θ₀ + Real.pi / 6 ≤ γ) (hγhi : γ ≤ β₁ + Real.pi / 3) :
    let φ := (min θ₀ β₁ + max α_hi (θ₀ + Real.pi / 3)) / 2
    0 ≤ Real.cos (γ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le1 : min θ₀ β₁ ≤ θ₀ := min_le_left _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α_hi (θ₀ + Real.pi / 3) := le_max_right _ _
  have hhi_le : max α_hi (θ₀ + Real.pi / 3) ≤ θ₀ + 5 * Real.pi / 6 := max_le (by linarith) (by linarith)
  have hφ_lo : β₁ - Real.pi / 6 ≤ φ := by
    dsimp only [φ]
    rcases le_total θ₀ β₁ with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  have hφ_hi : φ ≤ θ₀ + 5 * Real.pi / 12 := by dsimp only [φ]; linarith
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- Left `midnt` corner neighbor `w_A` (`p_B - w_A = uVec α' - uVec γ_A`) has combined offset
`0 ≤ cos (α' - φ) - cos (γ_A - φ)` on the pair-local `k2_tri4` bisector `φ`! -/
theorem k2_tri4_left_wA_offset_nonneg {θ₀ α' β_lo γ : ℝ}
    (hα0 : θ₀ ≤ α') (hβlo : (θ₀ + Real.pi / 3) - β_lo ≤ 5 * Real.pi / 6)
    (hspan : max α' (θ₀ + Real.pi / 3) - min θ₀ β_lo ≤ Real.pi)
    (hγlo : α' + Real.pi / 3 ≤ γ) (hγhi : γ ≤ θ₀ + 7 * Real.pi / 6) :
    let φ := (min θ₀ β_lo + max α' (θ₀ + Real.pi / 3)) / 2
    0 ≤ Real.cos (α' - φ) - Real.cos (γ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_ge : θ₀ - Real.pi / 2 ≤ min θ₀ β_lo := le_min (by linarith) (by linarith)
  have hlo_le : min θ₀ β_lo ≤ θ₀ := min_le_left _ _
  have hhi_ge1 : α' ≤ max α' (θ₀ + Real.pi / 3) := le_max_left _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α' (θ₀ + Real.pi / 3) := le_max_right _ _
  have hφ_hi : φ ≤ α' + Real.pi / 6 := by
    dsimp only [φ]
    rcases le_total α' (θ₀ + Real.pi / 3) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  have hφ_lo : θ₀ - Real.pi / 12 ≤ φ := by dsimp only [φ]; linarith
  have hφ_lo' : α' - Real.pi / 2 ≤ φ := by dsimp only [φ]; linarith
  rw [show γ - φ = (γ - Real.pi - φ) + Real.pi by ring, Real.cos_add_pi, sub_neg_eq_add]
  set u := α' - φ
  set v := γ - Real.pi - φ
  have hid : Real.cos u + Real.cos v = 2 * Real.cos ((u + v) / 2) * Real.cos ((u - v) / 2) := by
    have e1 : (u + v) / 2 + (u - v) / 2 = u := by ring
    have e2 : (u + v) / 2 - (u - v) / 2 = v := by ring
    calc Real.cos u + Real.cos v
        = Real.cos ((u + v) / 2 + (u - v) / 2) + Real.cos ((u + v) / 2 - (u - v) / 2) := by rw [e1, e2]
      _ = 2 * Real.cos ((u + v) / 2) * Real.cos ((u - v) / 2) := by
          rw [Real.cos_add, Real.cos_sub]; ring
  rw [hid]
  have hc1 : 0 ≤ Real.cos ((u + v) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [u, v]; linarith, by dsimp only [u, v]; linarith⟩
  have hc2 : 0 ≤ Real.cos ((u - v) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [u, v]; linarith, by dsimp only [u, v]; linarith⟩
  nlinarith

/-- Right `midnt` corner neighbor `w_B` (`w_B - p_A = uVec β' + uVec γ_B`) has combined offset
`0 ≤ cos (β' - φ) + cos (γ_B - φ)` on the pair-local `k2_tri4` bisector `φ`! -/
theorem k2_tri4_right_wB_offset_nonneg {θ₀ α_hi β' γ : ℝ}
    (hαhi : α_hi - θ₀ ≤ 5 * Real.pi / 6) (hβhi : β' ≤ θ₀ + Real.pi / 3)
    (hspan : max α_hi (θ₀ + Real.pi / 3) - min θ₀ β' ≤ Real.pi)
    (hγlo : θ₀ + Real.pi / 6 ≤ γ) (hγhi : γ ≤ β' + 2 * Real.pi / 3) :
    let φ := (min θ₀ β' + max α_hi (θ₀ + Real.pi / 3)) / 2
    0 ≤ Real.cos (β' - φ) + Real.cos (γ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le1 : min θ₀ β' ≤ θ₀ := min_le_left _ _
  have hlo_le2 : min θ₀ β' ≤ β' := min_le_right _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α_hi (θ₀ + Real.pi / 3) := le_max_right _ _
  have hhi_le : max α_hi (θ₀ + Real.pi / 3) ≤ θ₀ + 5 * Real.pi / 6 := max_le (by linarith) (by linarith)
  have hφ_lo : β' - Real.pi / 6 ≤ φ := by
    dsimp only [φ]
    rcases le_total θ₀ β' with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  have hφ_hi : φ ≤ θ₀ + 5 * Real.pi / 12 := by dsimp only [φ]; linarith
  have hφ_hi' : φ ≤ β' + Real.pi / 2 := by dsimp only [φ]; linarith
  set u := β' - φ
  set v := γ - φ
  have hid : Real.cos u + Real.cos v = 2 * Real.cos ((u + v) / 2) * Real.cos ((u - v) / 2) := by
    have e1 : (u + v) / 2 + (u - v) / 2 = u := by ring
    have e2 : (u + v) / 2 - (u - v) / 2 = v := by ring
    calc Real.cos u + Real.cos v
        = Real.cos ((u + v) / 2 + (u - v) / 2) + Real.cos ((u + v) / 2 - (u - v) / 2) := by rw [e1, e2]
      _ = 2 * Real.cos ((u + v) / 2) * Real.cos ((u - v) / 2) := by
          rw [Real.cos_add, Real.cos_sub]; ring
  rw [hid]
  have hc1 : 0 ≤ Real.cos ((u + v) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [u, v]; linarith, by dsimp only [u, v]; linarith⟩
  have hc2 : 0 ≤ Real.cos ((u - v) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [u, v]; linarith, by dsimp only [u, v]; linarith⟩
  nlinarith

/-! ## Section 3: Continuum Box-Interval Verifier (`GeomNodeSpec`, `PairCert`, `checkPairCert`) -/

/-- Static geometric specification of one interval (or virtual `la/ra = tri4` anchor) in `ddeg`.
For non-`M1` intervals, `teLo..teHi` bounds `T_eff = T ∈ [0, 1500]`;
for `M1` intervals (`isM1 = true`), `teLo..teHi` bounds `T_eff = 600 + dm1 ∈ [600, 1500]`;
for virtual `tri4` anchors (`isAnc = true`), `teLo = teHi = 0`, `dMin = 1`, `isM1 = false`, `hasT = false`,
and `tL` (for left anchor) / `t0` (for right anchor) records whether the anchor's triangle is shared. -/
structure GeomBlockSpec where
  teLo  : Int
  teHi  : Int
  dMin  : Nat
  isM1  : Bool
  t0    : Bool
  tL    : Bool
  hasT  : Bool
  isAnc : Bool
  deriving DecidableEq, Repr

/-- Continuum box-subdivision certificate for a single pair `(i, j)` (`0 ≤ i < j < M`):
- `.triK2`: algebraic `k = 2` `tri4–tri4` separation (`span ≤ 1800`, `teHi ≤ 1500`),
- `.ancM1`: trivial adjacent `(anc_L, M1)` or `(M1, anc_R)` pair,
- `.optPhi phi`: fixed projection angle `phi` (in `ddeg`, relative to `ψ(i+1) = 0`) proving
  EVERY pair projection across the ENTIRE box exceeds `ivS = 10^6`,
- `.split idx mid left right`: bisects block `idx`'s `T_eff` box `[lo, hi]` into `[lo, mid]` and `[mid, hi]`. -/
inductive PairCert where
  | triK2
  | ancM1
  | optPhi (phi : Int)
  | split (idx : Nat) (mid : Int) (left right : PairCert)
  deriving DecidableEq, Repr

/-- Auxiliary forward propagator of `[psiLo, psiHi]` starting from `psi(i + 1) = (0, 0)`. -/
def propPsiFwd (boxes : List (Int × Int)) : Nat → Int × Int → List (Int × Int)
  | 0, _ => []
  | n + 1, cur =>
    match boxes with
    | [] => []
    | (teLo, teHi) :: rest =>
      cur :: propPsiFwd rest n (cur.1 + 600 - teHi, cur.2 + 600 - teLo)

/-- Re-zeroed-at-`i+1` per-block interval geometry on sub-slice `sub = blocks[i..j]`:
returns for each local index `s ∈ [0, j - i]` the tuple
`(aLo, bHi, endLo, endHi, startLo, startHi, teLo, teHi)`. -/
def subBlockGeom (sub : List GeomBlockSpec) (subBox : List (Int × Int)) :
    List (Int × Int × Int × Int × Int × Int) :=
  match sub, subBox with
  | [], _ => []
  | b0 :: restB, (teLo0, teHi0) :: restBox =>
    -- Block `s = 0` (`i`): `ψ(i+1) = 0`, so `a_i = -600` EXACTLY and `b_i ∈ [teLo0 - 600, teHi0 - 600]` (or `-600` if `isAnc`)!
    let bHi0 : Int := if b0.isAnc then -600 else teHi0 - 600
    let entry0 := (-600, bHi0, -600, -600, if b0.isAnc then -600 else teLo0 - 600, bHi0)
    -- Blocks `s ≥ 1` (`i + 1 .. j`): forward from `psi(i + 1) = (0, 0)`:
    let rec go (bs : List GeomBlockSpec) (bxs : List (Int × Int)) (pLo pHi : Int) :
        List (Int × Int × Int × Int × Int × Int) :=
      match bs, bxs with
      | [], _ => []
      | b :: bs', (tLo, tHi) :: bxs' =>
        if b.isAnc then
          -- Right virtual anchor `e_{end} = ψ(k) ∈ [pLo, pHi]`:
          (pLo, pHi, pLo, pHi, pLo, pHi) :: go bs' bxs' pLo pHi
        else
          (pLo - tHi, pHi, pLo - tHi, pHi - tLo, pLo, pHi) ::
            go bs' bxs' (pLo + 600 - tHi) (pHi + 600 - tLo)
      | _, _ => []
    entry0 :: go restB restBox 0 0
  | _, _ => []

/-- Default dummy `GeomBlockSpec` for safe `List.getD` indexing. -/
def defaultBlockSpec : GeomBlockSpec := ⟨0, 0, 1, false, false, false, false, false⟩

/-- Pure integer threshold checker for `.optPhi` (decoupled from list/geometry indexing). -/
def checkOptPhiThresh (len : Nat) (bL bR bNext bPrev : GeomBlockSpec)
    (ci cj eL eR cLq cRq Lq0 Rq0 midSum : Int) : Bool :=
  let INF : Int := 99000000
  let L_p1 := eL
  let L_p2 := eL + ci
  let L_q0 := if bL.tL || bL.isAnc then Lq0 else INF
  let L_q1 := eL + cLq
  let L_t  := if bL.hasT then eL + 2 * cLq else INF
  let R_p1 := eR
  let R_p2 := eR + cj
  let R_q0 := if bR.t0 || bR.isAnc then Rq0 else INF
  let R_q1 := eR + cRq
  let R_t  := if bR.hasT then eR + 2 * cRq else INF
  if len == 2 then
    if !bL.isM1 && !bR.isM1 then
      let Ld := if bL.isAnc then INF else min L_p2 (min L_q1 L_t)
      let Rd := if bR.isAnc then INF else min R_p2 (min R_q1 R_t)
      decide (ivS < min (Ld + R_p1) (min (L_p1 + Rd) (min (Ld + Rd) (min (L_q0 + Rd) (Ld + R_q0)))))
    else if !bL.isM1 && bR.isM1 then
      if bL.isAnc then true else decide (ivS < min L_p2 (min L_q1 L_t) + cj)
    else if bL.isM1 && !bR.isM1 then
      if bR.isAnc then true else decide (ivS < ci + min R_p2 (min R_q1 R_t))
    else decide (ivS < ci + cj)
  else if len == 3 && bNext.isM1 then
    let Ld := if bL.isAnc then L_p1 else min L_p1 (min L_q1 L_t)
    let Rd := if bR.isAnc then R_p1 else min R_p1 (min R_q1 R_t)
    decide (ivS < min (Ld + midSum + Rd) (min (L_q0 + midSum + Rd) (Ld + midSum + R_q0)))
  else
    let L_base := if bL.isM1 || bL.isAnc then L_p1 else min L_p1 (min L_q1 L_t)
    let L_use := if (bL.isAnc && !bL.tL) || (!bL.isAnc && bL.tL && !bNext.t0) then min L_base L_q0 else L_base
    let R_base := if bR.isM1 || bR.isAnc then R_p1 else min R_p1 (min R_q1 R_t)
    let R_use := if (bR.isAnc && !bR.t0) || (!bR.isAnc && bR.t0 && !bPrev.tL) then min R_base R_q0 else R_base
    decide (ivS < L_use + midSum + R_use)

/-- Check whether a leaf `.optPhi phi` certifies ALL non-modeled pairs between block `0` and block `L`
on sub-slice `sub` (`sub.length = L + 1 ≥ 2`) with box `subBox`!
Includes `needLq0` (`tL_0 ∧ ¬t0_1`) and `needRq0` (`t0_L ∧ ¬tL_{L-1}`) for full safety. -/
def checkOptPhiLeaf (sub : List GeomBlockSpec) (subBox : List (Int × Int)) (phi : Int) : Bool :=
  let geoms := subBlockGeom sub subBox
  decide (2 ≤ sub.length) && (sub.length == subBox.length) && (geoms.length == sub.length) &&
  geoms.all (fun g => decide (-900 ≤ g.1 - phi) && decide (g.2.1 - phi ≤ 900)) &&
  (let bL := sub.getD 0 defaultBlockSpec
   let bR := sub.getD (sub.length - 1) defaultBlockSpec
   let bNext := sub.getD 1 defaultBlockSpec
   let bPrev := sub.getD (sub.length - 2) defaultBlockSpec
   let gL := geoms.getD 0 (0, 0, 0, 0, 0, 0)
   let gR := geoms.getD (geoms.length - 1) (0, 0, 0, 0, 0, 0)
   let ci := cosRangeMin_ddeg gL.1 gL.2.1 phi
   let cj := cosRangeMin_ddeg gR.1 gR.2.1 phi
   let midSum : Int :=
     let midPairs := (sub.drop 1).dropLast.zip ((geoms.drop 1).dropLast)
     midPairs.foldl (fun acc (bm, gm) =>
       acc + (bm.dMin : Int) * cosRangeMin_ddeg gm.1 gm.2.1 phi) 0
   let eL := if bL.tL || bL.isAnc then cosRangeMin_ddeg gL.2.2.1 gL.2.2.2.1 phi else ci
   let eR := if bR.t0 || bR.isAnc then cosRangeMin_ddeg gR.2.2.2.2.1 gR.2.2.2.2.2 phi else cj
   let aiTriLo : Int := if bL.tL || bL.isAnc || bL.isM1 then gL.1 else gL.1 + 600
   let bjTriHi : Int := if bR.t0 || bR.isAnc || bR.isM1 then gR.2.1 else gR.2.1 - 600
   let cLq := cosRangeMin_ddeg (aiTriLo - 600) (gL.2.1 - 600) phi
   let cRq := cosRangeMin_ddeg (gR.1 + 600) (bjTriHi + 600) phi
   let Lq0 := cosRangeMin_ddeg (gL.2.2.1 - 600) (gL.2.2.2.1 - 600) phi
   let Rq0 := cosRangeMin_ddeg (gR.2.2.2.2.1 + 600) (gR.2.2.2.2.2 + 600) phi
   checkOptPhiThresh sub.length bL bR bNext bPrev ci cj eL eR cLq cRq Lq0 Rq0 midSum)

/-- Recursive continuum box-subdivision verifier for a single sub-slice `(sub, subBox)`. -/
def checkPairCert (sub : List GeomBlockSpec) (subBox : List (Int × Int)) : PairCert → Bool
  | .triK2 =>
    if (sub.length != 2) || (subBox.length != 2) then false
    else
      let bL := sub.getD 0 defaultBlockSpec
      let bR := sub.getD 1 defaultBlockSpec
      let bxL := subBox.getD 0 (0, 0)
      let bxR := subBox.getD 1 (0, 0)
      let isTriJunc :=
        !bL.isM1 && !bR.isM1 &&
        ((bL.isAnc && bR.t0) || (bR.isAnc && bL.tL) || (!bL.isAnc && !bR.isAnc && bL.tL && bR.t0))
      let tLhi := if bL.isAnc then 0 else bxL.2
      let tRhi := if bR.isAnc then 0 else bxR.2
      isTriJunc && decide (tLhi ≤ 1500) && decide (tRhi ≤ 1500) && decide (max tLhi 600 - min 0 (600 - tRhi) ≤ 1800)
  | .ancM1 =>
    if (sub.length != 2) || (subBox.length != 2) then false
    else
      let bL := sub.getD 0 defaultBlockSpec
      let bR := sub.getD 1 defaultBlockSpec
      (bL.isAnc && bR.isM1) || (bL.isM1 && bR.isAnc)
  | .optPhi phi =>
    checkOptPhiLeaf sub subBox phi
  | .split idx mid left right =>
    match subBox[idx]? with
    | none => false
    | some (lo, hi) =>
      decide (lo ≤ mid) && decide (mid ≤ hi) &&
      checkPairCert sub (subBox.set idx (lo, mid)) left &&
      checkPairCert sub (subBox.set idx (mid, hi)) right

/-! ## Section 4: Continuum Box Semantics & Soundness Theorem -/

/-- Exact real-valued realization of a sub-slice `sub` by a tuple `ts : List ℝ` of effective
CW defects `T_eff(s) ∈ [teLo_s·ddeg, teHi_s·ddeg]` (with `ts[s] = 0` for virtual anchors). -/
def BoxContains (subBox : List (Int × Int)) (ts : List ℝ) : Prop :=
  subBox.length = ts.length ∧
  ∀ s (h1 : s < subBox.length) (h2 : s < ts.length),
    ((subBox[s]'h1).1 : ℝ) * ddeg ≤ ts[s]'h2 ∧ ts[s]'h2 ≤ ((subBox[s]'h1).2 : ℝ) * ddeg

/-- Real-valued virtual-junction angles `ψ_rel(s)` re-zeroed at `s = 1` (`ψ_rel(1) = 0`),
starting from `ts[1..]`. -/
noncomputable def realPsiRel : List GeomBlockSpec → List ℝ → Nat → ℝ
  | _, _, 0 => 0
  | bs, ts, s + 1 =>
    match bs[s]?, ts[s]? with
    | some b, some t =>
      if b.isAnc then realPsiRel bs ts s
      else realPsiRel bs ts s + Real.pi / 3 - t
    | _, _ => realPsiRel bs ts s

/-- Re-zeroed real edge interval `[a_s, b_s]` for local block `s ∈ [0, sub.length)`
relative to `ψ(1) = 0`. -/
noncomputable def realBlockBounds (sub : List GeomBlockSpec) (ts : List ℝ) (s : Nat) : ℝ × ℝ :=
  match s with
  | 0 =>
    let b0 := sub.getD 0 ⟨0, 0, 1, false, false, false, false, false⟩
    let t0 := ts.getD 0 0
    (-(Real.pi / 3), if b0.isAnc then -(Real.pi / 3) else t0 - Real.pi / 3)
  | s' + 1 =>
    let bs := sub.drop 1
    let ts' := ts.drop 1
    let p := realPsiRel bs ts' s'
    let b := sub.getD (s' + 1) ⟨0, 0, 1, false, false, false, false, false⟩
    let t := ts.getD (s' + 1) 0
    if b.isAnc then (p, p) else (p - t, p)

/-- Soundness of `subBlockGeom` against `realBlockBounds` for EVERY `ts` inside `subBox`! -/
theorem subBlockGeom_sound {sub : List GeomBlockSpec} {subBox : List (Int × Int)} {ts : List ℝ}
    (hlen : sub.length = subBox.length) (hmem : BoxContains subBox ts) :
    let geoms := subBlockGeom sub subBox
    geoms.length = sub.length ∧
    ∀ s (_hs : s < sub.length),
      let g := geoms.getD s (0, 0, 0, 0, 0, 0)
      let rb := realBlockBounds sub ts s
      (g.1 : ℝ) * ddeg ≤ rb.1 ∧ rb.2 ≤ (g.2.1 : ℝ) * ddeg ∧
      (g.2.2.1 : ℝ) * ddeg ≤ rb.1 ∧ rb.1 ≤ (g.2.2.2.1 : ℝ) * ddeg ∧
      (g.2.2.2.2.1 : ℝ) * ddeg ≤ rb.2 ∧ rb.2 ≤ (g.2.2.2.2.2 : ℝ) * ddeg := by
  have hpi3 : Real.pi / 3 = (600 : ℝ) * ddeg := pi_div_three_eq_ddeg
  rcases hmem with ⟨hblen, hbx⟩
  cases sub with
  | nil =>
    cases subBox with
    | nil => simp [subBlockGeom]
    | cons _ _ => simp at hlen
  | cons b0 restB =>
    cases subBox with
    | nil => simp at hlen
    | cons bx0 restBox =>
      cases ts with
      | nil => simp at hblen
      | cons t0 restT =>
        have hlen' : restB.length = restBox.length := by simpa using hlen
        have hblen' : restBox.length = restT.length := by simpa using hblen
        -- Prove inductive invariant on the tail `go`:
        have hgo : ∀ (bs : List GeomBlockSpec) (bxs : List (Int × Int)) (ts' : List ℝ)
            (pLo pHi : Int) (pR : ℝ),
            bs.length = bxs.length → bxs.length = ts'.length →
            (∀ k (hk1 : k < bxs.length) (hk2 : k < ts'.length),
              ((bxs[k]'hk1).1 : ℝ) * ddeg ≤ ts'[k]'hk2 ∧ ts'[k]'hk2 ≤ ((bxs[k]'hk1).2 : ℝ) * ddeg) →
            (pLo : ℝ) * ddeg ≤ pR → pR ≤ (pHi : ℝ) * ddeg →
            let res := subBlockGeom.go bs bxs pLo pHi
            res.length = bs.length ∧
            ∀ k (hk : k < bs.length),
              let g := res.getD k (0, 0, 0, 0, 0, 0)
              let p := pR + realPsiRel bs ts' k
              let b := bs.getD k ⟨0, 0, 1, false, false, false, false, false⟩
              let t := ts'.getD k 0
              let rb := if b.isAnc then (p, p) else (p - t, p)
              (g.1 : ℝ) * ddeg ≤ rb.1 ∧ rb.2 ≤ (g.2.1 : ℝ) * ddeg ∧
              (g.2.2.1 : ℝ) * ddeg ≤ rb.1 ∧ rb.1 ≤ (g.2.2.2.1 : ℝ) * ddeg ∧
              (g.2.2.2.2.1 : ℝ) * ddeg ≤ rb.2 ∧ rb.2 ≤ (g.2.2.2.2.2 : ℝ) * ddeg := by
          intro bs
          induction bs with
          | nil =>
            intro bxs ts' pLo pHi pR hl1 hl2 _ _ _
            cases bxs with
            | nil => simp [subBlockGeom.go]
            | cons _ _ => simp at hl1
          | cons b bs' ih =>
            intro bxs ts' pLo pHi pR hl1 hl2 hbm hp1 hp2
            cases bxs with
            | nil => simp at hl1
            | cons bx bxs' =>
              cases ts' with
              | nil => simp at hl2
              | cons t ts'' =>
                have hl1' : bs'.length = bxs'.length := by simpa using hl1
                have hl2' : bxs'.length = ts''.length := by simpa using hl2
                have hbm0 := hbm 0 (by simp) (by simp)
                have hbm' : ∀ k (hk1 : k < bxs'.length) (hk2 : k < ts''.length),
                    ((bxs'[k]'hk1).1 : ℝ) * ddeg ≤ ts''[k]'hk2 ∧ ts''[k]'hk2 ≤ ((bxs'[k]'hk1).2 : ℝ) * ddeg :=
                  fun k hk1 hk2 => hbm (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)
                have hpsi_shift : ∀ k,
                    realPsiRel (b :: bs') (t :: ts'') (k + 1) =
                      (if b.isAnc then 0 else Real.pi / 3 - t) + realPsiRel bs' ts'' k := by
                  intro k
                  induction k with
                  | zero => simp [realPsiRel]
                  | succ k' ihk =>
                    conv_lhs => unfold realPsiRel
                    conv_rhs => unfold realPsiRel
                    simp only [List.getElem?_cons_succ]
                    cases hget1 : bs'[k']? with
                    | none => exact ihk
                    | some bk =>
                      cases hget2 : ts''[k']? with
                      | none => exact ihk
                      | some tk =>
                        dsimp only
                        rw [ihk]; split_ifs <;> ring
                by_cases hanc : b.isAnc = true
                · obtain ⟨hlen_rec, hrec⟩ := ih bxs' ts'' pLo pHi pR hl1' hl2' hbm' hp1 hp2
                  refine ⟨by simp [subBlockGeom.go, hanc, hlen_rec], ?_⟩
                  intro k hk
                  cases k with
                  | zero =>
                    simp only [subBlockGeom.go, hanc, ↓reduceIte, List.getD_cons_zero, realPsiRel, add_zero]
                    exact ⟨hp1, hp2, hp1, hp2, hp1, hp2⟩
                  | succ k' =>
                    have hk' : k' < bs'.length := Nat.lt_of_succ_lt_succ hk
                    have h := hrec k' hk'
                    simp only [subBlockGeom.go, hanc, ↓reduceIte, List.getD_cons_succ, hpsi_shift, zero_add]
                    exact h
                · have hancf : b.isAnc = false := Bool.eq_false_iff.mpr hanc
                  have hbm0' : (bx.1 : ℝ) * ddeg ≤ t ∧ t ≤ (bx.2 : ℝ) * ddeg := hbm0
                  have hp1' : ((pLo + 600 - bx.2 : Int) : ℝ) * ddeg ≤ pR + (Real.pi / 3 - t) := by
                    push_cast; linarith [hpi3, hbm0'.2]
                  have hp2' : pR + (Real.pi / 3 - t) ≤ ((pHi + 600 - bx.1 : Int) : ℝ) * ddeg := by
                    push_cast; linarith [hpi3, hbm0'.1]
                  obtain ⟨hlen_rec, hrec⟩ := ih bxs' ts'' (pLo + 600 - bx.2) (pHi + 600 - bx.1)
                    (pR + (Real.pi / 3 - t)) hl1' hl2' hbm' hp1' hp2'
                  refine ⟨by simp [subBlockGeom.go, hancf, hlen_rec], ?_⟩
                  intro k hk
                  cases k with
                  | zero =>
                    simp only [subBlockGeom.go, hancf, Bool.false_eq_true, ↓reduceIte,
                      List.getD_cons_zero, realPsiRel, add_zero]
                    refine ⟨by push_cast; linarith [hbm0'.2], hp2, by push_cast; linarith [hbm0'.2],
                      by push_cast; linarith [hbm0'.1], hp1, hp2⟩
                  | succ k' =>
                    have hk' : k' < bs'.length := Nat.lt_of_succ_lt_succ hk
                    have h := hrec k' hk'
                    simp only [subBlockGeom.go, hancf, Bool.false_eq_true, ↓reduceIte,
                      List.getD_cons_succ, hpsi_shift]
                    simpa [add_assoc] using h
        have hbm' : ∀ k (hk1 : k < restBox.length) (hk2 : k < restT.length),
            ((restBox[k]'hk1).1 : ℝ) * ddeg ≤ restT[k]'hk2 ∧ restT[k]'hk2 ≤ ((restBox[k]'hk1).2 : ℝ) * ddeg :=
          fun k hk1 hk2 => hbx (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)
        obtain ⟨hlen_go, hgo_spec⟩ := hgo restB restBox restT 0 0 0 hlen' hblen' hbm'
          (by simp) (by simp)
        refine ⟨by simp [subBlockGeom, hlen_go], ?_⟩
        intro s hs
        cases s with
        | zero =>
          have h0 : (bx0.1 : ℝ) * ddeg ≤ t0 ∧ t0 ≤ (bx0.2 : ℝ) * ddeg := hbx 0 (by simp) (by simp)
          simp only [subBlockGeom, realBlockBounds, List.getD_cons_zero]
          by_cases hanc0 : b0.isAnc = true
          · simp only [hanc0, ↓reduceIte]
            refine ⟨by push_cast; linarith [hpi3], by push_cast; linarith [hpi3], by push_cast; linarith [hpi3],
              by push_cast; linarith [hpi3], by push_cast; linarith [hpi3], by push_cast; linarith [hpi3]⟩
          · have hanc0f : b0.isAnc = false := Bool.eq_false_iff.mpr hanc0
            simp only [hanc0f, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by push_cast; linarith [hpi3], by push_cast; linarith [hpi3, h0.2], by push_cast; linarith [hpi3],
              by push_cast; linarith [hpi3], by push_cast; linarith [hpi3, h0.1], by push_cast; linarith [hpi3, h0.2]⟩
        | succ s' =>
          have hs' : s' < restB.length := Nat.lt_of_succ_lt_succ hs
          have h := hgo_spec s' hs'
          simpa [subBlockGeom, realBlockBounds, List.getD_cons_succ] using h

/-- Exact real-valued chord-separation predicate certified by `checkPairCert` for a realized
tuple `ts` of effective turns on sub-slice `sub` (`sub.length ≥ 2`):
either `triK2` holds, `ancM1` holds, or there exists `phi : ℝ` such that EVERY edge interval
`[a_s, b_s]` lies within `π/2` of `phi` AND the real projection lower bound strictly exceeds `1`! -/
def RealPairCertified (sub : List GeomBlockSpec) (ts : List ℝ) : Prop :=
  sub.length ≥ 2 ∧ sub.length = ts.length ∧
  ( (sub.length = 2 ∧
     let bL := sub.getD 0 defaultBlockSpec
     let bR := sub.getD 1 defaultBlockSpec
     let tL := if bL.isAnc then 0 else ts.getD 0 0
     let tR := if bR.isAnc then 0 else ts.getD 1 0
     !bL.isM1 ∧ !bR.isM1 ∧
     ((bL.isAnc ∧ bR.t0) ∨ (bR.isAnc ∧ bL.tL) ∨ (!bL.isAnc ∧ !bR.isAnc ∧ bL.tL ∧ bR.t0)) ∧
     tL ≤ 5 * Real.pi / 6 ∧ tR ≤ 5 * Real.pi / 6 ∧
     max tL (Real.pi / 3) - min 0 (Real.pi / 3 - tR) ≤ Real.pi)
  ∨ (sub.length = 2 ∧
     let bL := sub.getD 0 defaultBlockSpec
     let bR := sub.getD 1 defaultBlockSpec
     (bL.isAnc ∧ bR.isM1) ∨ (bL.isM1 ∧ bR.isAnc))
  ∨ (∃ (phi : ℝ) (cDev : List ℝ) (eL eR cLq cRq Lq0 Rq0 : ℝ),
      cDev.length = sub.length ∧
      -- Cone containment `|θ - phi| ≤ π/2` and `cDev[s] ≤ cos(θ - phi)` for every `θ ∈ [a_s, b_s]`:
      (∀ s (_hs : s < sub.length),
        let rb := realBlockBounds sub ts s;
        -(Real.pi / 2) ≤ rb.1 - phi ∧ rb.2 - phi ≤ Real.pi / 2 ∧
        (∀ θ : ℝ, rb.1 ≤ θ → θ ≤ rb.2 → cDev.getD s 0 ≤ Real.cos (θ - phi))) ∧
      -- Endpoint projection bounds:
      (let bL := sub.getD 0 defaultBlockSpec;
       let rbL := realBlockBounds sub ts 0;
       (bL.tL = true ∨ bL.isAnc = true → eL ≤ Real.cos (rbL.1 - phi) ∧ Lq0 ≤ Real.cos (rbL.1 - Real.pi / 3 - phi)) ∧
       (∀ θ, rbL.1 ≤ θ → θ ≤ rbL.2 → eL ≤ Real.cos (θ - phi) ∨ (bL.tL = true ∨ bL.isAnc = true)) ∧
       (∀ θ, (if bL.tL || bL.isAnc || bL.isM1 then rbL.1 else rbL.1 + Real.pi / 3) ≤ θ →
         θ ≤ rbL.2 → cLq ≤ Real.cos (θ - Real.pi / 3 - phi))) ∧
      (let bR := sub.getD (sub.length - 1) defaultBlockSpec;
       let rbR := realBlockBounds sub ts (sub.length - 1);
       (bR.t0 = true ∨ bR.isAnc = true → eR ≤ Real.cos (rbR.2 - phi) ∧ Rq0 ≤ Real.cos (rbR.2 + Real.pi / 3 - phi)) ∧
       (∀ θ, rbR.1 ≤ θ → θ ≤ rbR.2 → eR ≤ Real.cos (θ - phi) ∨ (bR.t0 = true ∨ bR.isAnc = true)) ∧
       (∀ θ, rbR.1 ≤ θ →
         θ ≤ (if bR.t0 || bR.isAnc || bR.isM1 then rbR.2 else rbR.2 - Real.pi / 3) →
         cRq ≤ Real.cos (θ + Real.pi / 3 - phi))) ∧
      -- Exact threshold inequality `1 < ...` matching every case of `checkOptPhiLeaf`:
      (let bL := sub.getD 0 defaultBlockSpec
       let bR := sub.getD (sub.length - 1) defaultBlockSpec
       let ci := cDev.getD 0 0
       let cj := cDev.getD (sub.length - 1) 0
       let midSum : ℝ :=
         ∑ s ∈ Finset.Ioo 0 (sub.length - 1),
           ((sub.getD s defaultBlockSpec).dMin : ℝ) * cDev.getD s 0
       let L_p1 := eL
       let L_p2 := eL + ci
       let L_q1 := eL + cLq
       let L_t  := eL + 2 * cLq
       let R_p1 := eR
       let R_p2 := eR + cj
       let R_q1 := eR + cRq
       let R_t  := eR + 2 * cRq
       if sub.length = 2 then
         if !bL.isM1 ∧ !bR.isM1 then
           (¬bL.isAnc → 1 < L_p2 + R_p1 ∧ 1 < L_q1 + R_p1 ∧ (bL.hasT → 1 < L_t + R_p1)) ∧
           (¬bR.isAnc → 1 < L_p1 + R_p2 ∧ 1 < L_p1 + R_q1 ∧ (bR.hasT → 1 < L_p1 + R_t)) ∧
           (¬bL.isAnc → ¬bR.isAnc →
             1 < min L_p2 (min L_q1 (if bL.hasT then L_t else L_q1)) +
                 min R_p2 (min R_q1 (if bR.hasT then R_t else R_q1))) ∧
           ((bL.tL ∨ bL.isAnc) → ¬bR.isAnc →
             1 < Lq0 + min R_p2 (min R_q1 (if bR.hasT then R_t else R_q1))) ∧
           (¬bL.isAnc → (bR.t0 ∨ bR.isAnc) →
             1 < min L_p2 (min L_q1 (if bL.hasT then L_t else L_q1)) + Rq0)
         else if !bL.isM1 ∧ bR.isM1 then
           (¬bL.isAnc → 1 < min L_p2 (min L_q1 (if bL.hasT then L_t else L_q1)) + cj)
         else if bL.isM1 ∧ !bR.isM1 then
           (¬bR.isAnc → 1 < ci + min R_p2 (min R_q1 (if bR.hasT then R_t else R_q1)))
         else
           1 < ci + cj
       else if sub.length = 3 ∧ (sub.getD 1 defaultBlockSpec).isM1 = true then
         let Ld := if bL.isAnc then L_p1 else min L_p1 (min L_q1 (if bL.hasT then L_t else L_q1))
         let Rd := if bR.isAnc then R_p1 else min R_p1 (min R_q1 (if bR.hasT then R_t else R_q1))
         1 < Ld + midSum + Rd ∧
         ((bL.tL ∨ bL.isAnc) → 1 < Lq0 + midSum + Rd) ∧
         ((bR.t0 ∨ bR.isAnc) → 1 < Ld + midSum + Rq0)
       else
         let bNext := sub.getD 1 defaultBlockSpec
         let bPrev := sub.getD (sub.length - 2) defaultBlockSpec
         let L_base := if bL.isM1 ∨ bL.isAnc then L_p1 else min L_p1 (min L_q1 (if bL.hasT then L_t else L_q1))
         let L_use := if (bL.isAnc ∧ !bL.tL) ∨ (!bL.isAnc ∧ bL.tL ∧ !bNext.t0) then min L_base Lq0 else L_base
         let R_base := if bR.isM1 ∨ bR.isAnc then R_p1 else min R_p1 (min R_q1 (if bR.hasT then R_t else R_q1))
         let R_use := if (bR.isAnc ∧ !bR.t0) ∨ (!bR.isAnc ∧ bR.t0 ∧ !bPrev.tL) then min R_base Rq0 else R_base
         1 < L_use + midSum + R_use)))

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private lemma foldl_midSum_eq_finset {sub : List GeomBlockSpec}
    {geoms : List (Int × Int × Int × Int × Int × Int)} {phi : Int}
    (hlen : geoms.length = sub.length) (h2 : 2 ≤ sub.length) :
    let midPairs := (sub.drop 1).dropLast.zip ((geoms.drop 1).dropLast)
    (((midPairs.foldl (fun acc (bm, gm) =>
        acc + (bm.dMin : Int) * cosRangeMin_ddeg gm.1 gm.2.1 phi) 0 : Int) : ℝ) / (ivS : ℝ)) =
      ∑ s ∈ Finset.Ioo 0 (sub.length - 1),
        ((sub.getD s ⟨0, 0, 1, false, false, false, false, false⟩).dMin : ℝ) *
          ((cosRangeMin_ddeg (geoms.getD s (0, 0, 0, 0, 0, 0)).1
                             (geoms.getD s (0, 0, 0, 0, 0, 0)).2.1 phi : ℝ) / (ivS : ℝ)) := by
  have hfold_gen : ∀ (l : List (GeomBlockSpec × (Int × Int × Int × Int × Int × Int))) (init : Int),
      (((l.foldl (fun acc (bm, gm) => acc + (bm.dMin : Int) * cosRangeMin_ddeg gm.1 gm.2.1 phi) init : Int) : ℝ) / (ivS : ℝ)) =
      ((init : ℝ) / (ivS : ℝ)) +
        ∑ idx ∈ Finset.range l.length,
          (((l.getD idx (⟨0, 0, 1, false, false, false, false, false⟩, (0, 0, 0, 0, 0, 0))).1.dMin : ℝ) *
            ((cosRangeMin_ddeg
                (l.getD idx (⟨0, 0, 1, false, false, false, false, false⟩, (0, 0, 0, 0, 0, 0))).2.1
                (l.getD idx (⟨0, 0, 1, false, false, false, false, false⟩, (0, 0, 0, 0, 0, 0))).2.2.1 phi : ℝ) / (ivS : ℝ))) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        add_div, mul_div_assoc]
      ring
  set midPairs := (sub.drop 1).dropLast.zip ((geoms.drop 1).dropLast)
  dsimp only
  rw [hfold_gen midPairs 0, Int.cast_zero, zero_div, zero_add]
  have hmlen : midPairs.length = sub.length - 2 := by
    simp only [midPairs, List.length_zip, List.length_dropLast, List.length_drop, hlen, min_self]
    omega
  rw [hmlen]
  have hbij : Finset.Ioo 0 (sub.length - 1) = (Finset.range (sub.length - 2)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2'⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  have hlt : idx < sub.length - 2 := Finset.mem_range.mp hidx
  have h1 : idx < (sub.drop 1).dropLast.length := by simp; omega
  have h2' : idx < (geoms.drop 1).dropLast.length := by simp [hlen]; omega
  have hpair : midPairs.getD idx (⟨0, 0, 1, false, false, false, false, false⟩, (0, 0, 0, 0, 0, 0)) =
      (sub.getD (idx + 1) ⟨0, 0, 1, false, false, false, false, false⟩,
       geoms.getD (idx + 1) (0, 0, 0, 0, 0, 0)) := by
    have hltp : idx < midPairs.length := by rw [hmlen]; exact hlt
    rw [list_getD_eq_getElem _ _ _ hltp, list_getD_eq_getElem _ _ _ (by omega : idx + 1 < sub.length),
      list_getD_eq_getElem _ _ _ (by omega : idx + 1 < geoms.length)]
    simp only [midPairs, List.getElem_zip, List.getElem_dropLast, List.getElem_drop]
    congr 1 <;> congr 1 <;> omega
  rw [hpair]

/-- Standalone pure-`Int` soundness of `checkOptPhiThresh` (zero list/geometry overhead!). -/
private theorem checkOptPhiThresh_sound {len : Nat} {bL bR bNext bPrev : GeomBlockSpec}
    {ciI cjI eLI eRI cLqI cRqI Lq0I Rq0I midSumI : Int}
    (hth : checkOptPhiThresh len bL bR bNext bPrev ciI cjI eLI eRI cLqI cRqI Lq0I Rq0I midSumI = true) :
    let ci : ℝ := (ciI : ℝ) / (ivS : ℝ)
    let cj : ℝ := (cjI : ℝ) / (ivS : ℝ)
    let eL : ℝ := (eLI : ℝ) / (ivS : ℝ)
    let eR : ℝ := (eRI : ℝ) / (ivS : ℝ)
    let cLq : ℝ := (cLqI : ℝ) / (ivS : ℝ)
    let cRq : ℝ := (cRqI : ℝ) / (ivS : ℝ)
    let Lq0 : ℝ := (Lq0I : ℝ) / (ivS : ℝ)
    let Rq0 : ℝ := (Rq0I : ℝ) / (ivS : ℝ)
    let midSum : ℝ := (midSumI : ℝ) / (ivS : ℝ)
    let L_p1 := eL
    let L_p2 := eL + ci
    let L_q1 := eL + cLq
    let L_t  := eL + 2 * cLq
    let R_p1 := eR
    let R_p2 := eR + cj
    let R_q1 := eR + cRq
    let R_t  := eR + 2 * cRq
    if len = 2 then
      if !bL.isM1 ∧ !bR.isM1 then
        (¬bL.isAnc → 1 < L_p2 + R_p1 ∧ 1 < L_q1 + R_p1 ∧ (bL.hasT → 1 < L_t + R_p1)) ∧
        (¬bR.isAnc → 1 < L_p1 + R_p2 ∧ 1 < L_p1 + R_q1 ∧ (bR.hasT → 1 < L_p1 + R_t)) ∧
        (¬bL.isAnc → ¬bR.isAnc →
          1 < min L_p2 (min L_q1 (if bL.hasT then L_t else L_q1)) +
              min R_p2 (min R_q1 (if bR.hasT then R_t else R_q1))) ∧
        ((bL.tL ∨ bL.isAnc) → ¬bR.isAnc →
          1 < Lq0 + min R_p2 (min R_q1 (if bR.hasT then R_t else R_q1))) ∧
        (¬bL.isAnc → (bR.t0 ∨ bR.isAnc) →
          1 < min L_p2 (min L_q1 (if bL.hasT then L_t else L_q1)) + Rq0)
      else if !bL.isM1 ∧ bR.isM1 then
        (¬bL.isAnc → 1 < min L_p2 (min L_q1 (if bL.hasT then L_t else L_q1)) + cj)
      else if bL.isM1 ∧ !bR.isM1 then
        (¬bR.isAnc → 1 < ci + min R_p2 (min R_q1 (if bR.hasT then R_t else R_q1)))
      else
        1 < ci + cj
    else if len = 3 ∧ bNext.isM1 = true then
      let Ld := if bL.isAnc then L_p1 else min L_p1 (min L_q1 (if bL.hasT then L_t else L_q1))
      let Rd := if bR.isAnc then R_p1 else min R_p1 (min R_q1 (if bR.hasT then R_t else R_q1))
      1 < Ld + midSum + Rd ∧
      ((bL.tL ∨ bL.isAnc) → 1 < Lq0 + midSum + Rd) ∧
      ((bR.t0 ∨ bR.isAnc) → 1 < Ld + midSum + Rq0)
    else
      let L_base := if bL.isM1 ∨ bL.isAnc then L_p1 else min L_p1 (min L_q1 (if bL.hasT then L_t else L_q1))
      let L_use := if (bL.isAnc ∧ !bL.tL) ∨ (!bL.isAnc ∧ bL.tL ∧ !bNext.t0) then min L_base Lq0 else L_base
      let R_base := if bR.isM1 ∨ bR.isAnc then R_p1 else min R_p1 (min R_q1 (if bR.hasT then R_t else R_q1))
      let R_use := if (bR.isAnc ∧ !bR.t0) ∨ (!bR.isAnc ∧ bR.t0 ∧ !bPrev.tL) then min R_base Rq0 else R_base
      1 < L_use + midSum + R_use := by
  have hS := ivS_pos
  have hgt_div : ∀ a : Int, ivS < a → (1 : ℝ) < (a : ℝ) / (ivS : ℝ) := by
    intro a ha; rw [one_lt_div hS]; exact_mod_cast ha
  have hmin_div : ∀ a b : Int, ((min a b : Int) : ℝ) / (ivS : ℝ) = min ((a : ℝ) / (ivS : ℝ)) ((b : ℝ) / (ivS : ℝ)) := by
    intro a b; rw [Int.cast_min, min_div_div_right (le_of_lt hS)]
  have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (ivS : ℝ) = (a : ℝ) / (ivS : ℝ) + (b : ℝ) / (ivS : ℝ) := by
    intro a b; rw [Int.cast_add, add_div]
  have h2mul_div : ∀ a : Int, ((2 * a : Int) : ℝ) / (ivS : ℝ) = 2 * ((a : ℝ) / (ivS : ℝ)) := by
    intro a; push_cast; ring
  have hmin_hasT : ∀ (ht : Bool) (a b c : Int),
      min a (min b (if ht then c else 99000000)) ≤ min a (min b (if ht then c else b)) := by
    intro ht a b c; cases ht <;> simp
  unfold checkOptPhiThresh at hth
  dsimp only at hth ⊢
  by_cases hadj : len = 2
  · have hadjB : (len == 2) = true := beq_iff_eq.mpr hadj
    rw [hadjB] at hth
    simp only [hadj, ↓reduceIte] at hth ⊢
    cases hmL : bL.isM1 <;> cases hmR : bR.isM1
    · simp only [hmL, hmR, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hth ⊢
      obtain ⟨hv1, hv2345⟩ := lt_min_iff.mp hth
      obtain ⟨hv2, hv345⟩ := lt_min_iff.mp hv2345
      obtain ⟨hv3, hv45⟩ := lt_min_iff.mp hv345
      obtain ⟨hv4, hv5⟩ := lt_min_iff.mp hv45
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hna
        have haf : bL.isAnc = false := Bool.eq_false_iff.mpr hna
        simp only [haf, Bool.false_eq_true, ↓reduceIte] at hv1
        refine ⟨?_, ?_, ?_⟩
        · have : ivS < eLI + ciI + eRI := lt_of_lt_of_le hv1 (add_le_add (min_le_left _ _) le_rfl)
          have h := hgt_div _ this; push_cast at h; linarith
        · have : ivS < eLI + cLqI + eRI :=
            lt_of_lt_of_le hv1 (add_le_add (le_trans (min_le_right _ _) (min_le_left _ _)) le_rfl)
          have h := hgt_div _ this; push_cast at h; linarith
        · intro ht; simp only [ht, ↓reduceIte] at hv1
          have : ivS < eLI + 2 * cLqI + eRI :=
            lt_of_lt_of_le hv1 (add_le_add (le_trans (min_le_right _ _) (min_le_right _ _)) le_rfl)
          have h := hgt_div _ this; push_cast at h; linarith
      · intro hna
        have haf : bR.isAnc = false := Bool.eq_false_iff.mpr hna
        simp only [haf, Bool.false_eq_true, ↓reduceIte] at hv2
        refine ⟨?_, ?_, ?_⟩
        · have : ivS < eLI + (eRI + cjI) := lt_of_lt_of_le hv2 (add_le_add le_rfl (min_le_left _ _))
          have h := hgt_div _ this; push_cast at h; linarith
        · have : ivS < eLI + (eRI + cRqI) :=
            lt_of_lt_of_le hv2 (add_le_add le_rfl (le_trans (min_le_right _ _) (min_le_left _ _)))
          have h := hgt_div _ this; push_cast at h; linarith
        · intro ht; simp only [ht, ↓reduceIte] at hv2
          have : ivS < eLI + (eRI + 2 * cRqI) :=
            lt_of_lt_of_le hv2 (add_le_add le_rfl (le_trans (min_le_right _ _) (min_le_right _ _)))
          have h := hgt_div _ this; push_cast at h; linarith
      · intro hnaL hnaR
        have hafL : bL.isAnc = false := Bool.eq_false_iff.mpr hnaL
        have hafR : bR.isAnc = false := Bool.eq_false_iff.mpr hnaR
        simp only [hafL, hafR, Bool.false_eq_true, ↓reduceIte] at hv3
        have hI : ivS < min (eLI + ciI) (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else eLI + cLqI)) +
                        min (eRI + cjI) (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else eRI + cRqI)) :=
          lt_of_lt_of_le hv3 (add_le_add (hmin_hasT bL.hasT _ _ _) (hmin_hasT bR.hasT _ _ _))
        have h := hgt_div _ hI
        cases htL : bL.hasT <;> cases htR : bR.hasT <;>
          simp only [htL, htR, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
      · intro htrL hnaR
        have hbo : (bL.tL || bL.isAnc) = true := by rcases htrL with h | h <;> simp [h]
        have hafR : bR.isAnc = false := Bool.eq_false_iff.mpr hnaR
        simp only [hbo, hafR, Bool.false_eq_true, ↓reduceIte] at hv4
        have hI : ivS < Lq0I + min (eRI + cjI) (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else eRI + cRqI)) :=
          lt_of_lt_of_le hv4 (add_le_add le_rfl (hmin_hasT bR.hasT _ _ _))
        have h := hgt_div _ hI
        cases htR : bR.hasT <;> simp only [htR, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
      · intro hnaL htrR
        have hafL : bL.isAnc = false := Bool.eq_false_iff.mpr hnaL
        have hbo : (bR.t0 || bR.isAnc) = true := by rcases htrR with h | h <;> simp [h]
        simp only [hafL, hbo, Bool.false_eq_true, ↓reduceIte] at hv5
        have hI : ivS < min (eLI + ciI) (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else eLI + cLqI)) + Rq0I :=
          lt_of_lt_of_le hv5 (add_le_add (hmin_hasT bL.hasT _ _ _) le_rfl)
        have h := hgt_div _ hI
        cases htL : bL.hasT <;> simp only [htL, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
    · simp only [hmL, hmR, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte] at hth ⊢
      intro hnaL
      have hafL : bL.isAnc = false := Bool.eq_false_iff.mpr hnaL
      simp only [hafL, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hth
      have hI : ivS < min (eLI + ciI) (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else eLI + cLqI)) + cjI :=
        lt_of_lt_of_le hth (add_le_add (hmin_hasT bL.hasT _ _ _) le_rfl)
      have h := hgt_div _ hI
      cases htL : bL.hasT <;> simp only [htL, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
    · simp only [hmL, hmR, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte] at hth ⊢
      intro hnaR
      have hafR : bR.isAnc = false := Bool.eq_false_iff.mpr hnaR
      simp only [hafR, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hth
      have hI : ivS < ciI + min (eRI + cjI) (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else eRI + cRqI)) :=
        lt_of_lt_of_le hth (add_le_add le_rfl (hmin_hasT bR.hasT _ _ _))
      have h := hgt_div _ hI
      cases htR : bR.hasT <;> simp only [htR, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
    · simp only [hmL, hmR, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hth ⊢
      have h := hgt_div _ hth; rw [hadd_div] at h; exact h
  · have hadjB : (len == 2) = false := beq_false_of_ne hadj
    simp only [hadj, hadjB, Bool.false_eq_true, ↓reduceIte] at hth ⊢
    by_cases hm1mid : len = 3 ∧ bNext.isM1 = true
    · have hm1B : (len == 3 && bNext.isM1) = true := by simp [hm1mid.1, hm1mid.2]
      rw [hm1B] at hth
      simp only [hm1mid, ↓reduceIte, decide_eq_true_eq] at hth ⊢
      have hLd_le : (if bL.isAnc then eLI else min eLI (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else 99000000))) ≤
          (if bL.isAnc then eLI else min eLI (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else eLI + cLqI))) := by
        cases bL.isAnc
        · simpa using hmin_hasT bL.hasT eLI (eLI + cLqI) (eLI + 2 * cLqI)
        · simp
      have hRd_le : (if bR.isAnc then eRI else min eRI (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else 99000000))) ≤
          (if bR.isAnc then eRI else min eRI (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else eRI + cRqI))) := by
        cases bR.isAnc
        · simpa using hmin_hasT bR.hasT eRI (eRI + cRqI) (eRI + 2 * cRqI)
        · simp
      obtain ⟨h01, h023⟩ := lt_min_iff.mp hth
      obtain ⟨h02, h03⟩ := lt_min_iff.mp h023
      refine ⟨?_, ?_, ?_⟩
      · have hI := lt_of_lt_of_le h01 (add_le_add (add_le_add hLd_le le_rfl) hRd_le)
        have h := hgt_div _ hI
        cases haL : bL.isAnc <;> cases haR : bR.isAnc <;> cases htL : bL.hasT <;> cases htR : bR.hasT <;>
          simp only [haL, haR, htL, htR, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
      · intro htrL
        have hbo : (bL.tL || bL.isAnc) = true := by rcases htrL with h | h <;> simp [h]
        simp only [hbo, ↓reduceIte] at h02
        have hI := lt_of_lt_of_le h02 (add_le_add le_rfl hRd_le)
        have h := hgt_div _ hI
        cases haR : bR.isAnc <;> cases htR : bR.hasT <;>
          simp only [haR, htR, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
      · intro htrR
        have hbo : (bR.t0 || bR.isAnc) = true := by rcases htrR with h | h <;> simp [h]
        simp only [hbo, ↓reduceIte] at h03
        have hI := lt_of_lt_of_le h03 (add_le_add (add_le_add hLd_le le_rfl) le_rfl)
        have h := hgt_div _ hI
        cases haL : bL.isAnc <;> cases htL : bL.hasT <;>
          simp only [haL, htL, Bool.false_eq_true, ↓reduceIte, hadd_div, hmin_div, h2mul_div] at h ⊢ <;> exact h
    · have hm1B : (len == 3 && bNext.isM1) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h3 : len = 3
        · right; exact Bool.eq_false_iff.mpr (fun hm => hm1mid ⟨h3, hm⟩)
        · left; exact beq_false_of_ne h3
      simp only [hm1mid, hm1B, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hth ⊢
      set LbChk : Int := if bL.isM1 || bL.isAnc then eLI else min eLI (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else 99000000))
      set LbReal : ℝ := if bL.isM1 ∨ bL.isAnc then (eLI : ℝ) / (ivS : ℝ) else
        min ((eLI : ℝ) / (ivS : ℝ)) (min ((eLI : ℝ) / (ivS : ℝ) + (cLqI : ℝ) / (ivS : ℝ))
          (if bL.hasT then (eLI : ℝ) / (ivS : ℝ) + 2 * ((cLqI : ℝ) / (ivS : ℝ)) else (eLI : ℝ) / (ivS : ℝ) + (cLqI : ℝ) / (ivS : ℝ)))
      have hLb_le : (LbChk : ℝ) / (ivS : ℝ) ≤ LbReal := by
        dsimp only [LbChk, LbReal]
        by_cases hma : (bL.isM1 || bL.isAnc) = true
        · have hmaP : bL.isM1 = true ∨ bL.isAnc = true := Bool.or_eq_true_iff.mp hma
          simp [hma, hmaP]
        · have hmaf : (bL.isM1 || bL.isAnc) = false := Bool.eq_false_iff.mpr hma
          have hmaP : ¬(bL.isM1 = true ∨ bL.isAnc = true) := fun h => hma (Bool.or_eq_true_iff.mpr h)
          simp only [hmaf, hmaP, Bool.false_eq_true, ↓reduceIte]
          have h1 := hmin_hasT bL.hasT eLI (eLI + cLqI) (eLI + 2 * cLqI)
          have h2 : ((min eLI (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else 99000000)) : Int) : ℝ) / (ivS : ℝ) ≤
              ((min eLI (min (eLI + cLqI) (if bL.hasT then eLI + 2 * cLqI else eLI + cLqI)) : Int) : ℝ) / (ivS : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hS)
          cases ht : bL.hasT <;> simp only [ht, Bool.false_eq_true, ↓reduceIte, hmin_div, hadd_div, h2mul_div] at h2 ⊢ <;> exact h2
      set LuChk : Int := if (bL.isAnc && !bL.tL) || (!bL.isAnc && bL.tL && !bNext.t0) then min LbChk (if bL.tL || bL.isAnc then Lq0I else 99000000) else LbChk
      set LuReal : ℝ := if (bL.isAnc ∧ !bL.tL) ∨ (!bL.isAnc ∧ bL.tL ∧ !bNext.t0) then min LbReal ((Lq0I : ℝ) / (ivS : ℝ)) else LbReal
      have hLu_le : (LuChk : ℝ) / (ivS : ℝ) ≤ LuReal := by
        dsimp only [LuChk, LuReal]
        by_cases hfl : ((bL.isAnc && !bL.tL) || (!bL.isAnc && bL.tL && !bNext.t0)) = true
        · have hflP : (bL.isAnc = true ∧ (!bL.tL) = true) ∨ ((!bL.isAnc) = true ∧ bL.tL = true ∧ (!bNext.t0) = true) := by
            have h1 := hfl; simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
            rcases h1 with ⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hc⟩
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨ha, hb, hc⟩
          have hta : (bL.tL || bL.isAnc) = true := by
            rcases hflP with ⟨h1, _⟩ | ⟨_, h2, _⟩
            · simp [h1]
            · simp [h2]
          simp only [hfl, hflP, hta, ↓reduceIte, hmin_div]
          exact min_le_min hLb_le le_rfl
        · have hflf : ((bL.isAnc && !bL.tL) || (!bL.isAnc && bL.tL && !bNext.t0)) = false := Bool.eq_false_iff.mpr hfl
          have hflP : ¬((bL.isAnc = true ∧ (!bL.tL) = true) ∨ ((!bL.isAnc) = true ∧ bL.tL = true ∧ (!bNext.t0) = true)) := by
            intro h; apply hfl
            simp only [Bool.or_eq_true, Bool.and_eq_true]
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨⟨ha, hb⟩, hc⟩
          simp only [hflf, hflP, Bool.false_eq_true, ↓reduceIte]
          exact hLb_le
      set RbChk : Int := if bR.isM1 || bR.isAnc then eRI else min eRI (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else 99000000))
      set RbReal : ℝ := if bR.isM1 ∨ bR.isAnc then (eRI : ℝ) / (ivS : ℝ) else
        min ((eRI : ℝ) / (ivS : ℝ)) (min ((eRI : ℝ) / (ivS : ℝ) + (cRqI : ℝ) / (ivS : ℝ))
          (if bR.hasT then (eRI : ℝ) / (ivS : ℝ) + 2 * ((cRqI : ℝ) / (ivS : ℝ)) else (eRI : ℝ) / (ivS : ℝ) + (cRqI : ℝ) / (ivS : ℝ)))
      have hRb_le : (RbChk : ℝ) / (ivS : ℝ) ≤ RbReal := by
        dsimp only [RbChk, RbReal]
        by_cases hma : (bR.isM1 || bR.isAnc) = true
        · have hmaP : bR.isM1 = true ∨ bR.isAnc = true := Bool.or_eq_true_iff.mp hma
          simp [hma, hmaP]
        · have hmaf : (bR.isM1 || bR.isAnc) = false := Bool.eq_false_iff.mpr hma
          have hmaP : ¬(bR.isM1 = true ∨ bR.isAnc = true) := fun h => hma (Bool.or_eq_true_iff.mpr h)
          simp only [hmaf, hmaP, Bool.false_eq_true, ↓reduceIte]
          have h1 := hmin_hasT bR.hasT eRI (eRI + cRqI) (eRI + 2 * cRqI)
          have h2 : ((min eRI (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else 99000000)) : Int) : ℝ) / (ivS : ℝ) ≤
              ((min eRI (min (eRI + cRqI) (if bR.hasT then eRI + 2 * cRqI else eRI + cRqI)) : Int) : ℝ) / (ivS : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hS)
          cases ht : bR.hasT <;> simp only [ht, Bool.false_eq_true, ↓reduceIte, hmin_div, hadd_div, h2mul_div] at h2 ⊢ <;> exact h2
      set RuChk : Int := if (bR.isAnc && !bR.t0) || (!bR.isAnc && bR.t0 && !bPrev.tL) then min RbChk (if bR.t0 || bR.isAnc then Rq0I else 99000000) else RbChk
      set RuReal : ℝ := if (bR.isAnc ∧ !bR.t0) ∨ (!bR.isAnc ∧ bR.t0 ∧ !bPrev.tL) then min RbReal ((Rq0I : ℝ) / (ivS : ℝ)) else RbReal
      have hRu_le : (RuChk : ℝ) / (ivS : ℝ) ≤ RuReal := by
        dsimp only [RuChk, RuReal]
        by_cases hfl : ((bR.isAnc && !bR.t0) || (!bR.isAnc && bR.t0 && !bPrev.tL)) = true
        · have hflP : (bR.isAnc = true ∧ (!bR.t0) = true) ∨ ((!bR.isAnc) = true ∧ bR.t0 = true ∧ (!bPrev.tL) = true) := by
            have h1 := hfl; simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
            rcases h1 with ⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hc⟩
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨ha, hb, hc⟩
          have hta : (bR.t0 || bR.isAnc) = true := by
            rcases hflP with ⟨h1, _⟩ | ⟨_, h2, _⟩
            · simp [h1]
            · simp [h2]
          simp only [hfl, hflP, hta, ↓reduceIte, hmin_div]
          exact min_le_min hRb_le le_rfl
        · have hflf : ((bR.isAnc && !bR.t0) || (!bR.isAnc && bR.t0 && !bPrev.tL)) = false := Bool.eq_false_iff.mpr hfl
          have hflP : ¬((bR.isAnc = true ∧ (!bR.t0) = true) ∨ ((!bR.isAnc) = true ∧ bR.t0 = true ∧ (!bPrev.tL) = true)) := by
            intro h; apply hfl
            simp only [Bool.or_eq_true, Bool.and_eq_true]
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨⟨ha, hb⟩, hc⟩
          simp only [hflf, hflP, Bool.false_eq_true, ↓reduceIte]
          exact hRb_le
      have hsum_gt : (1 : ℝ) < (LuChk : ℝ) / (ivS : ℝ) + (midSumI : ℝ) / (ivS : ℝ) + (RuChk : ℝ) / (ivS : ℝ) := by
        have h := hgt_div _ hth
        rw [hadd_div, hadd_div] at h; exact h
      exact lt_of_lt_of_le hsum_gt (add_le_add (add_le_add hLu_le le_rfl) hRu_le)

/-- Soundness of the leaf checker `checkOptPhiLeaf` over EVERY real tuple `ts` in `subBox`! -/
theorem checkOptPhiLeaf_sound {sub : List GeomBlockSpec} {subBox : List (Int × Int)} {phi : Int}
    (hchk : checkOptPhiLeaf sub subBox phi = true)
    {ts : List ℝ} (hmem : BoxContains subBox ts) :
    RealPairCertified sub ts := by
  have hpi3 : Real.pi / 3 = (600 : ℝ) * ddeg := pi_div_three_eq_ddeg
  have hpi2 : Real.pi / 2 = (900 : ℝ) * ddeg := pi_div_two_eq_ddeg
  unfold checkOptPhiLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨h2, hlen⟩, _hglen0⟩, hcone_ok⟩, hthresh⟩ := hchk
  obtain ⟨hglen, hgspec⟩ := subBlockGeom_sound hlen hmem
  set geoms := subBlockGeom sub subBox
  refine ⟨h2, hlen.trans hmem.1, Or.inr (Or.inr ?_)⟩
  set cDev : List ℝ := geoms.map (fun g => (cosRangeMin_ddeg g.1 g.2.1 phi : ℝ) / (ivS : ℝ))
  set bL := sub.getD 0 defaultBlockSpec
  set bR := sub.getD (sub.length - 1) defaultBlockSpec
  set bNext := sub.getD 1 defaultBlockSpec
  set bPrev := sub.getD (sub.length - 2) defaultBlockSpec
  set gL := geoms.getD 0 (0, 0, 0, 0, 0, 0)
  set gR := geoms.getD (geoms.length - 1) (0, 0, 0, 0, 0, 0)
  set ciI := cosRangeMin_ddeg gL.1 gL.2.1 phi
  set cjI := cosRangeMin_ddeg gR.1 gR.2.1 phi
  set eLI := if bL.tL || bL.isAnc then cosRangeMin_ddeg gL.2.2.1 gL.2.2.2.1 phi else ciI
  set eRI := if bR.t0 || bR.isAnc then cosRangeMin_ddeg gR.2.2.2.2.1 gR.2.2.2.2.2 phi else cjI
  set aiTriLo := if bL.tL || bL.isAnc || bL.isM1 then gL.1 else gL.1 + 600
  set bjTriHi := if bR.t0 || bR.isAnc || bR.isM1 then gR.2.1 else gR.2.1 - 600
  set cLqI := cosRangeMin_ddeg (aiTriLo - 600) (gL.2.1 - 600) phi
  set cRqI := cosRangeMin_ddeg (gR.1 + 600) (bjTriHi + 600) phi
  set Lq0I := cosRangeMin_ddeg (gL.2.2.1 - 600) (gL.2.2.2.1 - 600) phi
  set Rq0I := cosRangeMin_ddeg (gR.2.2.2.2.1 + 600) (gR.2.2.2.2.2 + 600) phi
  refine ⟨(phi : ℝ) * ddeg, cDev, (eLI : ℝ) / (ivS : ℝ), (eRI : ℝ) / (ivS : ℝ),
    (cLqI : ℝ) / (ivS : ℝ), (cRqI : ℝ) / (ivS : ℝ),
    (Lq0I : ℝ) / (ivS : ℝ), (Rq0I : ℝ) / (ivS : ℝ),
    by simp [cDev, hglen], ?_, ?_, ?_, ?_⟩
  · -- 1. Cone containment & `cDev[s] ≤ cos (θ - phi)`:
    intro s hs
    have hgs := hgspec s hs
    have hsm : geoms.getD s (0, 0, 0, 0, 0, 0) ∈ geoms := by
      have hsl : s < geoms.length := by omega
      rw [list_getD_eq_getElem _ _ _ hsl]; exact List.getElem_mem hsl
    have hcs := List.all_eq_true.mp hcone_ok _ hsm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
    have hlo1 : -(Real.pi / 2) ≤ (realBlockBounds sub ts s).1 - (phi : ℝ) * ddeg := by
      have h1 : (-900 : ℝ) ≤ (((geoms.getD s (0, 0, 0, 0, 0, 0)).1 - phi : Int) : ℝ) := by exact_mod_cast hcs.1
      have h2' : (-900 : ℝ) * ddeg ≤ (((geoms.getD s (0, 0, 0, 0, 0, 0)).1 - phi : Int) : ℝ) * ddeg :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt ddeg_pos)
      push_cast at h2'; linarith [hgs.1]
    have hhi1 : (realBlockBounds sub ts s).2 - (phi : ℝ) * ddeg ≤ Real.pi / 2 := by
      have h1 : (((geoms.getD s (0, 0, 0, 0, 0, 0)).2.1 - phi : Int) : ℝ) ≤ 900 := by exact_mod_cast hcs.2
      have h2' : (((geoms.getD s (0, 0, 0, 0, 0, 0)).2.1 - phi : Int) : ℝ) * ddeg ≤ (900 : ℝ) * ddeg :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt ddeg_pos)
      push_cast at h2'; linarith [hgs.2.1]
    refine ⟨hlo1, hhi1, fun θ hθ1 hθ2 => ?_⟩
    have hc_eq : cDev.getD s 0 =
        (cosRangeMin_ddeg (geoms.getD s (0, 0, 0, 0, 0, 0)).1 (geoms.getD s (0, 0, 0, 0, 0, 0)).2.1 phi : ℝ) / (ivS : ℝ) := by
      have hsl : s < geoms.length := by omega
      rw [list_getD_eq_getElem _ _ _ (by simp [cDev, hsl]), List.getElem_map, ← list_getD_eq_getElem _ _ _ hsl]
    rw [hc_eq]
    exact cosRangeMin_ddeg_le (le_trans hgs.1 hθ1) (le_trans hθ2 hgs.2.1)
  · -- 2. Left endpoint bounds:
    have hg0 := hgspec 0 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro htr
      have hbo : (bL.tL || bL.isAnc) = true := by rcases htr with h | h <;> [simp [h]; simp [h]]
      have heq : eLI = cosRangeMin_ddeg gL.2.2.1 gL.2.2.2.1 phi := by simp [eLI, hbo]
      rw [heq]
      refine ⟨cosRangeMin_ddeg_le hg0.2.2.1 hg0.2.2.2.1, ?_⟩
      have h1 : ((gL.2.2.1 - 600 : Int) : ℝ) * ddeg ≤ (realBlockBounds sub ts 0).1 - Real.pi / 3 := by
        push_cast; linarith [hpi3, hg0.2.2.1]
      have h2' : (realBlockBounds sub ts 0).1 - Real.pi / 3 ≤ ((gL.2.2.2.1 - 600 : Int) : ℝ) * ddeg := by
        push_cast; linarith [hpi3, hg0.2.2.2.1]
      exact cosRangeMin_ddeg_le h1 h2'
    · intro θ hθ1 hθ2
      by_cases hbo : (bL.tL || bL.isAnc) = true
      · exact Or.inr (by simp only [Bool.or_eq_true] at hbo; exact hbo)
      · left
        have hbf : (bL.tL || bL.isAnc) = false := Bool.eq_false_iff.mpr hbo
        have heq : eLI = ciI := by simp [eLI, hbf]
        rw [heq]
        exact cosRangeMin_ddeg_le (le_trans hg0.1 hθ1) (le_trans hθ2 hg0.2.1)
    · intro θ hθ1 hθ2
      have hlo_tri : ((aiTriLo - 600 : Int) : ℝ) * ddeg ≤ θ - Real.pi / 3 := by
        dsimp only [aiTriLo]
        by_cases hfl : (bL.tL || bL.isAnc || bL.isM1) = true
        · simp only [hfl, ↓reduceIte] at hθ1 ⊢; push_cast; linarith [hpi3, hg0.1]
        · have hflf : (bL.tL || bL.isAnc || bL.isM1) = false := Bool.eq_false_iff.mpr hfl
          simp only [hflf, Bool.false_eq_true, ↓reduceIte] at hθ1 ⊢; push_cast; linarith [hpi3, hg0.1]
      have hhi_tri : θ - Real.pi / 3 ≤ ((gL.2.1 - 600 : Int) : ℝ) * ddeg := by
        push_cast; linarith [hpi3, hg0.2.1]
      exact cosRangeMin_ddeg_le hlo_tri hhi_tri
  · -- 3. Right endpoint bounds:
    have hgR := hgspec (sub.length - 1) (by omega)
    have hgR_eq : geoms.getD (sub.length - 1) (0, 0, 0, 0, 0, 0) = gR := by simp [gR, hglen]
    rw [hgR_eq] at hgR
    refine ⟨?_, ?_, ?_⟩
    · intro htr
      have hbo : (bR.t0 || bR.isAnc) = true := by rcases htr with h | h <;> [simp [h]; simp [h]]
      have heq : eRI = cosRangeMin_ddeg gR.2.2.2.2.1 gR.2.2.2.2.2 phi := by simp [eRI, hbo]
      rw [heq]
      refine ⟨cosRangeMin_ddeg_le hgR.2.2.2.2.1 hgR.2.2.2.2.2, ?_⟩
      have h1 : ((gR.2.2.2.2.1 + 600 : Int) : ℝ) * ddeg ≤ (realBlockBounds sub ts (sub.length - 1)).2 + Real.pi / 3 := by
        push_cast; linarith [hpi3, hgR.2.2.2.2.1]
      have h2' : (realBlockBounds sub ts (sub.length - 1)).2 + Real.pi / 3 ≤ ((gR.2.2.2.2.2 + 600 : Int) : ℝ) * ddeg := by
        push_cast; linarith [hpi3, hgR.2.2.2.2.2]
      exact cosRangeMin_ddeg_le h1 h2'
    · intro θ hθ1 hθ2
      by_cases hbo : (bR.t0 || bR.isAnc) = true
      · exact Or.inr (by simp only [Bool.or_eq_true] at hbo; exact hbo)
      · left
        have hbf : (bR.t0 || bR.isAnc) = false := Bool.eq_false_iff.mpr hbo
        have heq : eRI = cjI := by simp [eRI, hbf]
        rw [heq]
        exact cosRangeMin_ddeg_le (le_trans hgR.1 hθ1) (le_trans hθ2 hgR.2.1)
    · intro θ hθ1 hθ2
      have hlo_tri : ((gR.1 + 600 : Int) : ℝ) * ddeg ≤ θ + Real.pi / 3 := by
        push_cast; linarith [hpi3, hgR.1]
      have hhi_tri : θ + Real.pi / 3 ≤ ((bjTriHi + 600 : Int) : ℝ) * ddeg := by
        dsimp only [bjTriHi]
        by_cases hfl : (bR.t0 || bR.isAnc || bR.isM1) = true
        · simp only [hfl, ↓reduceIte] at hθ2 ⊢; push_cast; linarith [hpi3, hgR.2.1]
        · have hflf : (bR.t0 || bR.isAnc || bR.isM1) = false := Bool.eq_false_iff.mpr hfl
          simp only [hflf, Bool.false_eq_true, ↓reduceIte] at hθ2 ⊢; push_cast; linarith [hpi3, hgR.2.1]
      exact cosRangeMin_ddeg_le hlo_tri hhi_tri
  · -- 4. Threshold inequalities via standalone `checkOptPhiThresh_sound`:
    have hci_eq : cDev.getD 0 0 = (ciI : ℝ) / (ivS : ℝ) := by
      have h0 : 0 < geoms.length := by omega
      rw [list_getD_eq_getElem _ _ _ (by simp [cDev, h0]), List.getElem_map, ← list_getD_eq_getElem _ _ _ h0]
    have hcj_eq : cDev.getD (sub.length - 1) 0 = (cjI : ℝ) / (ivS : ℝ) := by
      have h1 : sub.length - 1 < geoms.length := by omega
      rw [list_getD_eq_getElem _ _ _ (by simp [cDev, h1]), List.getElem_map, ← list_getD_eq_getElem _ _ _ h1]
      dsimp only [cjI, gR]; rw [hglen]
    set midSumI : Int :=
      ((sub.drop 1).dropLast.zip ((geoms.drop 1).dropLast)).foldl
        (fun acc (bm, gm) => acc + (bm.dMin : Int) * cosRangeMin_ddeg gm.1 gm.2.1 phi) 0
    have hmid_eq : (midSumI : ℝ) / (ivS : ℝ) =
        ∑ s ∈ Finset.Ioo 0 (sub.length - 1),
          ((sub.getD s defaultBlockSpec).dMin : ℝ) * cDev.getD s 0 := by
      rw [foldl_midSum_eq_finset hglen h2]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsl : s < geoms.length := by have := (Finset.mem_Ioo.mp hs).2; omega
      have hc : cDev.getD s 0 =
          (cosRangeMin_ddeg (geoms.getD s (0, 0, 0, 0, 0, 0)).1 (geoms.getD s (0, 0, 0, 0, 0, 0)).2.1 phi : ℝ) / (ivS : ℝ) := by
        rw [list_getD_eq_getElem _ _ _ (by simp [cDev, hsl]), List.getElem_map, ← list_getD_eq_getElem _ _ _ hsl]
      rw [hc]; rfl
    have hth_real := checkOptPhiThresh_sound hthresh
    simpa only [hci_eq, hcj_eq, ← hmid_eq] using hth_real

/-- **Master Continuum Soundness of `checkPairCert`:**
If `checkPairCert sub subBox cert = true`, then for EVERY real tuple `ts` inside the box `subBox`,
`RealPairCertified sub ts` holds! -/
theorem checkPairCert_sound {sub : List GeomBlockSpec} {subBox : List (Int × Int)} {cert : PairCert}
    (hchk : checkPairCert sub subBox cert = true)
    {ts : List ℝ} (hmem : BoxContains subBox ts) :
    RealPairCertified sub ts := by
  induction cert generalizing subBox with
  | triK2 =>
    unfold checkPairCert at hchk
    cases hbad : ((sub.length != 2) || (subBox.length != 2)) with
    | true => simp [hbad] at hchk
    | false =>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hsub2 : sub.length = 2 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad; exact hbad.1
      have hbox2 : subBox.length = 2 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad; exact hbad.2
      have hts2 : ts.length = 2 := by linarith [hmem.1]
      refine ⟨by omega, by omega, Or.inl ⟨hsub2, ?_⟩⟩
      obtain ⟨⟨⟨⟨⟨hmL, hmR⟩, htr⟩, hL15⟩, hR15⟩, hsp⟩ := hchk
      have ht0_le : ts.getD 0 0 ≤ ((subBox.getD 0 (0, 0)).2 : ℝ) * ddeg := by
        rw [list_getD_eq_getElem _ _ _ (by omega : 0 < ts.length),
            list_getD_eq_getElem _ _ _ (by omega : 0 < subBox.length)]
        exact (hmem.2 0 (by omega) (by omega)).2
      have ht1_le : ts.getD 1 0 ≤ ((subBox.getD 1 (0, 0)).2 : ℝ) * ddeg := by
        rw [list_getD_eq_getElem _ _ _ (by omega : 1 < ts.length),
            list_getD_eq_getElem _ _ _ (by omega : 1 < subBox.length)]
        exact (hmem.2 1 (by omega) (by omega)).2
      set bL := sub.getD 0 defaultBlockSpec
      set bR := sub.getD 1 defaultBlockSpec
      set tL : ℝ := if bL.isAnc then 0 else ts.getD 0 0
      set tR : ℝ := if bR.isAnc then 0 else ts.getD 1 0
      set tLhi : Int := if bL.isAnc then 0 else (subBox.getD 0 (0, 0)).2
      set tRhi : Int := if bR.isAnc then 0 else (subBox.getD 1 (0, 0)).2
      have htL_le : tL ≤ (tLhi : ℝ) * ddeg := by
        dsimp only [tL, tLhi]
        cases bL.isAnc
        · exact ht0_le
        · simp
      have htR_le : tR ≤ (tRhi : ℝ) * ddeg := by
        dsimp only [tR, tRhi]
        cases bR.isAnc
        · exact ht1_le
        · simp
      have hpi3 : Real.pi / 3 = (600 : ℝ) * ddeg := pi_div_three_eq_ddeg
      have h5pi6 : 5 * Real.pi / 6 = (1500 : ℝ) * ddeg := five_pi_div_six_eq_ddeg
      have hpi : Real.pi = (1800 : ℝ) * ddeg := by unfold ddeg; ring
      have hL_bd : tL ≤ 5 * Real.pi / 6 := by
        have h1 : (tLhi : ℝ) ≤ 1500 := by exact_mod_cast hL15
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt ddeg_pos)
        linarith
      have hR_bd : tR ≤ 5 * Real.pi / 6 := by
        have h1 : (tRhi : ℝ) ≤ 1500 := by exact_mod_cast hR15
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt ddeg_pos)
        linarith
      have hsp_R : max tL (Real.pi / 3) - min 0 (Real.pi / 3 - tR) ≤ Real.pi := by
        have hmax : max tL (Real.pi / 3) ≤ ((max tLhi 600 : Int) : ℝ) * ddeg := by
          rw [Int.cast_max, max_mul_of_nonneg _ _ (le_of_lt ddeg_pos)]
          exact max_le_max htL_le (by push_cast; linarith)
        have hmin : ((min 0 (600 - tRhi) : Int) : ℝ) * ddeg ≤ min 0 (Real.pi / 3 - tR) := by
          rw [Int.cast_min, min_mul_of_nonneg _ _ (le_of_lt ddeg_pos)]
          exact min_le_min (by simp) (by push_cast; linarith)
        have hsp' : ((max tLhi 600 - min 0 (600 - tRhi) : Int) : ℝ) * ddeg ≤ (1800 : ℝ) * ddeg :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsp) (le_of_lt ddeg_pos)
        rw [Int.cast_sub] at hsp'
        linarith
      refine ⟨by simpa using hmL, by simpa using hmR, ?_, hL_bd, hR_bd, hsp_R⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at htr
      rcases htr with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨by simp [h1], by simp [h2], h3, h4⟩)
  | ancM1 =>
    unfold checkPairCert at hchk
    cases hbad : ((sub.length != 2) || (subBox.length != 2)) with
    | true => simp [hbad] at hchk
    | false =>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hchk
      have hsub2 : sub.length = 2 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad; exact hbad.1
      have hbox2 : subBox.length = 2 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad; exact hbad.2
      have hts2 : ts.length = 2 := by linarith [hmem.1]
      exact ⟨by omega, by omega, Or.inr (Or.inl ⟨hsub2, hchk⟩)⟩
  | optPhi phi =>
    exact checkOptPhiLeaf_sound hchk hmem
  | split idx mid left right ihL ihR =>
    unfold checkPairCert at hchk
    cases hget : subBox[idx]? with
    | none => simp [hget] at hchk
    | some lh =>
      rcases lh with ⟨lo, hi⟩
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hlo, hhi⟩, hL⟩, hR⟩ := hchk
      have hidx_lt : idx < subBox.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
      have hidx_ts : idx < ts.length := by linarith [hmem.1]
      have hget_eq : subBox[idx]'hidx_lt = (lo, hi) := by
        rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
      have hbounds := hmem.2 idx hidx_lt hidx_ts
      rw [hget_eq] at hbounds
      rcases le_total (ts[idx]'hidx_ts) ((mid : ℝ) * ddeg) with hle | hge
      · refine ihL hL ⟨by rw [List.length_set]; exact hmem.1, fun s hs1 hs2 => ?_⟩
        by_cases hsi : s = idx
        · subst hsi
          have hset : (subBox.set s (lo, mid))[s]'hs1 = (lo, mid) := List.getElem_set_self ..
          rw [hset]; exact ⟨hbounds.1, hle⟩
        · have hset : (subBox.set idx (lo, mid))[s]'hs1 = subBox[s]'(by simpa using hs1) :=
            List.getElem_set_ne (Ne.symm hsi) ..
          rw [hset]; exact hmem.2 s (by simpa using hs1) hs2
      · refine ihR hR ⟨by rw [List.length_set]; exact hmem.1, fun s hs1 hs2 => ?_⟩
        by_cases hsi : s = idx
        · subst hsi
          have hset : (subBox.set s (mid, hi))[s]'hs1 = (mid, hi) := List.getElem_set_self ..
          rw [hset]; exact ⟨hge, hbounds.2⟩
        · have hset : (subBox.set idx (mid, hi))[s]'hs1 = subBox[s]'(by simpa using hs1) :=
            List.getElem_set_ne (Ne.symm hsi) ..
          rw [hset]; exact hmem.2 s (by simpa using hs1) hs2

end Erdos1066.Lower19_72.OuterChordCert
