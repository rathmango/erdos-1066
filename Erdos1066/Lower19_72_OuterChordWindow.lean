module

public import Erdos1066.Lower19_72_OuterChordCert

@[expose] public section

/-!
# Rule-Level Continuum Chord Certificate Window Realization (`19 / 72`)

Zero-`sorry`, zero-`native_decide` bridge turning pure-kernel `checkRuleChordCert = true` into
`RealPairCertified` over EVERY sub-slice `(i, j)` of a realized outer-boundary window:

1. **Section 1 (`checkRuleChordCert` & `checkRuleChordCert_sound`):**
   Constructs `ruleBlocks nodeGeom la ra nodes`, verifies all `M * (M - 1) / 2` pairs `(i, j)` in
   a single linear pass over a flat lexicographic `List PairCert`, and proves `RealPairCertified`
   on every sub-slice `(i, j)` for every real defect tuple `ts` in `initBoxOfBlocks blocks`.
2. **Section 2 (`RealizedWindow` & `realizedWindow_of_outerBoundary`):**
   Connects `fullPsi` / `fullBounds` to `OuterWindowSound` (`psiAngle`, `walkAngle_interval_mem_psi`,
   `walkAngle_first_eq_psi_of_tri`, `walkAngle_last_eq_psi_sub_of_tri`, `walkAngle_la_tri4_diff`,
   `walkAngle_ra_tri4_eq`, `nonTri_start_edges_le_psi_sub`, `nonTri_end_edges_ge_psi_add`),
   proving `realBlockBounds_sub_eq` and `realizedWindow_of_outerBoundary`.
-/

namespace Erdos1066.Lower19_72.OuterChordWindow

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert

/-! ## Section 1: Lexicographic Pair-Certificate Verifier (`checkRuleChordCert`) -/

/-- Virtual left `tri4` anchor block (`e_{-1} = ψ(0) - π/3`, `tL` records if `q_{-1}` is shared with block `0`). -/
def leftAncSpec (t0_first : Bool) : GeomBlockSpec :=
  ⟨0, 0, 1, false, false, t0_first, false, true⟩

/-- Virtual right `tri4` anchor block (`e_{end} = ψ(k)`, `t0` records if `q_{end}` is shared with block `k-1`). -/
def rightAncSpec (tL_last : Bool) : GeomBlockSpec :=
  ⟨0, 0, 1, false, tL_last, false, false, true⟩

/-- Augmented block sequence for `(la, nodes, ra)`: prepends `leftAncSpec` iff `la == 1` and
appends `rightAncSpec` iff `ra == 1`. -/
def ruleBlocks (nodeGeom : Nat → GeomBlockSpec) (la ra : Nat) (nodes : List Nat) : List GeomBlockSpec :=
  let core := nodes.map nodeGeom
  let withL := if la == 1 then leftAncSpec (core.getD 0 defaultBlockSpec).t0 :: core else core
  if ra == 1 then withL ++ [rightAncSpec (core.getD (core.length - 1) defaultBlockSpec).tL] else withL

/-- Initial continuum angle-defect box `[(teLo, teHi), ...]` for a list of blocks. -/
def initBoxOfBlocks (blocks : List GeomBlockSpec) : List (Int × Int) :=
  blocks.map (fun b => (b.teLo, b.teHi))

/-- Linear-pass verifier for row `i`, columns `j .. blocks.length - 1`. -/
def checkPairsRow (blocks : List GeomBlockSpec) (box : List (Int × Int))
    (i : Nat) (j : Nat) (cs : List PairCert) : Option (List PairCert) :=
  if _h : j < blocks.length then
    match cs with
    | [] => none
    | c :: rest =>
      let sub := (blocks.drop i).take (j - i + 1)
      let subBox := (box.drop i).take (j - i + 1)
      if checkPairCert sub subBox c then
        checkPairsRow blocks box i (j + 1) rest
      else
        none
  else
    some cs
termination_by blocks.length - j

/-- Linear-pass verifier for all rows `i .. blocks.length - 1`. -/
def checkPairsAll (blocks : List GeomBlockSpec) (box : List (Int × Int))
    (i : Nat) (cs : List PairCert) : Bool :=
  if _h : i < blocks.length then
    match checkPairsRow blocks box i (i + 1) cs with
    | none => false
    | some rest => checkPairsAll blocks box (i + 1) rest
  else
    true
termination_by blocks.length - i

/-- Pure-kernel rule-level chord-exclusion verifier (`by rfl` on generated shards!). -/
def checkRuleChordCert (nodeGeom : Nat → GeomBlockSpec) (rule : RuleSpec)
    (certs : List PairCert) : Bool :=
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let box := initBoxOfBlocks blocks
  checkPairsAll blocks box 0 certs

private lemma boxContains_sub {box : List (Int × Int)} {ts : List ℝ}
    (hmem : BoxContains box ts) (i j : Nat) :
    BoxContains ((box.drop i).take (j - i + 1)) ((ts.drop i).take (j - i + 1)) := by
  have hlen_eq : box.length = ts.length := hmem.1
  refine ⟨by simp [hlen_eq], fun s h1 h2 => ?_⟩
  have h1' : s < j - i + 1 ∧ i + s < box.length := by
    simp only [List.length_take, List.length_drop] at h1; omega
  have h2' : i + s < ts.length := by omega
  have hb := hmem.2 (i + s) h1'.2 h2'
  simpa [List.getElem_take, List.getElem_drop] using hb

private lemma checkPairsRow_sound (blocks : List GeomBlockSpec) (box : List (Int × Int))
    (i : Nat) : ∀ (j : Nat) (cs rest : List PairCert),
      checkPairsRow blocks box i j cs = some rest →
      ∀ k, j ≤ k → k < blocks.length →
        ∃ c : PairCert, checkPairCert ((blocks.drop i).take (k - i + 1))
          ((box.drop i).take (k - i + 1)) c = true := by
  intro j
  induction hrem : blocks.length - j generalizing j with
  | zero => intro cs rest _ k hjk hk; omega
  | succ d ih =>
    intro cs rest hchk k hjk hk
    have hjlt : j < blocks.length := by omega
    unfold checkPairsRow at hchk
    simp only [hjlt, ↓reduceDIte] at hchk
    cases cs with
    | nil => simp at hchk
    | cons c cs' =>
      cases hc : checkPairCert ((blocks.drop i).take (j - i + 1)) ((box.drop i).take (j - i + 1)) c with
      | false => simp [hc] at hchk
      | true =>
        simp only [hc, ↓reduceIte] at hchk
        by_cases hkj : k = j
        · subst hkj; exact ⟨c, hc⟩
        · exact ih (j + 1) (by omega) cs' rest hchk k (by omega) hk

private lemma checkPairsAll_sound (blocks : List GeomBlockSpec) (box : List (Int × Int)) :
    ∀ (i : Nat) (cs : List PairCert),
      checkPairsAll blocks box i cs = true →
      ∀ a b, i ≤ a → a < b → b < blocks.length →
        ∃ c : PairCert, checkPairCert ((blocks.drop a).take (b - a + 1))
          ((box.drop a).take (b - a + 1)) c = true := by
  intro i
  induction hrem : blocks.length - i generalizing i with
  | zero => intro cs _ a b hia hab hb; omega
  | succ d ih =>
    intro cs hchk a b hia hab hb
    have hilt : i < blocks.length := by omega
    unfold checkPairsAll at hchk
    simp only [hilt, ↓reduceDIte] at hchk
    cases hrow : checkPairsRow blocks box i (i + 1) cs with
    | none => simp [hrow] at hchk
    | some rest =>
      simp only [hrow] at hchk
      by_cases hai : a = i
      · subst hai
        exact checkPairsRow_sound blocks box a (a + 1) cs rest hrow b (by omega) hb
      · exact ih (i + 1) (by omega) rest hchk a b (by omega) hab hb

/-- **Master Soundness of `checkRuleChordCert`:**
If `checkRuleChordCert nodeGeom rule certs = true`, then for EVERY pair `0 ≤ i < j < blocks.length`
and EVERY real defect tuple `ts` in `initBoxOfBlocks blocks`, `RealPairCertified` holds on the
sub-slice `(i, j)`! -/
theorem checkRuleChordCert_sound {nodeGeom : Nat → GeomBlockSpec} {rule : RuleSpec}
    {certs : List PairCert} (hchk : checkRuleChordCert nodeGeom rule certs = true)
    {ts : List ℝ} (hmem : BoxContains (initBoxOfBlocks (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)) ts)
    {i j : Nat} (hij : i < j) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    RealPairCertified ((blocks.drop i).take (j - i + 1)) ((ts.drop i).take (j - i + 1)) := by
  intro blocks
  obtain ⟨c, hc⟩ := checkPairsAll_sound blocks (initBoxOfBlocks blocks) 0 certs hchk i j (Nat.zero_le i) hij hj
  exact checkPairCert_sound hc (boxContains_sub hmem i j)

/-! ## Section 2: Universal Realized Window & Exact Sub-Slice Re-Zeroing -/

lemma list_getD_eq_getElem' {α : Type*} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-- Cumulative virtual-junction angle `fullPsi blocks ts m` starting from `0` at `m = 0`:
non-anchor block `s` advances by `π/3 - ts[s]`; anchor block `s` advances by `0`. -/
noncomputable def fullPsi (blocks : List GeomBlockSpec) (ts : List ℝ) (m : Nat) : ℝ :=
  realPsiRel blocks ts m

/-- Full un-shifted angle interval `[lo, hi]` for block `m` relative to `fullPsi 0 = 0`. -/
noncomputable def fullBounds (blocks : List GeomBlockSpec) (ts : List ℝ) (m : Nat) : ℝ × ℝ :=
  let b := blocks.getD m defaultBlockSpec
  let t := ts.getD m 0
  let p := fullPsi blocks ts m
  if b.isAnc then
    if m = 0 then (-(Real.pi / 3), -(Real.pi / 3)) else (p, p)
  else
    (p - t, p)

private lemma realPsiRel_drop_take (blocks : List GeomBlockSpec) (ts : List ℝ)
    (hblen : blocks.length = ts.length) (a len s : Nat)
    (hs : s ≤ len) (hlen : a + len ≤ blocks.length) :
    realPsiRel ((blocks.drop a).take len) ((ts.drop a).take len) s =
      fullPsi blocks ts (a + s) - fullPsi blocks ts a := by
  induction s with
  | zero => simp [realPsiRel, fullPsi]
  | succ s' ih =>
    have has'_lt : a + s' < blocks.length := by omega
    have has'_ts : a + s' < ts.length := by omega
    have hs'_b : s' < ((blocks.drop a).take len).length := by simp; omega
    have hs'_t : s' < ((ts.drop a).take len).length := by simp [← hblen]; omega
    conv_lhs => unfold realPsiRel
    rw [List.getElem?_eq_getElem hs'_b, List.getElem?_eq_getElem hs'_t]
    simp only [List.getElem_take, List.getElem_drop]
    have hstep : fullPsi blocks ts (a + (s' + 1)) =
        fullPsi blocks ts (a + s') +
          (if (blocks[a + s']'has'_lt).isAnc then 0 else Real.pi / 3 - ts[a + s']'has'_ts) := by
      unfold fullPsi
      rw [show a + (s' + 1) = (a + s') + 1 by omega]
      conv_lhs => unfold realPsiRel
      rw [List.getElem?_eq_getElem has'_lt, List.getElem?_eq_getElem has'_ts]
      dsimp only; split_ifs <;> ring
    rw [ih (by omega), hstep]; split_ifs <;> ring

/-- **Exact Sub-Slice Re-Zeroing Identity (`realBlockBounds_sub_eq`):**
For ANY `i < j < blocks.length`, shifting `fullBounds blocks ts (i + s)` by `- fullPsi blocks ts (i + 1)`
reproduces `realBlockBounds ((blocks.drop i).take (j - i + 1)) ((ts.drop i).take (j - i + 1)) s` IDENTICALLY! -/
theorem realBlockBounds_sub_eq {blocks : List GeomBlockSpec} {ts : List ℝ}
    (hblen : blocks.length = ts.length)
    (hanc_ends : ∀ m (hm : m < blocks.length), (blocks[m]'hm).isAnc = true → m = 0 ∨ m = blocks.length - 1)
    {i j s : Nat} (hij : i < j) (hj : j < blocks.length) (hs : s ≤ j - i) :
    let sub := (blocks.drop i).take (j - i + 1)
    let subTs := (ts.drop i).take (j - i + 1)
    let origin := fullPsi blocks ts (i + 1)
    realBlockBounds sub subTs s =
      ((fullBounds blocks ts (i + s)).1 - origin, (fullBounds blocks ts (i + s)).2 - origin) := by
  intro sub subTs origin
  have hsub_len : sub.length = j - i + 1 := by simp [sub]; omega
  have hsubT_len : subTs.length = j - i + 1 := by simp [subTs, ← hblen]; omega
  have his_b : i + s < blocks.length := by omega
  have his_t : i + s < ts.length := by omega
  have hb_eq : sub.getD s defaultBlockSpec = blocks.getD (i + s) defaultBlockSpec := by
    rw [list_getD_eq_getElem' _ _ _ (by omega), list_getD_eq_getElem' _ _ _ his_b]; simp [sub]
  have ht_eq : subTs.getD s 0 = ts.getD (i + s) 0 := by
    rw [list_getD_eq_getElem' _ _ _ (by omega), list_getD_eq_getElem' _ _ _ his_t]; simp [subTs]
  cases s with
  | zero =>
    have hi_b : i < blocks.length := by omega
    have hi_t : i < ts.length := by omega
    have horig : origin =
        fullPsi blocks ts i + (if (blocks[i]'hi_b).isAnc then 0 else Real.pi / 3 - ts[i]'hi_t) := by
      dsimp only [origin]; unfold fullPsi; conv_lhs => unfold realPsiRel
      rw [List.getElem?_eq_getElem hi_b, List.getElem?_eq_getElem hi_t]
      dsimp only; split_ifs <;> ring
    dsimp only [realBlockBounds, fullBounds]
    change (-(Real.pi / 3), if (sub.getD 0 defaultBlockSpec).isAnc then -(Real.pi / 3) else subTs.getD 0 0 - Real.pi / 3) = _
    rw [hb_eq, ht_eq, add_zero, list_getD_eq_getElem' blocks i defaultBlockSpec hi_b,
        list_getD_eq_getElem' ts i 0 hi_t, horig]
    by_cases hanc : (blocks[i]'hi_b).isAnc = true
    · have hi0 : i = 0 := (hanc_ends i hi_b hanc).resolve_right (by omega)
      subst hi0; simp [hanc, fullPsi, realPsiRel]
    · have hancf : (blocks[i]'hi_b).isAnc = false := Bool.eq_false_iff.mpr hanc
      simp only [hancf, Bool.false_eq_true, ↓reduceIte]; ext <;> ring
  | succ s' =>
    have hdrop_b : sub.drop 1 = (blocks.drop (i + 1)).take (j - i) := by
      dsimp only [sub]; rw [List.drop_take, List.drop_drop, show j - i + 1 - 1 = j - i by omega]
    have hdrop_t : subTs.drop 1 = (ts.drop (i + 1)).take (j - i) := by
      dsimp only [subTs]; rw [List.drop_take, List.drop_drop, show j - i + 1 - 1 = j - i by omega]
    have hpsi := realPsiRel_drop_take blocks ts hblen (i + 1) (j - i) s' (by omega) (by omega)
    dsimp only [realBlockBounds, fullBounds]
    change (let p := realPsiRel (sub.drop 1) (subTs.drop 1) s';
            let b := sub.getD (s' + 1) defaultBlockSpec;
            let t := subTs.getD (s' + 1) 0;
            if b.isAnc then (p, p) else (p - t, p)) = _
    rw [hdrop_b, hdrop_t, hpsi, hb_eq, ht_eq, show i + 1 + s' = i + (s' + 1) by omega]
    have hne0 : i + (s' + 1) ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, origin]
    split_ifs <;> ext <;> ring

/-- Abstract geometric realization of a block list `blocks` along an outer-boundary walk `(i₀, off)`
with reference heading `baseAngle : ℝ` and effective CW defects `ts : List ℝ`. -/
structure RealizedWindow {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat)
    (blocks : List GeomBlockSpec) (ts : List ℝ) (baseAngle : ℝ) : Prop where
  hlen : blocks.length = ts.length
  hanc_ends : ∀ m (hm : m < blocks.length), (blocks[m]'hm).isAnc = true → m = 0 ∨ m = blocks.length - 1
  hdMin : ∀ m (hm : m < blocks.length), off m + (blocks[m]'hm).dMin ≤ off (m + 1)
  hdMin_pos : ∀ m (hm : m < blocks.length), 1 ≤ (blocks[m]'hm).dMin
  hanc_len : ∀ m (hm : m < blocks.length), (blocks[m]'hm).isAnc = true → off (m + 1) = off m + 1
  hanc_not_m1 : ∀ m (hm : m < blocks.length), (blocks[m]'hm).isAnc = true → (blocks[m]'hm).isM1 = false
  hm1_len : ∀ m (hm : m < blocks.length), (blocks[m]'hm).isM1 = true → off (m + 1) = off m + 1
  hmono : ∀ m (_hm : m < blocks.length), ∀ e₁ e₂,
    off m ≤ e₁ → e₁ ≤ e₂ → e₂ < off (m + 1) →
    walkAngle C i₀ e₂ ≤ walkAngle C i₀ e₁
  hmem : ∀ m (_hm : m < blocks.length), ∀ e, off m ≤ e → e < off (m + 1) →
    baseAngle + (fullBounds blocks ts m).1 ≤ walkAngle C i₀ e ∧
    walkAngle C i₀ e ≤ baseAngle + (fullBounds blocks ts m).2
  hfirst_tri : ∀ m (hm : m < blocks.length),
    ((blocks[m]'hm).t0 = true ∨ (blocks[m]'hm).isAnc = true) →
    walkAngle C i₀ (off m) = baseAngle + (fullBounds blocks ts m).2
  hlast_tri : ∀ m (hm : m < blocks.length),
    ((blocks[m]'hm).tL = true ∨ (blocks[m]'hm).isAnc = true) →
    walkAngle C i₀ (off (m + 1) - 1) = baseAngle + (fullBounds blocks ts m).1
  hnonTri_start : ∀ m (hm : m < blocks.length),
    (blocks[m]'hm).t0 = false → (blocks[m]'hm).isAnc = false → (blocks[m]'hm).isM1 = false →
    ∀ e, off m ≤ e → e < off (m + 1) → isTriEdge M.X C (shiftVert C i₀ e) →
      walkAngle C i₀ e ≤ baseAngle + (fullBounds blocks ts m).2 - Real.pi / 3
  hnonTri_end : ∀ m (hm : m < blocks.length),
    (blocks[m]'hm).tL = false → (blocks[m]'hm).isAnc = false → (blocks[m]'hm).isM1 = false →
    ∀ e, off m ≤ e → e < off (m + 1) → isTriEdge M.X C (shiftVert C i₀ e) →
      baseAngle + (fullBounds blocks ts m).1 + Real.pi / 3 ≤ walkAngle C i₀ e

/-- Concrete per-interval geometric match predicate tying `nodeGeom (I r)` to `C : OuterBoundary M.X`. -/
def IntervalMatchesGeom {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (b : GeomBlockSpec) (r : Fin (numIntervals C)) : Prop :=
  b.isAnc = false ∧
  1 ≤ b.dMin ∧
  b.dMin ≤ intLen C r ∧
  ((b.teLo : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r ≤ (b.teHi : ℝ) * ddeg) ∧
  (b.isM1 = true → intLen C r = 1) ∧
  (b.t0 = true → isTriEdge M.X C (deg3Idx C r)) ∧
  (b.t0 = false → b.isM1 = false → ¬ isTriEdge M.X C (deg3Idx C r)) ∧
  (b.tL = true → isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) ∧
  (b.tL = false → b.isM1 = false → ¬ isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))

/-- Generic indexing helper for optionally-padded lists `if hasL then [a] ++ core else core` + optional `[b]`. -/
private lemma padded_list_specs {α : Type*} (hasL hasR : Bool) (a b : α) (core : List α) :
    let withL := if hasL then a :: core else core
    let res := if hasR then withL ++ [b] else withL
    let lOff : Nat := if hasL then 1 else 0
    res.length = lOff + core.length + (if hasR then 1 else 0) ∧
    (hasL = true → res[0]? = some a) ∧
    (∀ t (ht : t < core.length), res[lOff + t]? = some (core[t]'ht)) ∧
    (hasR = true → res[lOff + core.length]? = some b) := by
  cases hasL <;> cases hasR
  · refine ⟨by simp, by simp, fun t ht => by simp [List.getElem?_eq_getElem ht], by simp⟩
  · refine ⟨by simp, by simp, fun t ht => ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
    · intro _; simp only [Bool.false_eq_true, ↓reduceIte, zero_add, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  · refine ⟨by simp; omega, by simp, fun t ht => ?_, by simp⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, show 1 + t = t + 1 by omega, List.getElem?_cons_succ, List.getElem?_eq_getElem ht]
  · refine ⟨by simp; omega, by simp, fun t ht => ?_, ?_⟩
    · simp only [↓reduceIte]
      have hlt : 1 + t < (a :: core).length := by simp; omega
      rw [List.getElem?_append_left hlt, show 1 + t = t + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_eq_getElem ht]
    · intro _
      simp only [↓reduceIte]
      have hge : (a :: core).length ≤ 1 + core.length := by simp
      rw [List.getElem?_append_right hge]
      have hsub : 1 + core.length - (core.length + 1) = 0 := by omega
      simp only [List.length_cons, hsub]; rfl

/-- **Concrete `OuterBoundary` Realization Constructor (`realizedWindow_of_outerBoundary`):**
For ANY rule `(la, nodes, ra)` (`nodes.length ≥ 1`) occurring starting at `r0` on `C : OuterBoundary M.X`
where every core interval matches `nodeGeom` and `la = 1` (resp. `ra = 1`) has an incoming (resp.
outgoing) triangular anchor edge, builds `ts` in `initBoxOfBlocks blocks` AND proves
`RealizedWindow C i₀ off blocks ts baseAngle`! -/
theorem realizedWindow_of_outerBoundary {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (la ra : Nat) (nodes : List Nat) (hnodes_pos : 1 ≤ nodes.length)
    (hmatch : ∀ t (ht : t < nodes.length),
      IntervalMatchesGeom C (nodeGeom (nodes[t]'ht)) (cycShift (numIntervals_pos C) r0 t))
    (hla_tri : la = 1 → isTriEdge M.X C (C.poly.prev (deg3Idx C r0)))
    (hra_tri : ra = 1 → isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 nodes.length))) :
    let blocks := ruleBlocks nodeGeom la ra nodes
    let i₀ : Fin C.poly.verts.length :=
      if la = 1 then C.poly.prev (deg3Idx C r0) else deg3Idx C r0
    let off : Nat → Nat :=
      if la = 1 then
        fun m => match m with
          | 0 => 0
          | m' + 1 => if m' ≤ nodes.length then 1 + winOff C r0 m' else 2 + winOff C r0 nodes.length
      else
        fun m => if m ≤ nodes.length then winOff C r0 m else 1 + winOff C r0 nodes.length
    let baseAngle : ℝ :=
      if la = 1 then walkAngle C (C.poly.prev (deg3Idx C r0)) 1 + (bdAlphaOut M.X C (deg3Idx C r0) - Real.pi / 3)
      else psiAngle C r0 0
    ∃ ts : List ℝ,
      BoxContains (initBoxOfBlocks blocks) ts ∧
      RealizedWindow C i₀ off blocks ts baseAngle := by
  intro blocks i₀ off baseAngle
  set k := nodes.length
  set hasL : Bool := (la == 1)
  set hasR : Bool := (ra == 1)
  set lOff : Nat := if hasL then 1 else 0
  have hhasL_iff : hasL = true ↔ la = 1 := beq_iff_eq
  have hhasR_iff : hasR = true ↔ ra = 1 := beq_iff_eq
  let coreB := nodes.map nodeGeom
  let coreTs : List ℝ := (List.range k).map (fun t => intTEff C (cycShift (numIntervals_pos C) r0 t))
  let withLTs : List ℝ := if hasL then (0 : ℝ) :: coreTs else coreTs
  let ts : List ℝ := if hasR then withLTs ++ [0] else withLTs
  have hcoreB_len : coreB.length = k := by simp [coreB, k]
  have hcoreTs_len : coreTs.length = k := by simp [coreTs]
  have hBspec := padded_list_specs hasL hasR
    (leftAncSpec (coreB.getD 0 defaultBlockSpec).t0)
    (rightAncSpec (coreB.getD (coreB.length - 1) defaultBlockSpec).tL) coreB
  have hTspec := padded_list_specs hasL hasR (0 : ℝ) (0 : ℝ) coreTs
  have hblocks_len : blocks.length = lOff + k + (if hasR then 1 else 0) := by
    simpa [blocks, ruleBlocks, coreB, hasL, hasR, lOff, hcoreB_len] using hBspec.1
  have hts_len : ts.length = lOff + k + (if hasR then 1 else 0) := by
    simpa [ts, withLTs, coreTs, hasL, hasR, lOff, hcoreTs_len] using hTspec.1
  have hblen : blocks.length = ts.length := by rw [hblocks_len, hts_len]
  have hget_left : ∀ (h1 : hasL = true) (hm : 0 < blocks.length),
      blocks[0]'hm = leftAncSpec (coreB.getD 0 defaultBlockSpec).t0 ∧
      ts[0]'(by omega) = 0 := by
    intro h1 hm
    have hb? : blocks[0]? = some (leftAncSpec (coreB.getD 0 defaultBlockSpec).t0) := hBspec.2.1 h1
    have ht? : ts[0]? = some (0 : ℝ) := hTspec.2.1 h1
    rw [List.getElem?_eq_getElem hm] at hb?
    rw [List.getElem?_eq_getElem (by omega : 0 < ts.length)] at ht?
    exact ⟨Option.some.inj hb?, Option.some.inj ht?⟩
  have hget_core : ∀ (t : Nat) (ht : t < k) (hm : lOff + t < blocks.length),
      blocks[lOff + t]'hm = nodeGeom (nodes[t]'ht) ∧
      ts[lOff + t]'(by omega) = intTEff C (cycShift (numIntervals_pos C) r0 t) := by
    intro t ht hm
    have hb? : blocks[lOff + t]? = some (coreB[t]'(by rw [hcoreB_len]; exact ht)) :=
      hBspec.2.2.1 t (by rw [hcoreB_len]; exact ht)
    have ht? : ts[lOff + t]? = some (coreTs[t]'(by rw [hcoreTs_len]; exact ht)) :=
      hTspec.2.2.1 t (by rw [hcoreTs_len]; exact ht)
    rw [List.getElem?_eq_getElem hm] at hb?
    rw [List.getElem?_eq_getElem (by omega : lOff + t < ts.length)] at ht?
    refine ⟨?_, ?_⟩
    · have h1 := Option.some.inj hb?; simpa [coreB] using h1
    · have h2 := Option.some.inj ht?; simpa [coreTs] using h2
  have hget_right : ∀ (h2 : hasR = true) (hm : lOff + k < blocks.length),
      blocks[lOff + k]'hm = rightAncSpec (coreB.getD (coreB.length - 1) defaultBlockSpec).tL ∧
      ts[lOff + k]'(by omega) = 0 := by
    intro h2 hm
    have hb? : blocks[lOff + k]? = some (rightAncSpec (coreB.getD (coreB.length - 1) defaultBlockSpec).tL) := by
      have h := hBspec.2.2.2 h2; rw [← hcoreB_len]; exact h
    have ht? : ts[lOff + k]? = some (0 : ℝ) := by
      have h := hTspec.2.2.2 h2; rw [← hcoreTs_len]; exact h
    rw [List.getElem?_eq_getElem hm] at hb?
    rw [List.getElem?_eq_getElem (by omega : lOff + k < ts.length)] at ht?
    exact ⟨Option.some.inj hb?, Option.some.inj ht?⟩
  -- Clean 3-way partition helper for any `m < blocks.length`:
  have hm_cases : ∀ m (hm : m < blocks.length),
      (hasL = true ∧ m = 0) ∨
      (hasR = true ∧ m = lOff + k) ∨
      (∃ t, t < k ∧ m = lOff + t) := by
    intro m hm
    by_cases hL : hasL = true ∧ m = 0
    · exact Or.inl hL
    · by_cases hR : hasR = true ∧ m = lOff + k
      · exact Or.inr (Or.inl hR)
      · right; right
        have h1 : lOff ≤ m := by
          dsimp only [lOff]; cases hh : hasL
          · simp
          · simp only [↓reduceIte]; by_contra hlt; exact hL ⟨hh, by omega⟩
        have h2 : m < lOff + k := by
          cases hr : hasR <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hblocks_len
          · omega
          · by_contra hge; exact hR ⟨hr, by omega⟩
        exact ⟨m - lOff, by omega, by omega⟩
  have hpsi_core : ∀ t ≤ k, fullPsi blocks ts (lOff + t) = psiAngle C r0 t - psiAngle C r0 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      dsimp only [lOff]; cases h1 : hasL
      · simp [fullPsi, realPsiRel]
      · simp only [↓reduceIte, add_zero]
        unfold fullPsi; conv_lhs => unfold realPsiRel
        have hm0 : 0 < blocks.length := by dsimp only [lOff] at hblocks_len; rw [h1] at hblocks_len; omega
        obtain ⟨hb0, _⟩ := hget_left h1 hm0
        rw [List.getElem?_eq_getElem hm0, List.getElem?_eq_getElem (by omega : 0 < ts.length), hb0]
        simp [leftAncSpec, realPsiRel]
    | succ t' ih =>
      intro ht
      have hlt : lOff + t' < blocks.length := by omega
      obtain ⟨hb, ht_eq⟩ := hget_core t' (by omega) hlt
      have hm_geom := hmatch t' (by omega)
      have hstep : fullPsi blocks ts (lOff + (t' + 1)) =
          fullPsi blocks ts (lOff + t') + Real.pi / 3 - intTEff C (cycShift (numIntervals_pos C) r0 t') := by
        unfold fullPsi; rw [show lOff + (t' + 1) = (lOff + t') + 1 by omega]
        conv_lhs => unfold realPsiRel
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (by omega : lOff + t' < ts.length), hb, ht_eq]
        simp [hm_geom.1]
      rw [hstep, ih (by omega)]
      change psiAngle C r0 t' - psiAngle C r0 0 + Real.pi / 3 - intTEff C (cycShift (numIntervals_pos C) r0 t') =
        (psiAngle C r0 t' + Real.pi / 3 - intTEff C (cycShift (numIntervals_pos C) r0 t')) - psiAngle C r0 0
      ring
  have hwa_core : ∀ e : Nat,
      walkAngle C i₀ (lOff + e) - baseAngle = walkAngle C (deg3Idx C r0) e - psiAngle C r0 0 := by
    intro e
    dsimp only [i₀, baseAngle, lOff]
    by_cases h1 : la = 1
    · have h1B : hasL = true := hhasL_iff.mpr h1
      simp only [h1, h1B, ↓reduceIte]
      have hsh1 : shiftVert C (C.poly.prev (deg3Idx C r0)) 1 = deg3Idx C r0 := by
        rw [← shiftVert_next C _ 0, shiftVert_zero, C.poly.next_prev]
      have hdiff := walkAngle_shift_diff C (C.poly.prev (deg3Idx C r0)) 1 e
      rw [hsh1] at hdiff; dsimp only [psiAngle]; linarith
    · have h1B : hasL = false := Bool.eq_false_iff.mpr (fun h => h1 (hhasL_iff.mp h))
      simp [h1, h1B]
  have hsh_core : ∀ e : Nat, shiftVert C i₀ (lOff + e) = shiftVert C (deg3Idx C r0) e := by
    intro e
    dsimp only [i₀, lOff]
    by_cases h1 : la = 1
    · have h1B : hasL = true := hhasL_iff.mpr h1
      simp only [h1, h1B, ↓reduceIte]
      have hsh1 : shiftVert C (C.poly.prev (deg3Idx C r0)) 1 = deg3Idx C r0 := by
        rw [← shiftVert_next C _ 0, shiftVert_zero, C.poly.next_prev]
      rw [← shiftVert_add, hsh1]
    · have h1B : hasL = false := Bool.eq_false_iff.mpr (fun h => h1 (hhasL_iff.mp h))
      simp [h1, h1B]
  have hoff_core : ∀ t ≤ k, off (lOff + t) = lOff + winOff C r0 t := by
    intro t ht
    dsimp only [off, lOff]
    by_cases h1 : la = 1
    · have h1B : hasL = true := hhasL_iff.mpr h1
      simp only [h1, h1B, ↓reduceIte]
      rw [show 1 + t = t + 1 by omega]
      change (if t ≤ nodes.length then 1 + winOff C r0 t else 2 + winOff C r0 nodes.length) = 1 + winOff C r0 t
      have ht' : t ≤ nodes.length := ht; simp [ht']
    · have h1B : hasL = false := Bool.eq_false_iff.mpr (fun h => h1 (hhasL_iff.mp h))
      have ht' : t ≤ nodes.length := ht; simp [h1, h1B, ht']
  have hoff_right : off (lOff + k + 1) = lOff + winOff C r0 k + 1 := by
    dsimp only [off, lOff]
    by_cases h1 : la = 1
    · have h1B : hasL = true := hhasL_iff.mpr h1
      simp only [h1, h1B, ↓reduceIte]
      have hnk : ¬ (1 + k ≤ nodes.length) := by omega
      change (if 1 + k ≤ nodes.length then 1 + winOff C r0 (1 + k) else 2 + winOff C r0 nodes.length) =
        1 + winOff C r0 k + 1
      simp only [hnk, ↓reduceIte]; change 2 + winOff C r0 k = 1 + winOff C r0 k + 1; omega
    · have h1B : hasL = false := Bool.eq_false_iff.mpr (fun h => h1 (hhasL_iff.mp h))
      have hnk : ¬ (k + 1 ≤ nodes.length) := by omega
      simp only [h1, h1B, Bool.false_eq_true, ↓reduceIte, zero_add]
      change (if k + 1 ≤ nodes.length then winOff C r0 (k + 1) else 1 + winOff C r0 nodes.length) =
        winOff C r0 k + 1
      simp only [hnk, ↓reduceIte]; change 1 + winOff C r0 k = winOff C r0 k + 1; omega
  have hfb_core : ∀ (t : Nat) (ht : t < k),
      fullBounds blocks ts (lOff + t) =
        (psiAngle C r0 t - psiAngle C r0 0 - intTEff C (cycShift (numIntervals_pos C) r0 t),
         psiAngle C r0 t - psiAngle C r0 0) := by
    intro t ht
    have hm : lOff + t < blocks.length := by omega
    obtain ⟨hb, ht_eq⟩ := hget_core t ht hm
    unfold fullBounds
    rw [list_getD_eq_getElem' blocks (lOff + t) defaultBlockSpec hm,
        list_getD_eq_getElem' ts (lOff + t) 0 (by omega), hb, ht_eq, hpsi_core t (by omega)]
    simp [(hmatch t ht).1]
  have hfb_left : ∀ (h1 : hasL = true) (hm : 0 < blocks.length),
      fullBounds blocks ts 0 = (-(Real.pi / 3), -(Real.pi / 3)) := by
    intro h1 hm; unfold fullBounds
    rw [list_getD_eq_getElem' blocks 0 defaultBlockSpec hm, (hget_left h1 hm).1]; simp [leftAncSpec]
  have hfb_right : ∀ (h2 : hasR = true) (hm : lOff + k < blocks.length),
      fullBounds blocks ts (lOff + k) =
        (psiAngle C r0 k - psiAngle C r0 0, psiAngle C r0 k - psiAngle C r0 0) := by
    intro h2 hm; unfold fullBounds
    rw [list_getD_eq_getElem' blocks (lOff + k) defaultBlockSpec hm, (hget_right h2 hm).1, hpsi_core k le_rfl]
    have hne0 : lOff + k ≠ 0 := by omega
    simp only [rightAncSpec, hne0, ↓reduceIte]
  refine ⟨ts, ?_, ?_⟩
  · -- 1. `BoxContains (initBoxOfBlocks blocks) ts`:
    refine ⟨by simp [initBoxOfBlocks, hblen], fun m h1 h2 => ?_⟩
    have hm : m < blocks.length := by simp [initBoxOfBlocks] at h1; exact h1
    simp only [initBoxOfBlocks, List.getElem_map]
    rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨hb0, ht0⟩ := hget_left h1' hm; rw [hb0, ht0]; simp [leftAncSpec]
    · obtain ⟨hbR, htR⟩ := hget_right h2' hm; rw [hbR, htR]; simp [rightAncSpec]
    · obtain ⟨hb, ht_eq⟩ := hget_core t ht hm; rw [hb, ht_eq]; exact (hmatch t ht).2.2.2.1
  · -- 2. `RealizedWindow C i₀ off blocks ts baseAngle`:
    refine ⟨hblen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `hanc_ends`:
      intro m hm hanc
      rcases hm_cases m hm with ⟨_, rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · exact Or.inl rfl
      · right; simp [hblocks_len, h2']
      · rw [(hget_core t ht hm).1] at hanc; exact Bool.noConfusion (hanc.symm.trans (hmatch t ht).1)
    · -- `hdMin`:
      intro m hm
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hget_left h1' hm).1]; dsimp only [leftAncSpec, off]
        simp [hhasL_iff.mp h1', winOff]
      · rw [(hget_right h2' hm).1, hoff_core k le_rfl, hoff_right]; simp [rightAncSpec]
      · rw [(hget_core t ht hm).1, hoff_core t (by omega), show lOff + t + 1 = lOff + (t + 1) by omega,
            hoff_core (t + 1) (by omega)]
        have hdm := (hmatch t ht).2.2.1
        change lOff + winOff C r0 t + _ ≤ lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t))
        omega
    · -- `hdMin_pos`:
      intro m hm
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hget_left h1' hm).1]; simp [leftAncSpec]
      · rw [(hget_right h2' hm).1]; simp [rightAncSpec]
      · rw [(hget_core t ht hm).1]; exact (hmatch t ht).2.1
    · -- `hanc_len`:
      intro m hm hanc
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨_, rfl⟩ | ⟨t, ht, rfl⟩
      · dsimp only [off]; simp [hhasL_iff.mp h1', winOff]
      · rw [hoff_core k le_rfl, hoff_right]
      · rw [(hget_core t ht hm).1] at hanc; exact Bool.noConfusion (hanc.symm.trans (hmatch t ht).1)
    · -- `hanc_not_m1`:
      intro m hm hanc
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hget_left h1' hm).1]; rfl
      · rw [(hget_right h2' hm).1]; rfl
      · rw [(hget_core t ht hm).1] at hanc; exact Bool.noConfusion (hanc.symm.trans (hmatch t ht).1)
    · -- `hm1_len`:
      intro m hm hm1
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hget_left h1' hm).1] at hm1; simp [leftAncSpec] at hm1
      · rw [(hget_right h2' hm).1] at hm1; simp [rightAncSpec] at hm1
      · rw [(hget_core t ht hm).1] at hm1
        have hl1 := (hmatch t ht).2.2.2.2.1 hm1
        rw [hoff_core t (by omega), show lOff + t + 1 = lOff + (t + 1) by omega, hoff_core (t + 1) (by omega)]
        change lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)) = lOff + winOff C r0 t + 1
        omega
    · -- `hmono`:
      intro m hm e₁ e₂ h1e h12 h2e
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨_, rfl⟩ | ⟨t, ht, rfl⟩
      · have ho0 : off 0 = 0 := by simp [off, hhasL_iff.mp h1']
        have ho1 : off 1 = 1 := by simp [off, hhasL_iff.mp h1', winOff]
        rw [ho0] at h1e; rw [show (0 : Nat) + 1 = 1 from rfl, ho1] at h2e
        have heq : e₁ = e₂ := by omega
        rw [heq]
      · rw [hoff_core k le_rfl] at h1e; rw [hoff_right] at h2e
        have heq : e₁ = e₂ := by omega
        rw [heq]
      · rw [hoff_core t (by omega)] at h1e
        rw [show lOff + t + 1 = lOff + (t + 1) by omega, hoff_core (t + 1) (by omega)] at h2e
        change e₂ < lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)) at h2e
        set r := cycShift (numIntervals_pos C) r0 t
        set k₁ := e₁ - (lOff + winOff C r0 t)
        set k₂ := e₂ - (lOff + winOff C r0 t)
        have hanti := walkAngle_interval_antitone C r (k₁ := k₁) (k₂ := k₂) (by omega) (by omega)
        have hd1 := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 t) k₁
        have hd2 := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 t) k₂
        rw [shiftVert_winOff C r0 t] at hd1 hd2
        have hw1 := hwa_core (winOff C r0 t + k₁)
        have hw2 := hwa_core (winOff C r0 t + k₂)
        rw [show lOff + (winOff C r0 t + k₁) = e₁ by omega] at hw1
        rw [show lOff + (winOff C r0 t + k₂) = e₂ by omega] at hw2
        linarith
    · -- `hmem`:
      intro m hm e he1 he2
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · have ho0 : off 0 = 0 := by simp [off, hhasL_iff.mp h1']
        have ho1 : off 1 = 1 := by simp [off, hhasL_iff.mp h1', winOff]
        rw [ho0] at he1; rw [show (0 : Nat) + 1 = 1 from rfl, ho1] at he2
        have he0 : e = 0 := by omega
        subst he0; rw [hfb_left h1' hm]
        have hdiff := walkAngle_la_tri4_diff C r0 (hla_tri (hhasL_iff.mp h1'))
        dsimp only [i₀, baseAngle]; simp only [hhasL_iff.mp h1', ↓reduceIte]
        constructor <;> linarith
      · rw [hoff_core k le_rfl] at he1; rw [hoff_right] at he2
        have he_eq : e = lOff + winOff C r0 k := by omega
        subst he_eq; rw [hfb_right h2' hm]
        have hwa := hwa_core (winOff C r0 k)
        have hra_eq := walkAngle_ra_tri4_eq C r0 k (hra_tri (hhasR_iff.mp h2'))
        constructor <;> linarith
      · rw [hoff_core t (by omega)] at he1
        rw [show lOff + t + 1 = lOff + (t + 1) by omega, hoff_core (t + 1) (by omega)] at he2
        change e < lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)) at he2
        set ke := e - (lOff + winOff C r0 t)
        obtain ⟨hm_lo, hm_hi⟩ := walkAngle_interval_mem_psi C r0 t (k := ke) (by omega)
        have hwa := hwa_core (winOff C r0 t + ke)
        rw [show lOff + (winOff C r0 t + ke) = e by omega] at hwa
        rw [hfb_core t ht]; dsimp only; constructor <;> linarith
    · -- `hfirst_tri`:
      intro m hm htr
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · have ho0 : off 0 = 0 := by simp [off, hhasL_iff.mp h1']
        rw [ho0, hfb_left h1' hm]
        have hdiff := walkAngle_la_tri4_diff C r0 (hla_tri (hhasL_iff.mp h1'))
        dsimp only [i₀, baseAngle]; simp only [hhasL_iff.mp h1', ↓reduceIte]; linarith
      · rw [hoff_core k le_rfl, hfb_right h2' hm]
        have hwa := hwa_core (winOff C r0 k)
        have hra_eq := walkAngle_ra_tri4_eq C r0 k (hra_tri (hhasR_iff.mp h2'))
        linarith
      · rw [(hget_core t ht hm).1] at htr
        have ht0 : (nodeGeom (nodes[t]'ht)).t0 = true := htr.resolve_right (by simp [(hmatch t ht).1])
        have htri := (hmatch t ht).2.2.2.2.2.1 ht0
        rw [hoff_core t (by omega), hfb_core t ht]
        have hwa := hwa_core (winOff C r0 t)
        have hf := walkAngle_first_eq_psi_of_tri C r0 t htri
        linarith
    · -- `hlast_tri`:
      intro m hm htr
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · have ho1 : off 1 = 1 := by simp [off, hhasL_iff.mp h1', winOff]
        rw [ho1, hfb_left h1' hm]
        have hdiff := walkAngle_la_tri4_diff C r0 (hla_tri (hhasL_iff.mp h1'))
        dsimp only [i₀, baseAngle]; simp only [hhasL_iff.mp h1', ↓reduceIte]; linarith
      · rw [hoff_right, show lOff + winOff C r0 k + 1 - 1 = lOff + winOff C r0 k by omega, hfb_right h2' hm]
        have hwa := hwa_core (winOff C r0 k)
        have hra_eq := walkAngle_ra_tri4_eq C r0 k (hra_tri (hhasR_iff.mp h2'))
        linarith
      · rw [(hget_core t ht hm).1] at htr
        have htL : (nodeGeom (nodes[t]'ht)).tL = true := htr.resolve_right (by simp [(hmatch t ht).1])
        have htri := (hmatch t ht).2.2.2.2.2.2.2.1 htL
        have hnext_eq : cycShift (numIntervals_pos C) r0 (t + 1) =
            cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t) := by
          rw [← cycShift_add (numIntervals_pos C) r0 t 1, ← cycNext_eq_cycShift_one (numIntervals_pos C)]
        rw [← hnext_eq] at htri
        rw [show lOff + t + 1 = lOff + (t + 1) by omega, hoff_core (t + 1) (by omega), hfb_core t ht]
        have hlen_pos := intLen_pos C (cycShift (numIntervals_pos C) r0 t)
        have hwa := hwa_core (winOff C r0 t + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
        have hl := walkAngle_last_eq_psi_sub_of_tri C r0 t htri
        have hidx_eq : lOff + winOff C r0 (t + 1) - 1 =
            lOff + (winOff C r0 t + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)) := by
          change lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)) - 1 = _; omega
        rw [hidx_eq]; linarith
    · -- `hnonTri_start`:
      intro m hm ht0 hanc hm1 e he1 he2 htri_e
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hget_left h1' hm).1] at hanc; simp [leftAncSpec] at hanc
      · rw [(hget_right h2' hm).1] at hanc; simp [rightAncSpec] at hanc
      · rw [(hget_core t ht hm).1] at ht0 hm1
        have hnt := (hmatch t ht).2.2.2.2.2.2.1 ht0 hm1
        rw [hoff_core t (by omega)] at he1
        rw [show lOff + t + 1 = lOff + (t + 1) by omega, hoff_core (t + 1) (by omega)] at he2
        change e < lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)) at he2
        set ke := e - (lOff + winOff C r0 t)
        have hke_pos : 1 ≤ ke := by
          by_contra h0; have he_eq : e = lOff + winOff C r0 t := by omega
          rw [he_eq, hsh_core, shiftVert_winOff] at htri_e; exact hnt htri_e
        have hdrop := nonTri_start_edges_le_psi_sub C r0 t hnt hke_pos (by omega)
        have hwa := hwa_core (winOff C r0 t + ke)
        rw [show lOff + (winOff C r0 t + ke) = e by omega] at hwa
        rw [hfb_core t ht]; linarith
    · -- `hnonTri_end`:
      intro m hm htL hanc hm1 e he1 he2 htri_e
      rcases hm_cases m hm with ⟨h1', rfl⟩ | ⟨h2', rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hget_left h1' hm).1] at hanc; simp [leftAncSpec] at hanc
      · rw [(hget_right h2' hm).1] at hanc; simp [rightAncSpec] at hanc
      · rw [(hget_core t ht hm).1] at htL hm1
        have hnt := (hmatch t ht).2.2.2.2.2.2.2.2 htL hm1
        have hnext_eq : cycShift (numIntervals_pos C) r0 (t + 1) =
            cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t) := by
          rw [← cycShift_add (numIntervals_pos C) r0 t 1, ← cycNext_eq_cycShift_one (numIntervals_pos C)]
        rw [← hnext_eq] at hnt
        rw [hoff_core t (by omega)] at he1
        rw [show lOff + t + 1 = lOff + (t + 1) by omega, hoff_core (t + 1) (by omega)] at he2
        change e < lOff + (winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)) at he2
        set ke := e - (lOff + winOff C r0 t)
        have hke_lt : ke + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) := by
          by_contra hge
          have he_eq : e = lOff + (winOff C r0 t + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)) := by omega
          rw [he_eq, hsh_core] at htri_e
          have hsh_last : shiftVert C (deg3Idx C r0) (winOff C r0 t + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)) =
              C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
            have h1 := shiftVert_next C (deg3Idx C r0) (winOff C r0 t + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
            have hlen_pos := intLen_pos C (cycShift (numIntervals_pos C) r0 t)
            have h2 : winOff C r0 t + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) + 1 = winOff C r0 (t + 1) := by
              change _ = winOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t); omega
            rw [h2, shiftVert_winOff] at h1
            rw [← h1, C.poly.prev_next]
          rw [hsh_last] at htri_e; exact hnt htri_e
        have hrise := nonTri_end_edges_ge_psi_add C r0 t hnt hke_lt
        have hwa := hwa_core (winOff C r0 t + ke)
        rw [show lOff + (winOff C r0 t + ke) = e by omega] at hwa
        rw [hfb_core t ht]; linarith

end Erdos1066.Lower19_72.OuterChordWindow
