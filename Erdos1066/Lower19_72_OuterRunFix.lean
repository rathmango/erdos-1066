module

public import Erdos1066.Lower19_72_OuterIntervalDP
public import Erdos1066.Lower19_72_OuterChordApply
public import Erdos1066.Lower19_72_OuterPrefixDAG
public import Erdos1066.Lower19_72_OuterCertVerifier

@[expose] public section

/-!
# Zero-Cutoff Clean-Run Fixed-Point Runner & Window Non-Chord Wiring (`19 / 72`)

Zero-`sorry`, zero-`native_decide` bridge layer connecting:
1. **Arbitrary-Length (`∀ L ∈ ℕ`) `CAP`-Clamped `DP10` Fixed-Point Runner (`outer_runFix_cov`):**
   Pure-kernel fixed-point edge checker `checkFixEdge` (`DP10.leShiftBool 0`) proving
   `RunFrontierCov` + `SoundPool10` across ANY run length `L ∈ ℕ` with ZERO finite length cutoff,
   together with length-independent exits into `SoundPool13` (`outer_runFix_to_frontier_cov`),
   `SoundPool6` (`outer_runFix_to_open6_cov`), and single-interval `ra = none` refutation
   (`outer_runFix_refute_none`) eliminating every run longer than `D_max`.
2. **Window Non-Chord Abstraction (`WindowChordFree`, `WindowOwned`, `windowChordFree_of_ruleChordCert`):**
   Wraps `OuterChordApply.ruleChordCert_pair_dist_gt_one` into reusable inter-block separation and
   freshness lemmas (`y ∉ F.proc`, `dist x y ≠ 1`, `x ≠ y`) for every selectable vertex `y` in
   block `j` against every previously processed vertex `x ∈ F.proc` owned by blocks `i < j`.
-/

namespace Erdos1066.Lower19_72.OuterRunFix

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply

/-! ## Section 1: Pure-Kernel Zero-Cutoff `DP10` Fixed-Point Checker (`∀ L ∈ ℕ`) -/

/-- Exact bundle of column-step flags for `DP10.stepCol` / `RunColStep`. -/
structure RunColParams where
  stKm1Is3  : Bool
  tKm2Ex    : Bool
  tEx       : Bool
  uS        : Bool
  uR        : Bool
  sKm2Op    : Bool
  sKm1Op    : Bool
  rKm1Op    : Bool
  rKOp      : Bool
  closeTNow : Bool
  te        : Nat
  qExtK     : Nat
  deriving DecidableEq, Repr

/-- Apply `DP10.stepCol` with bundled `RunColParams`. -/
def stepColP (p : RunColParams) (d : DP10) : DP10 :=
  DP10.stepCol p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK d

/-- Pure-kernel fixed-point transition check between control states `c₁ → c₂`:
every `d ∈ poolAt c₁`, after `stepColP p`, is pointwise dominated by some `w ∈ poolAt c₂`. -/
def checkFixEdge (poolAt : Nat → List DP10) (c₁ c₂ : Nat) (p : RunColParams) : Bool :=
  (poolAt c₁).all fun d =>
    (poolAt c₂).any fun w => DP10.leShiftBool 0 w (stepColP p d)

/-- Soundness of one `checkFixEdge` step on `SoundPool10`. -/
theorem soundPool10_of_checkFixEdge {M : MinimalCounterexample19_72}
    {F : RunFrontier M} {p : RunColParams}
    (S : RunColStep F p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    {poolAt : Nat → List DP10} {c₁ c₂ : Nat}
    (hP : SoundPool10 F (poolAt c₁))
    (hchk : checkFixEdge poolAt c₁ c₂ p = true) :
    SoundPool10 S.nextFrontier (poolAt c₂) := by
  obtain ⟨d, hd_mem, hd_snd⟩ := hP
  have hany := List.all_eq_true.mp hchk d hd_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp hany
  have hstep : SoundDP10 S.nextFrontier (stepColP p d) := SoundDP10.stepCol S hd_snd
  have hw_shift : SoundDP10 S.nextFrontier (DP10.shift 0 w) :=
    SoundDP10.of_leShiftBool hle hstep
  have hshift0 : DP10.shift 0 w = w := by simp [DP10.shift]
  rw [hshift0] at hw_shift
  exact ⟨w, hw_mem, hw_shift⟩

/-- **Arbitrary-Length (`∀ L ∈ ℕ`) Fixed-Point Run Runner (`outer_runFix_cov`):**
Advances `(RunFrontierCov, SoundPool10)` along ANY `L : ℕ` consecutive clean-run columns whose
control-state trajectory `ctrl` satisfies `checkFixEdge = true` at every step — ZERO length cutoff! -/
theorem outer_runFix_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (poolAt : Nat → List DP10) (L : Nat)
    (F : Nat → RunFrontier M) (ctrl : Nat → Nat) (p : Nat → RunColParams)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) (poolAt (ctrl 0)))
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (p t).stKm1Is3 (p t).tKm2Ex (p t).tEx (p t).uS (p t).uR
        (p t).sKm2Op (p t).sKm1Op (p t).rKm1Op (p t).rKOp (p t).closeTNow (p t).te (p t).qExtK,
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hchk : ∀ t < L, checkFixEdge poolAt (ctrl t) (ctrl (t + 1)) (p t) = true) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧ SoundPool10 (F L) (poolAt (ctrl L)) := by
  apply outer_runCols_cov C i0 L F (fun t => poolAt (ctrl t)) hcov0 hP0
  intro t ht hcovt hPt
  obtain ⟨S, hSF, hpres⟩ := hstep t ht
  refine ⟨hpres hcovt, ?_⟩
  rw [← hSF]
  exact soundPool10_of_checkFixEdge S hPt (hchk t ht)

/-- **Length-Independent Exit to `SoundPool13` (`outer_runFix_to_frontier_cov`):**
Composes `outer_runFix_cov` with a pure-kernel exit domination check into `P_exit : List DP13`
for **EVERY `L ∈ ℕ`**! -/
theorem outer_runFix_to_frontier_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (poolAt : Nat → List DP10) (L : Nat)
    (F : Nat → RunFrontier M) (ctrl : Nat → Nat) (p : Nat → RunColParams)
    (F_end : Frontier M) (P_exit : List DP13)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) (end_ext : Nat)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) (poolAt (ctrl 0)))
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (p t).stKm1Is3 (p t).tKm2Ex (p t).tEx (p t).uS (p t).uR
        (p t).sKm2Op (p t).sKm1Op (p t).rKm1Op (p t).rKOp (p t).closeTNow (p t).te (p t).qExtK,
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hchk : ∀ t < L, checkFixEdge poolAt (ctrl t) (ctrl (t + 1)) (p t) = true)
    (hexit_chk : (poolAt (ctrl L)).all (fun d =>
      P_exit.any (fun w =>
        DP13.leBool w (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d))) = true)
    (hextract : ∀ d, SoundDP10 (F L) d →
      SoundDP13 F_end (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d)) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧ SoundPool13 F_end P_exit := by
  obtain ⟨hcovL, ⟨d, hd_mem, hd_snd⟩⟩ := outer_runFix_cov C i0 poolAt L F ctrl p hcov0 hP0 hstep hchk
  have hany := List.all_eq_true.mp hexit_chk d hd_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp hany
  exact ⟨hcovL, w, hw_mem, SoundDP13.mono_leBool hle (hextract d hd_snd)⟩

/-- **Length-Independent Exit to `SoundPool6` (`outer_runFix_to_open6_cov`):**
Composes `outer_runFix_cov` with a pure-kernel exit domination check into `P_exit : List DP6`
for **EVERY `L ∈ ℕ`**! -/
theorem outer_runFix_to_open6_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (poolAt : Nat → List DP10) (L : Nat)
    (F : Nat → RunFrontier M) (ctrl : Nat → Nat) (p : Nat → RunColParams)
    (F_open : Open6Frontier M false) (P_exit : List DP6)
    (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) (poolAt (ctrl 0)))
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (p t).stKm1Is3 (p t).tKm2Ex (p t).tEx (p t).uS (p t).uR
        (p t).sKm2Op (p t).sKm1Op (p t).rKm1Op (p t).rKOp (p t).closeTNow (p t).te (p t).qExtK,
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hchk : ∀ t < L, checkFixEdge poolAt (ctrl t) (ctrl (t + 1)) (p t) = true)
    (hexit_chk : (poolAt (ctrl L)).all (fun d =>
      P_exit.any (fun w =>
        DP6.leBool w (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d))) = true)
    (hextract : ∀ d, SoundDP10 (F L) d →
      SoundDP6 F_open (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d)) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧ SoundPool6 F_open P_exit := by
  obtain ⟨hcovL, ⟨d, hd_mem, hd_snd⟩⟩ := outer_runFix_cov C i0 poolAt L F ctrl p hcov0 hP0 hstep hchk
  have hany := List.all_eq_true.mp hexit_chk d hd_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp hany
  exact ⟨hcovL, w, hw_mem, SoundDP6.mono_leBool hle (hextract d hd_snd)⟩

/-- **Single-Interval `ra = none` Refutation Helper (`outer_runFix_refute_none`):**
Immediately derives `False` whenever a verified fixed-point exit pool `P_exit : List DP13`
closes to `≥ 0` at `ra = none` (eliminating ALL lengths `L > D_max` on `MinimalCounterexample19_72`!). -/
theorem outer_runFix_refute_none {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F_end : Frontier M} {tL : Bool} {P_exit : List DP13}
    (hcov : JuncCov C (deg3Idx C rEnd) tL (.std F_end))
    (hP : SoundPool13 F_end P_exit)
    (hclose : closeJuncPoolNonNeg (.std P_exit) tL 0 = true) :
    False :=
  outer_closeJunc_none C rEnd hcov (P := .std P_exit) hP (fun _ h => by cases h) (fun _ h => by cases h) hclose

/-! ## Section 2: Window Non-Chord Abstraction & Inter-Block Freshness/Separation -/

/-- Window-level inter-block chord-freeness predicate matching `ruleChordCert_pair_dist_gt_one`. -/
def WindowChordFree {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat) (blocks : List GeomBlockSpec) : Prop :=
  ∀ {i j : Nat} (hij : i < j) (hj : j < blocks.length) {kL kR : EndKind} {x y : Plane},
    LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'(by omega)) kL x →
    RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y →
    NonModeledPair blocks i j kL kR →
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y

/-- Construct `WindowChordFree` directly from a pure-kernel `checkRuleChordCert = true` proof! -/
theorem windowChordFree_of_ruleChordCert {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (rule : RuleSpec) (certs : List PairCert)
    (hnodes_pos : 1 ≤ rule.nodes.length)
    (hchk : checkRuleChordCert nodeGeom rule certs = true)
    (hmatch : ∀ t (ht : t < rule.nodes.length),
      IntervalMatchesGeom C (nodeGeom (rule.nodes[t]'ht)) (cycShift (numIntervals_pos C) r0 t))
    (hla_tri : rule.la = 1 → isTriEdge M.X C (C.poly.prev (deg3Idx C r0)))
    (hra_tri : rule.ra = 1 → isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let i₀ : Fin C.poly.verts.length :=
      if rule.la = 1 then C.poly.prev (deg3Idx C r0) else deg3Idx C r0
    let off : Nat → Nat :=
      if rule.la = 1 then
        fun m => match m with
          | 0 => 0
          | m' + 1 => if m' ≤ rule.nodes.length then 1 + winOff C r0 m' else 2 + winOff C r0 rule.nodes.length
      else
        fun m => if m ≤ rule.nodes.length then winOff C r0 m else 1 + winOff C r0 rule.nodes.length
    WindowChordFree C i₀ off blocks :=
  ruleChordCert_pair_dist_gt_one C nodeGeom r0 rule certs hnodes_pos hchk hmatch hla_tri hra_tri

/-- Ownership invariant for a set `S : Finset Plane` of processed vertices before block `j`:
every `x ∈ S` is either the shared junction boundary vertex `v (off j)` (if `allowJunc`),
or a `LeftEndpoint` `(i, kL)` of some strictly earlier block `i < j`! -/
def OwnedBefore {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat) (blocks : List GeomBlockSpec)
    (j : Nat) (S : Finset Plane) : Prop :=
  ∀ x ∈ S,
    x = C.poly.v (shiftVert C i₀ (off j)) ∨
    ∃ (i : Nat) (_hi : i < j) (hbl : i < blocks.length) (kL : EndKind),
      LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'hbl) kL x

/-- Universal inter-block separation from `WindowChordFree` + `OwnedBefore`:
for ANY right-block selectable vertex `y` (`RightEndpoint` at `(j, kR)`), every `x ∈ S` owned
before block `j` — except `x = v (off j)` or an explicitly modeled `(i, kL, kR)` pair —
satisfies `1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`! -/
theorem dist_gt_one_of_ownedBefore {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat} {blocks : List GeomBlockSpec}
    {j : Nat} (hj : j < blocks.length) {S : Finset Plane}
    (hcf : WindowChordFree C i₀ off blocks)
    (hown : OwnedBefore C i₀ off blocks j S)
    {kR : EndKind} {y : Plane}
    (hy : RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y)
    {x : Plane} (hxS : x ∈ S)
    (hne_junc : x ≠ C.poly.v (shiftVert C i₀ (off j)))
    (hnm_all : ∀ (i : Nat) (_hij : i < j) (hbl : i < blocks.length) (kL : EndKind),
      LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'hbl) kL x →
      NonModeledPair blocks i j kL kR) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
  rcases hown x hxS with hxJ | ⟨i, hij, hbl, kL, hxL⟩
  · exact absurd hxJ hne_junc
  · exact hcf hij hj hxL hy (hnm_all i hij hbl kL hxL)

/-- Specialization for `.deep` right-block endpoints (`pDeep`, `qDeep`, `tApex`, `u_5`, `w_A`, `w_B`)
on a non-anchor, non-`M1` block `j`: `NonModeledPair blocks i j kL .deep` holds AUTOMATICALLY for
EVERY earlier block `i < j` and EVERY non-shared `kL` (i.e., `kL = .q0` only requires the block-`i`
`q0` not to be shared with block `i + 1` when `i + 2 ≤ j`, which holds automatically whenever `x` is
not the shared `q0` of a `tri–tri` junction)! -/
lemma nonModeledPair_deep_right {blocks : List GeomBlockSpec} {i j : Nat}
    (hij : i < j) (hj : j < blocks.length)
    (hnotM1_j : (blocks[j]'hj).isM1 = false)
    {kL : EndKind}
    (hq0_adj : j = i + 1 →
      let bL := blocks.getD i defaultBlockSpec
      let bR := blocks.getD j defaultBlockSpec
      (bL.isAnc = true ∧ bR.t0 = true) ∨ (bR.isAnc = true ∧ bL.tL = true) ∨
      ((!bL.isAnc) = true ∧ (!bR.isAnc) = true ∧ bL.tL = true ∧ bR.t0 = true) →
      kL ≠ .q0)
    (hq0_unshared : i + 2 ≤ j → kL = .q0 →
      let bL := blocks.getD i defaultBlockSpec
      let bNext := blocks.getD (i + 1) defaultBlockSpec
      (bL.isAnc = true ∧ (!bL.tL) = true) ∨
      ((!bL.isAnc) = true ∧ bL.tL = true ∧ (!bNext.t0) = true))
    (hm1_adj : j = i + 1 → (blocks[i]'(by omega)).isM1 = true → kL = .p1) :
    NonModeledPair blocks i j kL .deep := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hbj : blocks.getD j defaultBlockSpec = blocks[j]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  by_cases hadj : j = i + 1
  · subst hadj
    simp only [↓reduceIte, hbi, hbj, hnotM1_j]
    cases hmL : (blocks[i]'(by omega)).isM1
    · simp only [Bool.not_false, and_self, ↓reduceIte]
      split_ifs with htr
      · refine ⟨?_, by decide⟩
        apply hq0_adj rfl
        simpa only [hbi, hbj] using htr
      · simp
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, false_and, and_false, true_and, ↓reduceIte]
      exact ⟨hm1_adj rfl hmL, trivial⟩
  · have hge2 : i + 2 ≤ j := by omega
    simp only [hadj, ↓reduceIte]
    split_ifs with h3
    · intro h; cases h.2
    · exact ⟨fun hq => hq0_unshared hge2 hq, fun h => by cases h⟩

/-- Clean `OwnedBefore` monotonicity when inserting a vertex owned by block `i < j`. -/
lemma ownedBefore_insert {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat} {blocks : List GeomBlockSpec}
    {j : Nat} {S : Finset Plane} {x : Plane}
    (hown : OwnedBefore C i₀ off blocks j S)
    (hx : x = C.poly.v (shiftVert C i₀ (off j)) ∨
      ∃ (i : Nat) (_hi : i < j) (hbl : i < blocks.length) (kL : EndKind),
        LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'hbl) kL x) :
    OwnedBefore C i₀ off blocks j (insert x S) := by
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hzS
  · exact hx
  · exact hown z hzS

/-- `OwnedBefore` holds trivially for `∅`. -/
lemma ownedBefore_empty {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat) (blocks : List GeomBlockSpec) (j : Nat) :
    OwnedBefore C i₀ off blocks j ∅ :=
  fun _ hx => (Finset.notMem_empty _ hx).elim

/-- Advance `OwnedBefore` from block `j` to block `j + 1`: every vertex previously owned before `j`
is still owned before `j + 1`, and the old junction vertex `v (off j)` becomes `.p1` of block `j - 1`
(or `.pDeep (off j)` of block `j` if `off j + 2 ≤ off (j + 1)` and block `j` is non-anc, non-M1)! -/
lemma ownedBefore_step_of_mem {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat} {blocks : List GeomBlockSpec}
    {j : Nat} (hj : j < blocks.length) {S : Finset Plane}
    (hown : OwnedBefore C i₀ off blocks j S)
    (hjunc : C.poly.v (shiftVert C i₀ (off j)) ∈ S →
      ∃ (kL : EndKind), LeftEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kL
        (C.poly.v (shiftVert C i₀ (off j)))) :
    OwnedBefore C i₀ off blocks (j + 1) S := by
  intro x hxS
  rcases hown x hxS with rfl | ⟨i, hi, hbl, kL, hxL⟩
  · obtain ⟨kL, hkL⟩ := hjunc hxS
    exact Or.inr ⟨j, Nat.lt_succ_self j, hj, kL, hkL⟩
  · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hbl, kL, hxL⟩

end Erdos1066.Lower19_72.OuterRunFix
