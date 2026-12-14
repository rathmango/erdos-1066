module

public import Erdos1066.Lower19_72_OuterChordWindow

@[expose] public section

/-!
# Rule-Level Continuum Chord Certificate Application on `OuterBoundary M.X` (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric bridge turning pure-kernel `checkRuleChordCert = true`
directly into **`1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`** for EVERY non-modeled pair `(x, y)` of
selectable vertices `{p, q, t, u_5, w_A, w_B}` (including virtual `la/ra = tri4` anchors) across
ANY rule window on `C : OuterBoundary M.X`:

1. **Section 1 (`EndKind`, `LeftEndpoint`, `RightEndpoint`, & Exact Projection Bounds):**
   `EndKind`-indexed inductive classification covering ALL selectable vertices `p, q, t, u_5, w_A, w_B`,
   proving exact `.optPhi` and `.triK2` projection lower bounds!
2. **Section 2 (`NonModeledPair`, `realPairCertified_dist_gt_one`, & `ruleChordCert_pair_dist_gt_one`):**
   Master geometric separation theorem proving `1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y` directly on
   `C : OuterBoundary M.X` for every non-modeled pair `(x, y)` from pure-kernel `checkRuleChordCert`.
-/

namespace Erdos1066.Lower19_72.OuterChordApply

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
open Erdos1066.Lower19_72.OuterGeomChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterM1ExactOffset
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow

private lemma dot2_neg_left (x w : Plane) : dot2 (-x) w = -dot2 x w := by
  unfold dot2; simp only [PiLp.neg_apply]; ring

/-! ## Section 1: `EndKind`-Indexed Endpoint Classification & Exact Projection Bounds -/

/-- Coarse endpoint tier: junction-adjacent boundary vertex `.p1`, junction-adjacent apex `.q0`,
or any strictly deeper vertex `.deep` (`pDeep`, `qDeep`, `tApex`, `u_5`, `w_A`, `w_B`). -/
inductive EndKind where
  | p1
  | q0
  | deep
  deriving DecidableEq

/-- Exact `EndKind`-indexed classification of EVERY selectable vertex `x` owned by left block `i` (`[aLo, aHi)`). -/
inductive LeftEndpoint {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (aLo aHi : Nat) (b : GeomBlockSpec) : EndKind → Plane → Prop where
  | p1 : aLo + 1 ≤ aHi → LeftEndpoint C i₀ aLo aHi b .p1 (C.poly.v (shiftVert C i₀ (aHi - 1)))
  | q0 : aLo + 1 ≤ aHi → (b.tL = true ∨ b.isAnc = true) →
      LeftEndpoint C i₀ aLo aHi b .q0
        (qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)))
  | pDeep (a : Nat) : aLo ≤ a → a + 2 ≤ aHi → b.isAnc = false → b.isM1 = false →
      LeftEndpoint C i₀ aLo aHi b .deep (C.poly.v (shiftVert C i₀ a))
  | qDeep (a : Nat) : aLo ≤ a → a + 2 ≤ aHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ a) →
      LeftEndpoint C i₀ aLo aHi b .deep
        (qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))))
  | tApex (a : Nat) : b.hasT = true → aLo ≤ a → a + 3 ≤ aHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ a) →
      isTriEdge M.X C (shiftVert C i₀ (a + 1)) →
      walkAngle C i₀ a - walkAngle C i₀ (a + 1) ≤ Real.pi / 3 →
      LeftEndpoint C i₀ aLo aHi b .deep
        (qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
         qInt (C.poly.v (shiftVert C i₀ (a + 1))) (C.poly.v (shiftVert C i₀ (a + 2))) -
         C.poly.v (shiftVert C i₀ (a + 1)))
  | intNbTri (c eL : Nat) (γ : ℝ) (u : Plane) :
      aLo < c → c < aHi → aLo ≤ eL → eL < c → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ eL) →
      isTriEdge M.X C (shiftVert C i₀ c) →
      u = C.poly.v (shiftVert C i₀ c) + uVec γ →
      walkAngle C i₀ c + 2 * Real.pi / 3 ≤ γ →
      γ ≤ walkAngle C i₀ eL + Real.pi / 3 →
      LeftEndpoint C i₀ aLo aHi b .deep u
  | intNbMidNt (c eL eR : Nat) (γ : ℝ) (u : Plane) :
      aLo < c → c + 1 < aHi → aLo ≤ eL → eL < c → c < eR → eR < aHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ eL) →
      isTriEdge M.X C (shiftVert C i₀ eR) →
      u = C.poly.v (shiftVert C i₀ c) + uVec γ →
      walkAngle C i₀ c + Real.pi / 3 ≤ γ →
      walkAngle C i₀ eR + 2 * Real.pi / 3 ≤ γ →
      γ ≤ walkAngle C i₀ eL + Real.pi / 3 →
      LeftEndpoint C i₀ aLo aHi b .deep u

/-- Exact `EndKind`-indexed classification of EVERY selectable vertex `y` owned by right block `j` (`[bLo, bHi)`). -/
inductive RightEndpoint {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (bLo bHi : Nat) (b : GeomBlockSpec) : EndKind → Plane → Prop where
  | p1 : bLo + 1 ≤ bHi → RightEndpoint C i₀ bLo bHi b .p1 (C.poly.v (shiftVert C i₀ (bLo + 1)))
  | q0 : bLo + 1 ≤ bHi → (b.t0 = true ∨ b.isAnc = true) →
      RightEndpoint C i₀ bLo bHi b .q0
        (qInt (C.poly.v (shiftVert C i₀ bLo)) (C.poly.v (shiftVert C i₀ (bLo + 1))))
  | pDeep (p : Nat) : bLo + 2 ≤ p → p ≤ bHi → b.isAnc = false → b.isM1 = false →
      RightEndpoint C i₀ bLo bHi b .deep (C.poly.v (shiftVert C i₀ p))
  | qDeep (p : Nat) : bLo + 1 ≤ p → p + 1 ≤ bHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ p) →
      RightEndpoint C i₀ bLo bHi b .deep
        (qInt (C.poly.v (shiftVert C i₀ p)) (C.poly.v (shiftVert C i₀ (p + 1))))
  | tApex (p : Nat) : b.hasT = true → bLo + 1 ≤ p → p + 2 ≤ bHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ p) →
      isTriEdge M.X C (shiftVert C i₀ (p + 1)) →
      walkAngle C i₀ p - walkAngle C i₀ (p + 1) ≤ Real.pi / 3 →
      RightEndpoint C i₀ bLo bHi b .deep
        (qInt (C.poly.v (shiftVert C i₀ p)) (C.poly.v (shiftVert C i₀ (p + 1))) +
         qInt (C.poly.v (shiftVert C i₀ (p + 1))) (C.poly.v (shiftVert C i₀ (p + 2))) -
         C.poly.v (shiftVert C i₀ (p + 1)))
  | intNbTri (c eR : Nat) (γ : ℝ) (u : Plane) :
      bLo < c → c < bHi → c ≤ eR → eR < bHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ (c - 1)) →
      isTriEdge M.X C (shiftVert C i₀ eR) →
      u = C.poly.v (shiftVert C i₀ c) + uVec γ →
      walkAngle C i₀ eR + 2 * Real.pi / 3 ≤ γ →
      γ ≤ walkAngle C i₀ (c - 1) + Real.pi / 3 →
      RightEndpoint C i₀ bLo bHi b .deep u
  | intNbMidNt (c eL eR : Nat) (γ : ℝ) (u : Plane) :
      bLo + 1 < c → c < bHi → bLo ≤ eL → eL < c - 1 → c ≤ eR → eR < bHi → b.isAnc = false → b.isM1 = false →
      isTriEdge M.X C (shiftVert C i₀ eL) →
      isTriEdge M.X C (shiftVert C i₀ eR) →
      u = C.poly.v (shiftVert C i₀ c) + uVec γ →
      walkAngle C i₀ eR + 2 * Real.pi / 3 ≤ γ →
      γ ≤ walkAngle C i₀ eL + Real.pi / 3 →
      γ ≤ walkAngle C i₀ (c - 1) + 2 * Real.pi / 3 →
      RightEndpoint C i₀ bLo bHi b .deep u

lemma LeftEndpoint.not_anc_m1_of_deep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .deep x) : b.isAnc = false ∧ b.isM1 = false := by
  cases hx <;> exact ⟨‹_›, ‹_›⟩

lemma LeftEndpoint.tri_of_q0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .q0 x) : b.tL = true ∨ b.isAnc = true := by
  cases hx; assumption

lemma RightEndpoint.not_anc_m1_of_deep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {bLo bHi : Nat} {b : GeomBlockSpec} {y : Plane}
    (hy : RightEndpoint C i₀ bLo bHi b .deep y) : b.isAnc = false ∧ b.isM1 = false := by
  cases hy <;> exact ⟨‹_›, ‹_›⟩

lemma RightEndpoint.tri_of_q0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {bLo bHi : Nat} {b : GeomBlockSpec} {y : Plane}
    (hy : RightEndpoint C i₀ bLo bHi b .q0 y) : b.t0 = true ∨ b.isAnc = true := by
  cases hy; assumption

/-- Universal `.optPhi` projection lower bound for ANY left endpoint `(kL, x)` in block `i`! -/
theorem leftEndpoint_optPhi_proj_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat}
    {blocks : List GeomBlockSpec} {ts : List ℝ} {baseAngle : ℝ}
    (hwin : RealizedWindow C i₀ off blocks ts baseAngle)
    {i : Nat} (hi : i < blocks.length)
    {phi ci eL cLq Lq0 : ℝ}
    (hcone : -(Real.pi / 2) ≤ (fullBounds blocks ts i).1 - phi ∧
      (fullBounds blocks ts i).2 - phi ≤ Real.pi / 2)
    (hci : ∀ θ, (fullBounds blocks ts i).1 ≤ θ → θ ≤ (fullBounds blocks ts i).2 →
      ci ≤ Real.cos (θ - phi))
    (heL_tri : (blocks[i]'hi).tL = true ∨ (blocks[i]'hi).isAnc = true →
      eL ≤ Real.cos ((fullBounds blocks ts i).1 - phi) ∧
      Lq0 ≤ Real.cos ((fullBounds blocks ts i).1 - Real.pi / 3 - phi))
    (heL_gen : ∀ θ, (fullBounds blocks ts i).1 ≤ θ → θ ≤ (fullBounds blocks ts i).2 →
      eL ≤ Real.cos (θ - phi) ∨ ((blocks[i]'hi).tL = true ∨ (blocks[i]'hi).isAnc = true))
    (hcLq : ∀ θ,
      (if (blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1
       then (fullBounds blocks ts i).1 else (fullBounds blocks ts i).1 + Real.pi / 3) ≤ θ →
      θ ≤ (fullBounds blocks ts i).2 →
      cLq ≤ Real.cos (θ - Real.pi / 3 - phi))
    {kL : EndKind} {x : Plane}
    (hx : LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'hi) kL x) :
    let φ := baseAngle + phi
    let L_deep2 := min (eL + ci) (min (eL + cLq) (if (blocks[i]'hi).hasT then eL + 2 * cLq else eL + cLq))
    let L_base := min eL (min (eL + cLq) (if (blocks[i]'hi).hasT then eL + 2 * cLq else eL + cLq))
    match kL with
    | .p1 => eL ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) ∧
             ci ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ)
    | .q0 => Lq0 ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ)
    | .deep => L_deep2 ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) ∧
               L_base ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) := by
  have hlen_pos : off i + 1 ≤ off (i + 1) := by
    have := hwin.hdMin i hi; have := hwin.hdMin_pos i hi; omega
  have hdev_ang : ∀ k, off i ≤ k → k < off (i + 1) →
      -(Real.pi / 2) ≤ walkAngle C i₀ k - (baseAngle + phi) ∧
      walkAngle C i₀ k - (baseAngle + phi) ≤ Real.pi / 2 := by
    intro k hk1 hk2; have hm := hwin.hmem i hi k hk1 hk2; constructor <;> linarith
  have heL_last : eL ≤ Real.cos (walkAngle C i₀ (off (i + 1) - 1) - (baseAngle + phi)) := by
    by_cases htr : (blocks[i]'hi).tL = true ∨ (blocks[i]'hi).isAnc = true
    · rw [hwin.hlast_tri i hi htr, show baseAngle + (fullBounds blocks ts i).1 - (baseAngle + phi) =
        (fullBounds blocks ts i).1 - phi by ring]
      exact (heL_tri htr).1
    · have hm := hwin.hmem i hi (off (i + 1) - 1) (by omega) (by omega)
      rcases heL_gen (walkAngle C i₀ (off (i + 1) - 1) - baseAngle) (by linarith) (by linarith) with h1 | h2
      · simpa [sub_sub] using h1
      · exact False.elim (htr h2)
  have hci_all : ∀ k, off i ≤ k → k < off (i + 1) →
      ci ≤ Real.cos (walkAngle C i₀ k - (baseAngle + phi)) := by
    intro k hk1 hk2; have hm := hwin.hmem i hi k hk1 hk2
    simpa [sub_sub] using hci (walkAngle C i₀ k - baseAngle) (by linarith) (by linarith)
  have hcLq_tri : ∀ k, off i ≤ k → k < off (i + 1) → isTriEdge M.X C (shiftVert C i₀ k) →
      cLq ≤ Real.cos (walkAngle C i₀ k - Real.pi / 3 - (baseAngle + phi)) := by
    intro k hk1 hk2 htri
    have hm := hwin.hmem i hi k hk1 hk2
    have hlo : (if (blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1
        then (fullBounds blocks ts i).1 else (fullBounds blocks ts i).1 + Real.pi / 3) ≤
        walkAngle C i₀ k - baseAngle := by
      by_cases hfl : ((blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1) = true
      · simp only [hfl, ↓reduceIte]; linarith
      · have hflf : ((blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1) = false :=
          Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hflf
        linarith [hwin.hnonTri_end i hi hflf.1.1 hflf.1.2 hflf.2 k hk1 hk2 htri]
    have hc := hcLq (walkAngle C i₀ k - baseAngle) hlo (by linarith)
    have hrw : walkAngle C i₀ k - baseAngle - Real.pi / 3 - phi =
        walkAngle C i₀ k - Real.pi / 3 - (baseAngle + phi) := by ring
    rwa [hrw] at hc
  cases hx with
  | p1 _ =>
    have hed := edge_uVec_eq C i₀ (off (i + 1) - 1)
    rw [show off (i + 1) - 1 + 1 = off (i + 1) by omega] at hed
    dsimp only; rw [hed, dot2_uVec_eq_cos]
    exact ⟨heL_last, hci_all (off (i + 1) - 1) (by omega) (by omega)⟩
  | q0 _ htr =>
    dsimp only
    have hq := left_q_diff_eq C i₀ (a := off (i + 1) - 1) (R := off (i + 1)) (by omega)
    rw [show off (i + 1) - 1 + 1 = off (i + 1) by omega, Finset.Ico_self, Finset.sum_empty, zero_sub] at hq
    rw [hq, dot2_neg_left, dot2_uVec_eq_cos]
    have hneg : -Real.cos (walkAngle C i₀ (off (i + 1) - 1) + 2 * Real.pi / 3 - (baseAngle + phi)) =
        Real.cos (walkAngle C i₀ (off (i + 1) - 1) - Real.pi / 3 - (baseAngle + phi)) := by
      rw [show walkAngle C i₀ (off (i + 1) - 1) + 2 * Real.pi / 3 - (baseAngle + phi) =
        (walkAngle C i₀ (off (i + 1) - 1) - Real.pi / 3 - (baseAngle + phi)) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
    rw [hneg, hwin.hlast_tri i hi htr]
    have hsub : baseAngle + (fullBounds blocks ts i).1 - Real.pi / 3 - (baseAngle + phi) =
        (fullBounds blocks ts i).1 - Real.pi / 3 - phi := by ring
    rw [hsub]; exact (heL_tri htr).2
  | pDeep a ha1 ha2 _ _ =>
    dsimp only
    rw [polyline_diff_eq_sum_Ico C i₀ (by omega), dot2_sum_left]
    have hsum_eq : (∑ k ∈ Finset.Ico a (off (i + 1)), dot2 (uVec (walkAngle C i₀ k)) (uVec (baseAngle + phi))) =
        ∑ k ∈ Finset.Ico a (off (i + 1)), Real.cos (walkAngle C i₀ k - (baseAngle + phi)) :=
      Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    rw [hsum_eq]
    have hsp1 : Finset.Ico a (off (i + 1)) = insert (off (i + 1) - 1) (Finset.Ico a (off (i + 1) - 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsp2 : Finset.Ico a (off (i + 1) - 1) = insert a (Finset.Ico (a + 1) (off (i + 1) - 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp)]
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico (a + 1) (off (i + 1) - 1), Real.cos (walkAngle C i₀ k - (baseAngle + phi)) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact Real.cos_nonneg_of_mem_Icc (hdev_ang k (by omega) (by omega))
    have hca := hci_all a ha1 (by omega)
    have hca0 : 0 ≤ Real.cos (walkAngle C i₀ a - (baseAngle + phi)) :=
      Real.cos_nonneg_of_mem_Icc (hdev_ang a ha1 (by omega))
    exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
  | qDeep a ha1 ha2 _ _ htri =>
    dsimp only
    have hq := left_q_proj_ge_end C i₀ ha2 le_rfl (fun k hk1 hk2 => hdev_ang k (by omega) hk2)
      (hcLq_tri a ha1 (by omega) htri)
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)⟩
  | tApex a hhasT ha1 ha2 _ _ htri1 htri2 _ =>
    dsimp only
    have ht := left_t_proj_ge_end C i₀ ha2 le_rfl (fun k hk1 hk2 => hdev_ang k (by omega) hk2)
      (hcLq_tri a ha1 (by omega) htri1) (hcLq_tri (a + 1) (by omega) (by omega) htri2)
    simp only [hhasT, ↓reduceIte]
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)⟩
  | intNbTri c eL' γ u hc1 hc2 he1 he2 _ _ htriL htriR hu hγlo hγhi =>
    dsimp only
    have hnb := left_interiorNb_proj_ge C i₀ (a := c) (R := off (i + 1)) (by omega) hu le_rfl
      (fun k hk1 hk2 => hdev_ang k (by omega) hk2)
    rw [Real.cos_pi_div_two, mul_zero, add_zero] at hnb
    have hneg : -Real.cos (γ - (baseAngle + phi)) = Real.cos (γ - Real.pi - (baseAngle + phi)) := by
      rw [show γ - (baseAngle + phi) = (γ - Real.pi - (baseAngle + phi)) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
    have hmL := hwin.hmem i hi eL' he1 (by omega)
    have hmR := hwin.hmem i hi c (by omega) hc2
    have hlo_c : (if (blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1
        then (fullBounds blocks ts i).1 else (fullBounds blocks ts i).1 + Real.pi / 3) ≤
        γ - 2 * Real.pi / 3 - baseAngle := by
      by_cases hfl : ((blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1) = true
      · simp only [hfl, ↓reduceIte]; linarith
      · have hflf : ((blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1) = false :=
          Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hflf
        linarith [hwin.hnonTri_end i hi hflf.1.1 hflf.1.2 hflf.2 c (by omega) hc2 htriR]
    have hc := hcLq (γ - 2 * Real.pi / 3 - baseAngle) hlo_c (by linarith)
    have hrw : γ - 2 * Real.pi / 3 - baseAngle - Real.pi / 3 - phi = γ - Real.pi - (baseAngle + phi) := by ring
    rw [hrw] at hc
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)⟩
  | intNbMidNt c eL' eR' γ u hc1 hc2 heL1 heL2 heR1 heR2 _ _ htriL htriR hu _ hγlo hγhi =>
    dsimp only
    have hnb := left_interiorNb_proj_ge C i₀ (a := c) (R := off (i + 1)) (by omega) hu le_rfl
      (fun k hk1 hk2 => hdev_ang k (by omega) hk2)
    rw [Real.cos_pi_div_two, mul_zero, add_zero] at hnb
    have hneg : -Real.cos (γ - (baseAngle + phi)) = Real.cos (γ - Real.pi - (baseAngle + phi)) := by
      rw [show γ - (baseAngle + phi) = (γ - Real.pi - (baseAngle + phi)) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
    have hmL := hwin.hmem i hi eL' heL1 (by omega)
    have hmR := hwin.hmem i hi eR' (by omega) heR2
    have hlo_c : (if (blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1
        then (fullBounds blocks ts i).1 else (fullBounds blocks ts i).1 + Real.pi / 3) ≤
        γ - 2 * Real.pi / 3 - baseAngle := by
      by_cases hfl : ((blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1) = true
      · simp only [hfl, ↓reduceIte]; linarith
      · have hflf : ((blocks[i]'hi).tL || (blocks[i]'hi).isAnc || (blocks[i]'hi).isM1) = false :=
          Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hflf
        linarith [hwin.hnonTri_end i hi hflf.1.1 hflf.1.2 hflf.2 eR' (by omega) heR2 htriR]
    have hc := hcLq (γ - 2 * Real.pi / 3 - baseAngle) hlo_c (by linarith)
    have hrw : γ - 2 * Real.pi / 3 - baseAngle - Real.pi / 3 - phi = γ - Real.pi - (baseAngle + phi) := by ring
    rw [hrw] at hc
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)⟩

/-- Universal `.optPhi` projection lower bound for ANY right endpoint `(kR, y)` in block `j`! -/
theorem rightEndpoint_optPhi_proj_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat}
    {blocks : List GeomBlockSpec} {ts : List ℝ} {baseAngle : ℝ}
    (hwin : RealizedWindow C i₀ off blocks ts baseAngle)
    {j : Nat} (hj : j < blocks.length)
    {phi cj eR cRq Rq0 : ℝ}
    (hcone : -(Real.pi / 2) ≤ (fullBounds blocks ts j).1 - phi ∧
      (fullBounds blocks ts j).2 - phi ≤ Real.pi / 2)
    (hcj : ∀ θ, (fullBounds blocks ts j).1 ≤ θ → θ ≤ (fullBounds blocks ts j).2 →
      cj ≤ Real.cos (θ - phi))
    (heR_tri : (blocks[j]'hj).t0 = true ∨ (blocks[j]'hj).isAnc = true →
      eR ≤ Real.cos ((fullBounds blocks ts j).2 - phi) ∧
      Rq0 ≤ Real.cos ((fullBounds blocks ts j).2 + Real.pi / 3 - phi))
    (heR_gen : ∀ θ, (fullBounds blocks ts j).1 ≤ θ → θ ≤ (fullBounds blocks ts j).2 →
      eR ≤ Real.cos (θ - phi) ∨ ((blocks[j]'hj).t0 = true ∨ (blocks[j]'hj).isAnc = true))
    (hcRq : ∀ θ,
      (fullBounds blocks ts j).1 ≤ θ →
      θ ≤ (if (blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1
           then (fullBounds blocks ts j).2 else (fullBounds blocks ts j).2 - Real.pi / 3) →
      cRq ≤ Real.cos (θ + Real.pi / 3 - phi))
    {kR : EndKind} {y : Plane}
    (hy : RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y) :
    let φ := baseAngle + phi
    let R_deep2 := min (eR + cj) (min (eR + cRq) (if (blocks[j]'hj).hasT then eR + 2 * cRq else eR + cRq))
    let R_base := min eR (min (eR + cRq) (if (blocks[j]'hj).hasT then eR + 2 * cRq else eR + cRq))
    match kR with
    | .p1 => eR ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) ∧
             cj ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ)
    | .q0 => Rq0 ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ)
    | .deep => R_deep2 ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) ∧
               R_base ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
  have hlen_pos : off j + 1 ≤ off (j + 1) := by
    have := hwin.hdMin j hj; have := hwin.hdMin_pos j hj; omega
  have hdev_ang : ∀ k, off j ≤ k → k < off (j + 1) →
      -(Real.pi / 2) ≤ walkAngle C i₀ k - (baseAngle + phi) ∧
      walkAngle C i₀ k - (baseAngle + phi) ≤ Real.pi / 2 := by
    intro k hk1 hk2; have hm := hwin.hmem j hj k hk1 hk2; constructor <;> linarith
  have heR_first : eR ≤ Real.cos (walkAngle C i₀ (off j) - (baseAngle + phi)) := by
    by_cases htr : (blocks[j]'hj).t0 = true ∨ (blocks[j]'hj).isAnc = true
    · rw [hwin.hfirst_tri j hj htr, show baseAngle + (fullBounds blocks ts j).2 - (baseAngle + phi) =
        (fullBounds blocks ts j).2 - phi by ring]
      exact (heR_tri htr).1
    · have hm := hwin.hmem j hj (off j) le_rfl (by omega)
      rcases heR_gen (walkAngle C i₀ (off j) - baseAngle) (by linarith) (by linarith) with h1 | h2
      · simpa [sub_sub] using h1
      · exact False.elim (htr h2)
  have hcj_all : ∀ k, off j ≤ k → k < off (j + 1) →
      cj ≤ Real.cos (walkAngle C i₀ k - (baseAngle + phi)) := by
    intro k hk1 hk2; have hm := hwin.hmem j hj k hk1 hk2
    simpa [sub_sub] using hcj (walkAngle C i₀ k - baseAngle) (by linarith) (by linarith)
  have hcRq_tri : ∀ k, off j ≤ k → k < off (j + 1) → isTriEdge M.X C (shiftVert C i₀ k) →
      cRq ≤ Real.cos (walkAngle C i₀ k + Real.pi / 3 - (baseAngle + phi)) := by
    intro k hk1 hk2 htri
    have hm := hwin.hmem j hj k hk1 hk2
    have hhi : walkAngle C i₀ k - baseAngle ≤
        (if (blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1
         then (fullBounds blocks ts j).2 else (fullBounds blocks ts j).2 - Real.pi / 3) := by
      by_cases hfl : ((blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1) = true
      · simp only [hfl, ↓reduceIte]; linarith
      · have hflf : ((blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1) = false :=
          Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hflf
        linarith [hwin.hnonTri_start j hj hflf.1.1 hflf.1.2 hflf.2 k hk1 hk2 htri]
    have hc := hcRq (walkAngle C i₀ k - baseAngle) (by linarith) hhi
    have hrw : walkAngle C i₀ k - baseAngle + Real.pi / 3 - phi =
        walkAngle C i₀ k + Real.pi / 3 - (baseAngle + phi) := by ring
    rwa [hrw] at hc
  cases hy with
  | p1 _ =>
    dsimp only; rw [edge_uVec_eq C i₀ (off j), dot2_uVec_eq_cos]
    exact ⟨heR_first, hcj_all (off j) le_rfl (by omega)⟩
  | q0 _ htr =>
    dsimp only
    have hq := right_q_diff_eq C i₀ (L := off j) (b := off j) le_rfl
    rw [Finset.Ico_self, Finset.sum_empty, zero_add] at hq
    rw [hq, dot2_uVec_eq_cos, hwin.hfirst_tri j hj htr]
    have hrw : baseAngle + (fullBounds blocks ts j).2 + Real.pi / 3 - (baseAngle + phi) =
        (fullBounds blocks ts j).2 + Real.pi / 3 - phi := by ring
    rw [hrw]; exact (heR_tri htr).2
  | pDeep p hp1 hp2 _ _ =>
    dsimp only
    rw [polyline_diff_eq_sum_Ico C i₀ (by omega), dot2_sum_left]
    have hsum_eq : (∑ k ∈ Finset.Ico (off j) p, dot2 (uVec (walkAngle C i₀ k)) (uVec (baseAngle + phi))) =
        ∑ k ∈ Finset.Ico (off j) p, Real.cos (walkAngle C i₀ k - (baseAngle + phi)) :=
      Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    rw [hsum_eq]
    have hsp1 : Finset.Ico (off j) p = insert (off j) (Finset.Ico (off j + 1) p) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsp2 : Finset.Ico (off j + 1) p = insert (off j + 1) (Finset.Ico (off j + 2) p) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp)]
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico (off j + 2) p, Real.cos (walkAngle C i₀ k - (baseAngle + phi)) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact Real.cos_nonneg_of_mem_Icc (hdev_ang k (by omega) (by omega))
    have hcb := hcj_all (off j + 1) (by omega) (by omega)
    have hcb0 : 0 ≤ Real.cos (walkAngle C i₀ (off j + 1) - (baseAngle + phi)) :=
      Real.cos_nonneg_of_mem_Icc (hdev_ang (off j + 1) (by omega) (by omega))
    exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
  | qDeep p hp1 hp2 _ _ htri =>
    dsimp only
    have hq := right_q_proj_ge_start C i₀ hp1 le_rfl (fun k hk1 hk2 => hdev_ang k hk1 (by omega))
      (hcRq_tri p (by omega) (by omega) htri)
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)⟩
  | tApex p hhasT hp1 hp2 _ _ htri1 htri2 _ =>
    dsimp only
    have ht := right_t_proj_ge_start C i₀ hp1 le_rfl (fun k hk1 hk2 => hdev_ang k hk1 (by omega))
      (hcRq_tri p (by omega) (by omega) htri1) (hcRq_tri (p + 1) (by omega) (by omega) htri2)
    simp only [hhasT, ↓reduceIte]
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)⟩
  | intNbTri c eR' γ u hc1 hc2 he1 he2 _ _ htriL htriR hu hγlo hγhi =>
    dsimp only
    have hnb := right_interiorNb_proj_ge C i₀ (L := off j) (b := c) hc1 hu le_rfl
      (fun k hk1 hk2 => hdev_ang k hk1 (by omega))
    rw [Real.cos_pi_div_two, mul_zero, add_zero] at hnb
    have hmL := hwin.hmem j hj (c - 1) (by omega) (by omega)
    have hmR := hwin.hmem j hj eR' (by omega) he2
    have hhi_c : γ - Real.pi / 3 - baseAngle ≤
        (if (blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1
         then (fullBounds blocks ts j).2 else (fullBounds blocks ts j).2 - Real.pi / 3) := by
      by_cases hfl : ((blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1) = true
      · simp only [hfl, ↓reduceIte]; linarith
      · have hflf : ((blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1) = false :=
          Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hflf
        linarith [hwin.hnonTri_start j hj hflf.1.1 hflf.1.2 hflf.2 (c - 1) (by omega) (by omega) htriL]
    have hc := hcRq (γ - Real.pi / 3 - baseAngle) (by linarith) hhi_c
    have hrw : γ - Real.pi / 3 - baseAngle + Real.pi / 3 - phi = γ - (baseAngle + phi) := by ring
    rw [hrw] at hc
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)⟩
  | intNbMidNt c eL' eR' γ u hc1 hc2 heL1 heL2 heR1 heR2 _ _ htriL htriR hu hγlo hγhi _ =>
    dsimp only
    have hnb := right_interiorNb_proj_ge C i₀ (L := off j) (b := c) (by omega) hu le_rfl
      (fun k hk1 hk2 => hdev_ang k hk1 (by omega))
    rw [Real.cos_pi_div_two, mul_zero, add_zero] at hnb
    have hmL := hwin.hmem j hj eL' heL1 (by omega)
    have hmR := hwin.hmem j hj eR' (by omega) heR2
    have hhi_c : γ - Real.pi / 3 - baseAngle ≤
        (if (blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1
         then (fullBounds blocks ts j).2 else (fullBounds blocks ts j).2 - Real.pi / 3) := by
      by_cases hfl : ((blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1) = true
      · simp only [hfl, ↓reduceIte]; linarith
      · have hflf : ((blocks[j]'hj).t0 || (blocks[j]'hj).isAnc || (blocks[j]'hj).isM1) = false :=
          Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hflf
        linarith [hwin.hnonTri_start j hj hflf.1.1 hflf.1.2 hflf.2 eL' heL1 (by omega) htriL]
    have hc := hcRq (γ - Real.pi / 3 - baseAngle) (by linarith) hhi_c
    have hrw : γ - Real.pi / 3 - baseAngle + Real.pi / 3 - phi = γ - (baseAngle + phi) := by ring
    rw [hrw] at hc
    exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith),
           le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)⟩

/-- Pair-local `k = 2` `tri4–tri4` projection lower bound for EVERY non-`q0` left endpoint `x`. -/
theorem leftEndpoint_k2_tri4_proj_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat}
    {blocks : List GeomBlockSpec} {ts : List ℝ} {baseAngle : ℝ}
    (hwin : RealizedWindow C i₀ off blocks ts baseAngle)
    {i : Nat} (hi : i < blocks.length)
    (htriL : (blocks[i]'hi).tL = true ∨ (blocks[i]'hi).isAnc = true)
    (htL_bd : (fullBounds blocks ts i).2 - (fullBounds blocks ts i).1 ≤ 5 * Real.pi / 6)
    {kL : EndKind} {x : Plane}
    (hx : LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'hi) kL x)
    (hnot_q0 : kL ≠ .q0) :
    let θ₀ := baseAngle + (fullBounds blocks ts i).1
    ∃ α_loc : ℝ, θ₀ ≤ α_loc ∧ α_loc ≤ baseAngle + (fullBounds blocks ts i).2 ∧
      ∀ β_loc : ℝ,
        (θ₀ + Real.pi / 3) - β_loc ≤ 5 * Real.pi / 6 →
        max α_loc (θ₀ + Real.pi / 3) - min θ₀ β_loc ≤ Real.pi →
        let φ := (min θ₀ β_loc + max α_loc (θ₀ + Real.pi / 3)) / 2
        Real.cos (θ₀ - φ) ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) := by
  intro θ₀
  have hlen_pos : off i + 1 ≤ off (i + 1) := by
    have := hwin.hdMin i hi; have := hwin.hdMin_pos i hi; omega
  have hlast : walkAngle C i₀ (off (i + 1) - 1) = θ₀ := hwin.hlast_tri i hi htriL
  cases hx with
  | q0 _ _ => exact absurd rfl hnot_q0
  | p1 _ =>
    refine ⟨θ₀, le_rfl, ?_, fun β_loc _ _ => ?_⟩
    · have hm := hwin.hmem i hi (off (i + 1) - 1) (by omega) (by omega); linarith
    · intro φ
      have hed := edge_uVec_eq C i₀ (off (i + 1) - 1)
      rw [show off (i + 1) - 1 + 1 = off (i + 1) by omega] at hed
      rw [hed, dot2_uVec_eq_cos, hlast]
  | pDeep a ha1 ha2 _ _ =>
    have hma := hwin.hmem i hi a ha1 (by omega)
    refine ⟨walkAngle C i₀ a, hma.1, hma.2, fun β_loc _ hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ β_loc + max (walkAngle C i₀ a) (θ₀ + Real.pi / 3)) / 2 := rfl
    have hge1 : walkAngle C i₀ a ≤ max (walkAngle C i₀ a) (θ₀ + Real.pi / 3) := le_max_left _ _
    have hle1 : min θ₀ β_loc ≤ θ₀ := min_le_left _ _
    have hp := left_p_proj_ge_end C i₀ (a := a) (R := off (i + 1)) (φ := φ) (by omega) le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem i hi k (by omega) hk2
      have hmo := hwin.hmono i hi a k ha1 hk1 hk2
      constructor <;> linarith)
    rw [hlast, Real.cos_pi_div_two, mul_zero, add_zero] at hp; exact hp
  | qDeep a ha1 ha2 _ _ _ =>
    have hma := hwin.hmem i hi a ha1 (by omega)
    refine ⟨walkAngle C i₀ a, hma.1, hma.2, fun β_loc _ hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ β_loc + max (walkAngle C i₀ a) (θ₀ + Real.pi / 3)) / 2 := rfl
    have hge1 : walkAngle C i₀ a ≤ max (walkAngle C i₀ a) (θ₀ + Real.pi / 3) := le_max_left _ _
    have hle1 : min θ₀ β_loc ≤ θ₀ := min_le_left _ _
    have hq_off := k2_tri4_left_q_offset_nonneg hma.1 hsp
    have hneg : -Real.cos (walkAngle C i₀ a + 2 * Real.pi / 3 - φ) =
        Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ) := by
      rw [show walkAngle C i₀ a + 2 * Real.pi / 3 - φ = (walkAngle C i₀ a - Real.pi / 3 - φ) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
    have hq := left_q_proj_ge_end C i₀ (φ := φ) ha2 le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem i hi k (by omega) hk2
      have hmo := hwin.hmono i hi a k ha1 (by omega) hk2
      constructor <;> linarith) (cos_lo := 0) (by linarith)
    rw [hlast, add_zero] at hq; exact hq
  | tApex a _ ha1 ha2 _ _ _ _ hrhomb =>
    have hma1 := hwin.hmem i hi a ha1 (by omega)
    have hma2 := hwin.hmem i hi (a + 1) (by omega) (by omega)
    have hmo12 := hwin.hmono i hi a (a + 1) ha1 (by omega) (by omega)
    refine ⟨walkAngle C i₀ a, hma1.1, hma1.2, fun β_loc _ hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ β_loc + max (walkAngle C i₀ a) (θ₀ + Real.pi / 3)) / 2 := rfl
    have hge1 : walkAngle C i₀ a ≤ max (walkAngle C i₀ a) (θ₀ + Real.pi / 3) := le_max_left _ _
    have hle1 : min θ₀ β_loc ≤ θ₀ := min_le_left _ _
    have ht_off := k2_tri4_left_t_offset_nonneg hma2.1 hmo12 hrhomb hsp
    rw [left_t_diff_eq C i₀ (by omega), dot2_sub_left, dot2_add_left, dot2_sum_left,
        dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have hsum_eq : (∑ k ∈ Finset.Ico (a + 2) (off (i + 1)), dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
        ∑ k ∈ Finset.Ico (a + 2) (off (i + 1)), Real.cos (walkAngle C i₀ k - φ) :=
      Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    rw [hsum_eq]
    have hsp_last : Finset.Ico (a + 2) (off (i + 1)) =
        insert (off (i + 1) - 1) (Finset.Ico (a + 2) (off (i + 1) - 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp_last, Finset.sum_insert (by simp), hlast]
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico (a + 2) (off (i + 1) - 1), Real.cos (walkAngle C i₀ k - φ) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      have hm := hwin.hmem i hi k (by omega) (by omega)
      have hmo := hwin.hmono i hi a k ha1 (by omega) (by omega)
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  | intNbTri c eL' γ _ hc1 hc2 he1 he2 _ _ _ _ hu hγlo hγhi =>
    have hmc := hwin.hmem i hi c (by omega) hc2
    have hmL := hwin.hmem i hi eL' he1 (by omega)
    refine ⟨walkAngle C i₀ c, hmc.1, hmc.2, fun β_loc hβlo hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ β_loc + max (walkAngle C i₀ c) (θ₀ + Real.pi / 3)) / 2 := rfl
    have hge1 : walkAngle C i₀ c ≤ max (walkAngle C i₀ c) (θ₀ + Real.pi / 3) := le_max_left _ _
    have hle1 : min θ₀ β_loc ≤ θ₀ := min_le_left _ _
    have hoff := k2_tri4_left_intNb_offset_nonneg hmc.1 hβlo hsp hγlo (by linarith)
    have hnb := left_interiorNb_proj_ge C i₀ (a := c) (R := off (i + 1)) (φ := φ) (by omega) hu le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem i hi k (by omega) hk2
      have hmo := hwin.hmono i hi c k (by omega) hk1 hk2
      constructor <;> linarith)
    rw [hlast, Real.cos_pi_div_two, mul_zero, add_zero] at hnb
    linarith
  | intNbMidNt c eL' _ γ _ hc1 hc2 heL1 heL2 _ _ _ _ _ _ hu hγlo_wA _ hγhi =>
    have hmc := hwin.hmem i hi c (by omega) (by omega)
    have hmL := hwin.hmem i hi eL' heL1 (by omega)
    refine ⟨walkAngle C i₀ c, hmc.1, hmc.2, fun β_loc hβlo hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ β_loc + max (walkAngle C i₀ c) (θ₀ + Real.pi / 3)) / 2 := rfl
    have hge1 : walkAngle C i₀ c ≤ max (walkAngle C i₀ c) (θ₀ + Real.pi / 3) := le_max_left _ _
    have hle1 : min θ₀ β_loc ≤ θ₀ := min_le_left _ _
    have hoff := k2_tri4_left_wA_offset_nonneg hmc.1 hβlo hsp hγlo_wA (by linarith)
    have hrew : C.poly.v (shiftVert C i₀ (off (i + 1))) - x =
        (C.poly.v (shiftVert C i₀ (off (i + 1))) - C.poly.v (shiftVert C i₀ (c + 1))) +
        uVec (walkAngle C i₀ c) - uVec γ := by
      have hed := edge_uVec_eq C i₀ c; rw [hu, ← hed]; abel
    rw [hrew, dot2_sub_left, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have hp := left_p_proj_ge_end C i₀ (a := c + 1) (R := off (i + 1)) (φ := φ) (by omega) le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem i hi k (by omega) hk2
      have hmo := hwin.hmono i hi c k (by omega) (by omega) hk2
      constructor <;> linarith)
    rw [hlast, Real.cos_pi_div_two, mul_zero, add_zero] at hp
    linarith

/-- Symmetric pair-local `k = 2` `tri4–tri4` projection lower bound for EVERY non-`q0` right endpoint `y`. -/
theorem rightEndpoint_k2_tri4_proj_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat}
    {blocks : List GeomBlockSpec} {ts : List ℝ} {baseAngle : ℝ}
    (hwin : RealizedWindow C i₀ off blocks ts baseAngle)
    {j : Nat} (hj : j < blocks.length)
    (htriR : (blocks[j]'hj).t0 = true ∨ (blocks[j]'hj).isAnc = true)
    (htR_bd : (fullBounds blocks ts j).2 - (fullBounds blocks ts j).1 ≤ 5 * Real.pi / 6)
    {θ₀ : ℝ} (hθ_eq : baseAngle + (fullBounds blocks ts j).2 = θ₀ + Real.pi / 3)
    {kR : EndKind} {y : Plane}
    (hy : RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y)
    (hnot_q0 : kR ≠ .q0) :
    ∃ β_loc : ℝ, baseAngle + (fullBounds blocks ts j).1 ≤ β_loc ∧ β_loc ≤ θ₀ + Real.pi / 3 ∧
      ∀ α_loc : ℝ,
        α_loc - θ₀ ≤ 5 * Real.pi / 6 →
        max α_loc (θ₀ + Real.pi / 3) - min θ₀ β_loc ≤ Real.pi →
        let φ := (min θ₀ β_loc + max α_loc (θ₀ + Real.pi / 3)) / 2
        Real.cos (θ₀ + Real.pi / 3 - φ) ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
  have hlen_pos : off j + 1 ≤ off (j + 1) := by
    have := hwin.hdMin j hj; have := hwin.hdMin_pos j hj; omega
  have hfirst : walkAngle C i₀ (off j) = θ₀ + Real.pi / 3 := by
    rw [hwin.hfirst_tri j hj htriR, hθ_eq]
  cases hy with
  | q0 _ _ => exact absurd rfl hnot_q0
  | p1 _ =>
    refine ⟨θ₀ + Real.pi / 3, ?_, le_rfl, fun α_loc _ _ => ?_⟩
    · have hm := hwin.hmem j hj (off j) le_rfl (by omega); linarith
    · intro φ; rw [edge_uVec_eq C i₀ (off j), dot2_uVec_eq_cos, hfirst]
  | pDeep p hp1 hp2 _ _ =>
    have hmb := hwin.hmem j hj (p - 1) (by omega) (by omega)
    refine ⟨walkAngle C i₀ (p - 1), hmb.1, by linarith, fun α_loc _ hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ (walkAngle C i₀ (p - 1)) + max α_loc (θ₀ + Real.pi / 3)) / 2 := rfl
    have hle2 : min θ₀ (walkAngle C i₀ (p - 1)) ≤ walkAngle C i₀ (p - 1) := min_le_right _ _
    have hge2 : θ₀ + Real.pi / 3 ≤ max α_loc (θ₀ + Real.pi / 3) := le_max_right _ _
    have hp := right_p_proj_ge_start C i₀ (L := off j) (b := p) (φ := φ) (by omega) le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem j hj k hk1 (by omega)
      have hmo := hwin.hmono j hj k (p - 1) hk1 (by omega) (by omega)
      constructor <;> linarith)
    rw [hfirst, Real.cos_pi_div_two, mul_zero, add_zero] at hp; exact hp
  | qDeep p hp1 hp2 _ _ _ =>
    have hmb := hwin.hmem j hj p (by omega) (by omega)
    refine ⟨walkAngle C i₀ p, hmb.1, by linarith, fun α_loc _ hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ (walkAngle C i₀ p) + max α_loc (θ₀ + Real.pi / 3)) / 2 := rfl
    have hle2 : min θ₀ (walkAngle C i₀ p) ≤ walkAngle C i₀ p := min_le_right _ _
    have hge2 : θ₀ + Real.pi / 3 ≤ max α_loc (θ₀ + Real.pi / 3) := le_max_right _ _
    have hq_off := k2_tri4_right_q_offset_nonneg (by linarith : walkAngle C i₀ p ≤ θ₀ + Real.pi / 3) hsp
    have hq := right_q_proj_ge_start C i₀ (φ := φ) hp1 le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem j hj k hk1 (by omega)
      have hmo := hwin.hmono j hj k p hk1 (by omega) (by omega)
      constructor <;> linarith) (cos_lo := 0) (by linarith)
    rw [hfirst, add_zero] at hq; exact hq
  | tApex p _ hp1 hp2 _ _ _ _ hrhomb =>
    have hmb1 := hwin.hmem j hj p (by omega) (by omega)
    have hmb2 := hwin.hmem j hj (p + 1) (by omega) (by omega)
    have hmo12 := hwin.hmono j hj p (p + 1) (by omega) (by omega) (by omega)
    refine ⟨walkAngle C i₀ (p + 1), hmb2.1, by linarith, fun α_loc _ hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ (walkAngle C i₀ (p + 1)) + max α_loc (θ₀ + Real.pi / 3)) / 2 := rfl
    have hle2 : min θ₀ (walkAngle C i₀ (p + 1)) ≤ walkAngle C i₀ (p + 1) := min_le_right _ _
    have hge2 : θ₀ + Real.pi / 3 ≤ max α_loc (θ₀ + Real.pi / 3) := le_max_right _ _
    have ht_off := k2_tri4_right_t_offset_nonneg hmo12 (by linarith) hrhomb hsp
    rw [right_t_diff_eq C i₀ (by omega), dot2_add_left, dot2_add_left, dot2_sum_left,
        dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have hsum_eq : (∑ k ∈ Finset.Ico (off j) p, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
        ∑ k ∈ Finset.Ico (off j) p, Real.cos (walkAngle C i₀ k - φ) :=
      Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    rw [hsum_eq]
    have hsp_first : Finset.Ico (off j) p = insert (off j) (Finset.Ico (off j + 1) p) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp_first, Finset.sum_insert (by simp), hfirst]
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico (off j + 1) p, Real.cos (walkAngle C i₀ k - φ) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      have hm := hwin.hmem j hj k (by omega) (by omega)
      have hmo := hwin.hmono j hj k (p + 1) (by omega) (by omega) (by omega)
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  | intNbTri c eR' γ _ hc1 hc2 he1 he2 _ _ _ _ hu hγlo hγhi =>
    have hmc := hwin.hmem j hj (c - 1) (by omega) (by omega)
    have hmR := hwin.hmem j hj eR' (by omega) he2
    refine ⟨walkAngle C i₀ (c - 1), hmc.1, by linarith, fun α_loc hαhi hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ (walkAngle C i₀ (c - 1)) + max α_loc (θ₀ + Real.pi / 3)) / 2 := rfl
    have hle2 : min θ₀ (walkAngle C i₀ (c - 1)) ≤ walkAngle C i₀ (c - 1) := min_le_right _ _
    have hge2 : θ₀ + Real.pi / 3 ≤ max α_loc (θ₀ + Real.pi / 3) := le_max_right _ _
    have hoff := k2_tri4_right_intNb_offset_nonneg hαhi (by linarith) hsp (by linarith) hγhi
    have hnb := right_interiorNb_proj_ge C i₀ (L := off j) (b := c) (φ := φ) hc1 hu le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem j hj k hk1 (by omega)
      have hmo := hwin.hmono j hj k (c - 1) hk1 (by omega) (by omega)
      constructor <;> linarith)
    rw [hfirst, Real.cos_pi_div_two, mul_zero, add_zero] at hnb
    linarith
  | intNbMidNt c _ eR' γ _ hc1 hc2 _ _ heR1 heR2 _ _ _ _ hu hγlo _ hγhi_wB =>
    have hmc := hwin.hmem j hj (c - 1) (by omega) (by omega)
    have hmR := hwin.hmem j hj eR' (by omega) heR2
    refine ⟨walkAngle C i₀ (c - 1), hmc.1, by linarith, fun α_loc hαhi hsp => ?_⟩
    intro φ; have hφ : φ = (min θ₀ (walkAngle C i₀ (c - 1)) + max α_loc (θ₀ + Real.pi / 3)) / 2 := rfl
    have hle2 : min θ₀ (walkAngle C i₀ (c - 1)) ≤ walkAngle C i₀ (c - 1) := min_le_right _ _
    have hge2 : θ₀ + Real.pi / 3 ≤ max α_loc (θ₀ + Real.pi / 3) := le_max_right _ _
    have hoff := k2_tri4_right_wB_offset_nonneg hαhi (by linarith) hsp (by linarith) hγhi_wB
    have hrew : y - C.poly.v (shiftVert C i₀ (off j)) =
        (C.poly.v (shiftVert C i₀ (c - 1)) - C.poly.v (shiftVert C i₀ (off j))) +
        uVec (walkAngle C i₀ (c - 1)) + uVec γ := by
      have hed := edge_uVec_eq C i₀ (c - 1)
      rw [show c - 1 + 1 = c by omega] at hed; rw [hu, ← hed]; abel
    rw [hrew, dot2_add_left, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have hp := right_p_proj_ge_start C i₀ (L := off j) (b := c - 1) (φ := φ) (by omega) le_rfl (fun k hk1 hk2 => by
      have hm := hwin.hmem j hj k hk1 (by omega)
      have hmo := hwin.hmono j hj k (c - 1) hk1 (by omega) (by omega)
      constructor <;> linarith)
    rw [hfirst, Real.cos_pi_div_two, mul_zero, add_zero] at hp
    linarith

/-! ## Section 2: Master Non-Modeled Pair Separation Theorem -/

/-- Exact predicate characterizing the non-modeled endpoint pairs `(kL, kR)` between blocks `i < j`:
excludes ONLY the DP-modeled pairs (`(q0, q0)` across a single `M1`, shared `q0` at a `tri–tri`
junction) and the degree-3-local pairs (`(p1, p1)`, `(q0, p1)`, `(p1, q0)` at an adjacent junction)! -/
def NonModeledPair (blocks : List GeomBlockSpec) (i j : Nat) (kL kR : EndKind) : Prop :=
  let bL := blocks.getD i defaultBlockSpec
  let bR := blocks.getD j defaultBlockSpec
  if j = i + 1 then
    if !bL.isM1 ∧ !bR.isM1 then
      if (bL.isAnc ∧ bR.t0) ∨ (bR.isAnc ∧ bL.tL) ∨ (!bL.isAnc ∧ !bR.isAnc ∧ bL.tL ∧ bR.t0) then
        kL ≠ .q0 ∧ kR ≠ .q0
      else
        ¬(kL = .p1 ∧ kR = .p1) ∧ ¬(kL = .q0 ∧ kR = .p1) ∧ ¬(kL = .p1 ∧ kR = .q0) ∧ ¬(kL = .q0 ∧ kR = .q0)
    else if !bL.isM1 ∧ bR.isM1 then
      kL = .deep ∧ kR = .p1
    else if bL.isM1 ∧ !bR.isM1 then
      kL = .p1 ∧ kR = .deep
    else
      kL = .p1 ∧ kR = .p1
  else if j = i + 2 ∧ (blocks.getD (i + 1) defaultBlockSpec).isM1 = true then
    ¬(kL = .q0 ∧ kR = .q0)
  else
    let bNext := blocks.getD (i + 1) defaultBlockSpec
    let bPrev := blocks.getD (j - 1) defaultBlockSpec
    (kL = .q0 → (bL.isAnc ∧ !bL.tL) ∨ (!bL.isAnc ∧ bL.tL ∧ !bNext.t0)) ∧
    (kR = .q0 → (bR.isAnc ∧ !bR.t0) ∨ (!bR.isAnc ∧ bR.t0 ∧ !bPrev.tL))

/-- **Master Non-Modeled Pair Separation Theorem (`realPairCertified_dist_gt_one`):**
Given `RealizedWindow C i₀ off blocks ts baseAngle`, `RealPairCertified` on `(i, j)`, and ANY
non-modeled endpoint pair `(kL, x)` and `(kR, y)`, proves **`1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`**! -/
theorem realPairCertified_dist_gt_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {i₀ : Fin C.poly.verts.length} {off : Nat → Nat}
    {blocks : List GeomBlockSpec} {ts : List ℝ} {baseAngle : ℝ}
    (hwin : RealizedWindow C i₀ off blocks ts baseAngle)
    {i j : Nat} (hij : i < j) (hj : j < blocks.length)
    (hcert : RealPairCertified ((blocks.drop i).take (j - i + 1)) ((ts.drop i).take (j - i + 1)))
    {kL kR : EndKind} {x y : Plane}
    (hx : LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'(by omega)) kL x)
    (hy : RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y)
    (hnm : NonModeledPair blocks i j kL kR) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
  set sub := (blocks.drop i).take (j - i + 1)
  set subTs := (ts.drop i).take (j - i + 1)
  set origin := fullPsi blocks ts (i + 1)
  have hi : i < blocks.length := by omega
  have hts_len : ts.length = blocks.length := hwin.hlen.symm
  have hsub_len : sub.length = j - i + 1 := by simp [sub]; omega
  have hsubT_len : subTs.length = j - i + 1 := by simp [subTs, hts_len]; omega
  have hsub_get : ∀ s (hs : s ≤ j - i), sub.getD s defaultBlockSpec = blocks[i + s]'(by omega) := by
    intro s hs; rw [list_getD_eq_getElem' sub s defaultBlockSpec (by omega)]; simp [sub]
  have hsubTs_get : ∀ s (hs : s ≤ j - i), subTs.getD s 0 = ts[i + s]'(by omega) := by
    intro s hs; rw [list_getD_eq_getElem' subTs s 0 (by omega)]; simp [subTs]
  have hrb_eq : ∀ s (hs : s ≤ j - i),
      realBlockBounds sub subTs s =
        ((fullBounds blocks ts (i + s)).1 - origin, (fullBounds blocks ts (i + s)).2 - origin) :=
    fun s hs => realBlockBounds_sub_eq hwin.hlen hwin.hanc_ends hij hj hs
  have hget_i : blocks.getD i defaultBlockSpec = blocks[i]'hi := list_getD_eq_getElem' ..
  have hget_j : blocks.getD j defaultBlockSpec = blocks[j]'hj := list_getD_eq_getElem' ..
  unfold NonModeledPair at hnm; dsimp only at hnm; rw [hget_i, hget_j] at hnm
  rcases hcert with ⟨_, _, htri | hancM1 | hopt⟩
  · -- Branch 1: `.triK2`:
    rcases htri with ⟨hlen2, hmL, hmR, htr, htL_bd, htR_bd, hspan⟩
    have hj_eq : j = i + 1 := by omega
    subst hj_eq
    have hbL : sub.getD 0 defaultBlockSpec = blocks[i]'hi := by simpa using hsub_get 0 (by omega)
    have hbR : sub.getD 1 defaultBlockSpec = blocks[i + 1]'hj := by simpa using hsub_get 1 (by omega)
    rw [hbL] at hmL htr htL_bd hspan
    rw [hbR] at hmR htr htR_bd hspan
    simp only [hmL, hmR, htr, and_self, ↓reduceIte] at hnm
    have htrL : (blocks[i]'hi).tL = true ∨ (blocks[i]'hi).isAnc = true := by
      rcases htr with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3, _⟩
      · exact Or.inr h1
      · exact Or.inl h2
      · exact Or.inl h3
    have htrR : (blocks[i + 1]'hj).t0 = true ∨ (blocks[i + 1]'hj).isAnc = true := by
      rcases htr with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, _, _, h4⟩
      · exact Or.inl h2
      · exact Or.inr h1
      · exact Or.inl h4
    have hrb0 : realBlockBounds sub subTs 0 =
        ((fullBounds blocks ts i).1 - origin, (fullBounds blocks ts i).2 - origin) := by
      simpa only [add_zero] using hrb_eq 0 (by omega)
    have hrb1 := hrb_eq 1 (by omega)
    have ht0_eq : subTs.getD 0 0 = ts[i]'(by omega) := by simpa using hsubTs_get 0 (by omega)
    have ht1_eq : subTs.getD 1 0 = ts[i + 1]'(by omega) := hsubTs_get 1 (by omega)
    have hL_span : (fullBounds blocks ts i).2 - (fullBounds blocks ts i).1 =
        (if (blocks[i]'hi).isAnc then 0 else ts[i]'(by omega)) := by
      have h1 := congrArg Prod.fst hrb0; have h2 := congrArg Prod.snd hrb0
      dsimp only [realBlockBounds] at h1 h2
      change -(Real.pi / 3) = _ at h1
      change (if (sub.getD 0 defaultBlockSpec).isAnc then -(Real.pi / 3) else subTs.getD 0 0 - Real.pi / 3) = _ at h2
      rw [hbL, ht0_eq] at h2
      cases hanc : (blocks[i]'hi).isAnc <;> simp only [hanc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> linarith
    have hR_span : (fullBounds blocks ts (i + 1)).2 - (fullBounds blocks ts (i + 1)).1 =
        (if (blocks[i + 1]'hj).isAnc then 0 else ts[i + 1]'(by omega)) := by
      have h1 := congrArg Prod.fst hrb1; have h2 := congrArg Prod.snd hrb1
      dsimp only [realBlockBounds, realPsiRel] at h1 h2
      have hbR' : sub.getD (0 + 1) defaultBlockSpec = blocks[i + 1]'hj := hbR
      have ht1' : subTs.getD (0 + 1) 0 = ts[i + 1]'(by omega) := ht1_eq
      change (if (sub.getD (0 + 1) defaultBlockSpec).isAnc then ((0 : ℝ), (0 : ℝ)) else (0 - subTs.getD (0 + 1) 0, 0)).1 = _ at h1
      change (if (sub.getD (0 + 1) defaultBlockSpec).isAnc then ((0 : ℝ), (0 : ℝ)) else (0 - subTs.getD (0 + 1) 0, 0)).2 = _ at h2
      rw [hbR', ht1'] at h1; rw [hbR'] at h2
      cases hanc : (blocks[i + 1]'hj).isAnc <;> simp only [hanc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> linarith
    have hθ_link : baseAngle + (fullBounds blocks ts (i + 1)).2 =
        (baseAngle + (fullBounds blocks ts i).1) + Real.pi / 3 := by
      have h1 := congrArg Prod.fst hrb0; have h2 := congrArg Prod.snd hrb1
      dsimp only [realBlockBounds, realPsiRel] at h1 h2
      change -(Real.pi / 3) = _ at h1
      have hbR' : sub.getD (0 + 1) defaultBlockSpec = blocks[i + 1]'hj := hbR
      change (if (sub.getD (0 + 1) defaultBlockSpec).isAnc then ((0 : ℝ), (0 : ℝ)) else (0 - subTs.getD (0 + 1) 0, 0)).2 = _ at h2
      rw [hbR'] at h2
      cases hanc : (blocks[i + 1]'hj).isAnc <;> simp only [hanc, Bool.false_eq_true, ↓reduceIte] at h2 <;> linarith
    have htL_eq : (if (blocks[i]'hi).isAnc then 0 else subTs.getD 0 0) =
        (fullBounds blocks ts i).2 - (fullBounds blocks ts i).1 := by
      rw [hL_span, ht0_eq]
    have htR_eq : (if (blocks[i + 1]'hj).isAnc then 0 else subTs.getD 1 0) =
        (fullBounds blocks ts (i + 1)).2 - (fullBounds blocks ts (i + 1)).1 := by
      rw [hR_span, ht1_eq]
    rw [htL_eq] at htL_bd hspan; rw [htR_eq] at htR_bd hspan
    obtain ⟨α_loc, hα1, hα2, hL_proj⟩ := leftEndpoint_k2_tri4_proj_ge C hwin hi htrL htL_bd hx hnm.1
    obtain ⟨β_loc, hβ1, hβ2, hR_proj⟩ := rightEndpoint_k2_tri4_proj_ge C hwin hj htrR htR_bd hθ_link hy hnm.2
    set θ₀ := baseAngle + (fullBounds blocks ts i).1
    have hα_bd : α_loc - θ₀ ≤ 5 * Real.pi / 6 := by linarith
    have hβ_bd : (θ₀ + Real.pi / 3) - β_loc ≤ 5 * Real.pi / 6 := by linarith
    have hsp_loc : max α_loc (θ₀ + Real.pi / 3) - min θ₀ β_loc ≤ Real.pi := by
      have hm1 : max α_loc (θ₀ + Real.pi / 3) - θ₀ ≤ max ((fullBounds blocks ts i).2 - (fullBounds blocks ts i).1) (Real.pi / 3) := by
        rw [sub_le_iff_le_add]
        exact max_le (by linarith [le_max_left ((fullBounds blocks ts i).2 - (fullBounds blocks ts i).1) (Real.pi / 3)])
          (by linarith [le_max_right ((fullBounds blocks ts i).2 - (fullBounds blocks ts i).1) (Real.pi / 3)])
      have hm2 : min 0 (Real.pi / 3 - ((fullBounds blocks ts (i + 1)).2 - (fullBounds blocks ts (i + 1)).1)) ≤ min θ₀ β_loc - θ₀ := by
        rw [le_sub_iff_add_le]
        exact le_min (by linarith [min_le_left (0 : ℝ) (Real.pi / 3 - ((fullBounds blocks ts (i + 1)).2 - (fullBounds blocks ts (i + 1)).1))])
          (by linarith [min_le_right (0 : ℝ) (Real.pi / 3 - ((fullBounds blocks ts (i + 1)).2 - (fullBounds blocks ts (i + 1)).1))])
      linarith
    have hres := k2_tri4_dist_gt_one_of_proj hα_bd hβ_bd (hL_proj β_loc hβ_bd hsp_loc) (hR_proj α_loc hα_bd hsp_loc)
    exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩
  · -- Branch 2: `.ancM1` (`(anc, M1)` or `(M1, anc)`):
    rcases hancM1 with ⟨hlen2, hor⟩
    have hj_eq : j = i + 1 := by omega
    subst hj_eq
    have hbL : sub.getD 0 defaultBlockSpec = blocks[i]'hi := by simpa using hsub_get 0 (by omega)
    have hbR : sub.getD 1 defaultBlockSpec = blocks[i + 1]'hj := by simpa using hsub_get 1 (by omega)
    rw [hbL, hbR] at hor
    rcases hor with ⟨hancL, hmR⟩ | ⟨hmL, hancR⟩
    · have hmLf : (blocks[i]'hi).isM1 = false := hwin.hanc_not_m1 i hi hancL
      simp only [hmLf, hmR, Bool.not_false, Bool.not_true, Bool.false_eq_true, and_false, and_true, ↓reduceIte] at hnm
      rcases hnm with ⟨rfl, _⟩
      exact Bool.noConfusion (hancL.symm.trans (LeftEndpoint.not_anc_m1_of_deep hx).1)
    · have hmRf : (blocks[i + 1]'hj).isM1 = false := hwin.hanc_not_m1 (i + 1) hj hancR
      simp only [hmL, hmRf, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_and, and_false, true_and, ↓reduceIte] at hnm
      rcases hnm with ⟨_, rfl⟩
      exact Bool.noConfusion (hancR.symm.trans (RightEndpoint.not_anc_m1_of_deep hy).1)
  · -- Branch 3: `.optPhi`!
    rcases hopt with ⟨phi, cDev, eL, eR, cLq, cRq, Lq0, Rq0, hcDev_len, hcone, hL_bds, hR_bds, hth⟩
    have hbL : sub.getD 0 defaultBlockSpec = blocks[i]'hi := by simpa using hsub_get 0 (by omega)
    have hbR : sub.getD (sub.length - 1) defaultBlockSpec = blocks[j]'hj := by
      have h := hsub_get (j - i) le_rfl; simpa [hsub_len, show i + (j - i) = j by omega] using h
    set phiFull : ℝ := origin + phi
    have hcone_m : ∀ s (hs : s ≤ j - i),
        -(Real.pi / 2) ≤ (fullBounds blocks ts (i + s)).1 - phiFull ∧
        (fullBounds blocks ts (i + s)).2 - phiFull ≤ Real.pi / 2 ∧
        (∀ θ, (fullBounds blocks ts (i + s)).1 ≤ θ → θ ≤ (fullBounds blocks ts (i + s)).2 →
          cDev.getD s 0 ≤ Real.cos (θ - phiFull)) := by
      intro s hs
      have hcs := hcone s (by omega)
      rw [hrb_eq s hs] at hcs
      refine ⟨by dsimp only [phiFull]; linarith [hcs.1], by dsimp only [phiFull]; linarith [hcs.2.1], fun θ h1 h2 => ?_⟩
      have hc := hcs.2.2 (θ - origin) (by linarith) (by linarith)
      simpa [phiFull, sub_sub] using hc
    have hrb0 : realBlockBounds sub subTs 0 =
        ((fullBounds blocks ts i).1 - origin, (fullBounds blocks ts i).2 - origin) := by
      simpa only [add_zero] using hrb_eq 0 (by omega)
    have hL_proj := leftEndpoint_optPhi_proj_ge C hwin hi
      ⟨(hcone_m 0 (Nat.zero_le _)).1, (hcone_m 0 (Nat.zero_le _)).2.1⟩
      (by simpa using (hcone_m 0 (Nat.zero_le _)).2.2)
      (fun htr => by
        have h := hL_bds.1 (by rwa [hbL])
        rw [hrb0] at h
        have h2 := h.2
        have hrw : (fullBounds blocks ts i).1 - origin - Real.pi / 3 - phi =
            (fullBounds blocks ts i).1 - Real.pi / 3 - phiFull := by dsimp only [phiFull]; ring
        rw [hrw] at h2
        exact ⟨by simpa [phiFull, sub_sub] using h.1, h2⟩)
      (fun θ h1 h2 => by
        have h := hL_bds.2.1 (θ - origin)
          (by rw [hrb0]; exact sub_le_sub_right h1 origin)
          (by rw [hrb0]; exact sub_le_sub_right h2 origin)
        rw [hbL] at h
        rcases h with h1' | h2'
        · left; simpa [phiFull, sub_sub] using h1'
        · exact Or.inr h2')
      (fun θ h1 h2 => by
        have hlo' : (if (sub.getD 0 defaultBlockSpec).tL || (sub.getD 0 defaultBlockSpec).isAnc || (sub.getD 0 defaultBlockSpec).isM1
            then (realBlockBounds sub subTs 0).1 else (realBlockBounds sub subTs 0).1 + Real.pi / 3) ≤ θ - origin := by
          rw [hbL, hrb0]; dsimp only; split_ifs at h1 ⊢ <;> linarith
        have hhi' : θ - origin ≤ (realBlockBounds sub subTs 0).2 := by
          rw [hrb0]; dsimp only; linarith
        have h := hL_bds.2.2 (θ - origin) hlo' hhi'
        have hrw : θ - origin - Real.pi / 3 - phi = θ - Real.pi / 3 - phiFull := by dsimp only [phiFull]; ring
        rwa [hrw] at h)
      hx
    have hR_proj := rightEndpoint_optPhi_proj_ge C hwin hj
      ⟨by simpa [show i + (j - i) = j by omega] using (hcone_m (j - i) le_rfl).1,
       by simpa [show i + (j - i) = j by omega] using (hcone_m (j - i) le_rfl).2.1⟩
      (by simpa [show i + (j - i) = j by omega, hsub_len] using (hcone_m (j - i) le_rfl).2.2)
      (fun htr => by
        have h := hR_bds.1 (by rwa [hbR])
        have hrbj := hrb_eq (j - i) le_rfl
        simp only [show i + (j - i) = j by omega] at hrbj
        rw [show sub.length - 1 = j - i by omega, hrbj] at h
        have h2 := h.2
        have hrw : (fullBounds blocks ts j).2 - origin + Real.pi / 3 - phi =
            (fullBounds blocks ts j).2 + Real.pi / 3 - phiFull := by dsimp only [phiFull]; ring
        rw [hrw] at h2
        exact ⟨by simpa [phiFull, sub_sub] using h.1, h2⟩)
      (fun θ h1 h2 => by
        have hrbj := hrb_eq (j - i) le_rfl
        simp only [show i + (j - i) = j by omega] at hrbj
        have h := hR_bds.2.1 (θ - origin)
          (by rw [show sub.length - 1 = j - i by omega, hrbj]; linarith)
          (by rw [show sub.length - 1 = j - i by omega, hrbj]; linarith)
        rw [hbR] at h
        rcases h with h1' | h2'
        · left; simpa [phiFull, sub_sub] using h1'
        · exact Or.inr h2')
      (fun θ h1 h2 => by
        have hrbj := hrb_eq (j - i) le_rfl
        simp only [show i + (j - i) = j by omega] at hrbj
        have hlo' : (realBlockBounds sub subTs (sub.length - 1)).1 ≤ θ - origin := by
          rw [show sub.length - 1 = j - i by omega, hrbj]; linarith
        have hhi' : θ - origin ≤
            (if (sub.getD (sub.length - 1) defaultBlockSpec).t0 || (sub.getD (sub.length - 1) defaultBlockSpec).isAnc ||
                (sub.getD (sub.length - 1) defaultBlockSpec).isM1
             then (realBlockBounds sub subTs (sub.length - 1)).2
             else (realBlockBounds sub subTs (sub.length - 1)).2 - Real.pi / 3) := by
          rw [hbR, show sub.length - 1 = j - i by omega, hrbj]; dsimp only; split_ifs at h2 ⊢ <;> linarith
        have h := hR_bds.2.2 (θ - origin) hlo' hhi'
        have hrw : θ - origin + Real.pi / 3 - phi = θ + Real.pi / 3 - phiFull := by dsimp only [phiFull]; ring
        rwa [hrw] at h)
      hy
    set φ := baseAngle + phiFull
    have hfinish : ∀ L_lb R_lb : ℝ,
        L_lb ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) →
        R_lb ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) →
        1 < L_lb + (∑ s ∈ Finset.Ioo 0 (j - i), ((sub.getD s defaultBlockSpec).dMin : ℝ) * cDev.getD s 0) + R_lb →
        1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
      intro L_lb R_lb hLx hRy hsum_gt
      have hmid_lb :
          ∑ s ∈ Finset.Ioo 0 (j - i), ((sub.getD s defaultBlockSpec).dMin : ℝ) * cDev.getD s 0 ≤
            dot2 (C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1)))) (uVec φ) := by
        have hoff_le : ∀ p q, p ≤ q → q ≤ blocks.length → off p ≤ off q := by
          intro p q hpq hql
          induction q with
          | zero => rw [show p = 0 by omega]
          | succ q' ih =>
            by_cases hp : p ≤ q'
            · have := hwin.hdMin q' (by omega); have := ih hp (by omega); omega
            · rw [show p = q' + 1 by omega]
        rw [polyline_diff_eq_sum_Ico C i₀ (hoff_le (i + 1) j (by omega) (by omega)), dot2_sum_left]
        have hsum_eq : (∑ e ∈ Finset.Ico (off (i + 1)) (off j), dot2 (uVec (walkAngle C i₀ e)) (uVec φ)) =
            ∑ e ∈ Finset.Ico (off (i + 1)) (off j), Real.cos (walkAngle C i₀ e - φ) :=
          Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
        rw [hsum_eq]
        have hgen : ∀ q, 1 ≤ q → q ≤ j - i →
            ∑ s ∈ Finset.Ico 1 q, ((sub.getD s defaultBlockSpec).dMin : ℝ) * cDev.getD s 0 ≤
              ∑ e ∈ Finset.Ico (off (i + 1)) (off (i + q)), Real.cos (walkAngle C i₀ e - φ) := by
          intro q hq1 hqj
          induction q with
          | zero => omega
          | succ q' ih =>
            by_cases hq' : 1 ≤ q'
            · rw [Finset.sum_Ico_succ_top hq']
              have hcons := Finset.sum_Ico_consecutive (fun e => Real.cos (walkAngle C i₀ e - φ))
                (hoff_le (i + 1) (i + q') (by omega) (by omega))
                (hoff_le (i + q') (i + (q' + 1)) (by omega) (by omega))
              rw [← hcons]
              have hblk : ((sub.getD q' defaultBlockSpec).dMin : ℝ) * cDev.getD q' 0 ≤
                  ∑ e ∈ Finset.Ico (off (i + q')) (off (i + (q' + 1))), Real.cos (walkAngle C i₀ e - φ) := by
                have hdm_le : (sub.getD q' defaultBlockSpec).dMin ≤ off (i + (q' + 1)) - off (i + q') := by
                  rw [hsub_get q' (by omega), show i + (q' + 1) = (i + q') + 1 by omega]
                  have := hwin.hdMin (i + q') (by omega); omega
                have hcs_m := hcone_m q' (by omega)
                have hge_each : ∀ e ∈ Finset.Ico (off (i + q')) (off (i + (q' + 1))),
                    cDev.getD q' 0 ≤ Real.cos (walkAngle C i₀ e - φ) := by
                  intro e he; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp he
                  rw [show i + (q' + 1) = (i + q') + 1 by omega] at h2
                  have hm := hwin.hmem (i + q') (by omega) e h1 h2
                  simpa [φ, sub_sub] using hcs_m.2.2 (walkAngle C i₀ e - baseAngle) (by linarith) (by linarith)
                have hnn_each : ∀ e ∈ Finset.Ico (off (i + q')) (off (i + (q' + 1))),
                    0 ≤ Real.cos (walkAngle C i₀ e - φ) := by
                  intro e he; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp he
                  rw [show i + (q' + 1) = (i + q') + 1 by omega] at h2
                  have hm := hwin.hmem (i + q') (by omega) e h1 h2
                  exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith [hcs_m.1], by dsimp only [φ]; linarith [hcs_m.2.1]⟩
                by_cases hcn : 0 ≤ cDev.getD q' 0
                · have h1 : ((sub.getD q' defaultBlockSpec).dMin : ℝ) * cDev.getD q' 0 ≤
                      ((off (i + (q' + 1)) - off (i + q') : ℕ) : ℝ) * cDev.getD q' 0 :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hdm_le) hcn
                  have h2 : ((off (i + (q' + 1)) - off (i + q') : ℕ) : ℝ) * cDev.getD q' 0 =
                      ∑ _e ∈ Finset.Ico (off (i + q')) (off (i + (q' + 1))), cDev.getD q' 0 := by
                    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                  exact le_trans h1 (h2 ▸ Finset.sum_le_sum hge_each)
                · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hcn))
                    (Finset.sum_nonneg hnn_each)
              linarith [ih hq' (by omega)]
            · rw [show q' + 1 = 1 by omega]; simp
        have hIoo : Finset.Ioo 0 (j - i) = Finset.Ico 1 (j - i) := rfl
        rw [hIoo]; simpa [show i + (j - i) = j by omega] using hgen (j - i) (by omega) le_rfl
      have hsplit : y - x =
          (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) +
          (C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1)))) +
          (y - C.poly.v (shiftVert C i₀ (off j))) := by abel
      have hdot : dot2 (y - x) (uVec φ) =
          dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) +
          dot2 (C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1)))) (uVec φ) +
          dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
        rw [hsplit, dot2_add_left, dot2_add_left]
      have hgt : 1 < dist x y := by linarith [dot2_uVec_le_dist x y φ]
      exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩
    rw [hbL, hbR] at hth
    have hsub_m1 : sub.length - 1 = j - i := by omega
    rw [hsub_m1] at hth
    by_cases hadj : sub.length = 2
    · have hj_eq : j = i + 1 := by omega
      subst hj_eq
      have hmid0 : ∑ s ∈ Finset.Ioo 0 (i + 1 - i), ((sub.getD s defaultBlockSpec).dMin : ℝ) * cDev.getD s 0 = 0 := by
        have hemp : Finset.Ioo 0 (i + 1 - i) = ∅ := by ext s; simp; omega
        rw [hemp, Finset.sum_empty]
      dsimp only [List.getD] at hth
      simp only [hadj, ↓reduceIte] at hth hnm
      cases hmL : (blocks[i]'hi).isM1 <;> cases hmR : (blocks[i + 1]'hj).isM1
      · -- (non-M1, non-M1):
        simp only [hmL, hmR, Bool.not_false, and_self, ↓reduceIte] at hth hnm
        obtain ⟨h1, h2, h3, h4, h5⟩ := hth
        by_cases htri_p1 : kL = .p1 ∧ kR = .p1
        · rcases htri_p1 with ⟨rfl, rfl⟩
          have htri_junc : ((blocks[i]'hi).isAnc = true ∧ (blocks[i + 1]'hj).t0 = true) ∨
              ((blocks[i + 1]'hj).isAnc = true ∧ (blocks[i]'hi).tL = true) ∨
              ((!((blocks[i]'hi).isAnc)) = true ∧ (!((blocks[i + 1]'hj).isAnc)) = true ∧
               (blocks[i]'hi).tL = true ∧ (blocks[i + 1]'hj).t0 = true) := by
            by_contra hnt; simp only [hnt, ↓reduceIte] at hnm; exact hnm.1 ⟨trivial, trivial⟩
          have htrL : (blocks[i]'hi).tL = true ∨ (blocks[i]'hi).isAnc = true := by
            rcases htri_junc with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
            · exact Or.inr h
            · exact Or.inl h
            · exact Or.inl h
          have htrR : (blocks[i + 1]'hj).t0 = true ∨ (blocks[i + 1]'hj).isAnc = true := by
            rcases htri_junc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact Or.inl h
          have hrb0 : realBlockBounds sub subTs 0 =
              ((fullBounds blocks ts i).1 - origin, (fullBounds blocks ts i).2 - origin) := by
            simpa only [add_zero] using hrb_eq 0 (by omega)
          have hrb1 := hrb_eq 1 (by omega)
          have hθ_link : baseAngle + (fullBounds blocks ts (i + 1)).2 =
              (baseAngle + (fullBounds blocks ts i).1) + Real.pi / 3 := by
            have ha := congrArg Prod.fst hrb0; have hb := congrArg Prod.snd hrb1
            dsimp only [realBlockBounds, realPsiRel] at ha hb
            change -(Real.pi / 3) = _ at ha
            have hbR' : sub.getD (0 + 1) defaultBlockSpec = blocks[i + 1]'hj := by simpa using hsub_get 1 (by omega)
            change (if (sub.getD (0 + 1) defaultBlockSpec).isAnc then ((0 : ℝ), (0 : ℝ)) else (0 - subTs.getD (0 + 1) 0, 0)).2 = _ at hb
            rw [hbR'] at hb
            cases hanc : (blocks[i + 1]'hj).isAnc <;> simp only [hanc, Bool.false_eq_true, ↓reduceIte] at hb <;> linarith
          cases hx with
          | p1 hlenL =>
            cases hy with
            | p1 hlenR =>
              set θ₀ := baseAngle + (fullBounds blocks ts i).1
              have hdiff : C.poly.v (shiftVert C i₀ (off (i + 1) + 1)) - C.poly.v (shiftVert C i₀ (off (i + 1) - 1)) =
                  uVec θ₀ + uVec (θ₀ + Real.pi / 3) := by
                have hed1 := edge_uVec_eq C i₀ (off (i + 1) - 1)
                rw [show off (i + 1) - 1 + 1 = off (i + 1) by omega, hwin.hlast_tri i hi htrL] at hed1
                have hed2 := edge_uVec_eq C i₀ (off (i + 1))
                rw [hwin.hfirst_tri (i + 1) hj htrR, hθ_link] at hed2
                rw [← hed1, ← hed2]; abel
              have hdot : dot2 (C.poly.v (shiftVert C i₀ (off (i + 1) + 1)) - C.poly.v (shiftVert C i₀ (off (i + 1) - 1)))
                  (uVec (θ₀ + Real.pi / 6)) = Real.sqrt 3 := by
                rw [hdiff, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos,
                  show θ₀ - (θ₀ + Real.pi / 6) = -(Real.pi / 6) by ring,
                  show θ₀ + Real.pi / 3 - (θ₀ + Real.pi / 6) = Real.pi / 6 by ring,
                  Real.cos_neg, Real.cos_pi_div_six]; ring
              have h1lt3 : (1 : ℝ) < Real.sqrt 3 := by
                have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
                have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
                nlinarith
              have hgt : 1 < dist (C.poly.v (shiftVert C i₀ (off (i + 1) - 1))) (C.poly.v (shiftVert C i₀ (off (i + 1) + 1))) := by
                linarith [dot2_uVec_le_dist (C.poly.v (shiftVert C i₀ (off (i + 1) - 1)))
                  (C.poly.v (shiftVert C i₀ (off (i + 1) + 1))) (θ₀ + Real.pi / 6)]
              exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩
        · have hnot_tri_case : ¬(kL = .p1 ∧ kR = .p1) ∧ ¬(kL = .q0 ∧ kR = .p1) ∧
              ¬(kL = .p1 ∧ kR = .q0) ∧ ¬(kL = .q0 ∧ kR = .q0) := by
            split_ifs at hnm
            · exact ⟨htri_p1, fun h => hnm.1 h.1, fun h => hnm.2 h.2, fun h => hnm.1 h.1⟩
            · exact hnm
          cases kL <;> cases kR
          · exact False.elim (hnot_tri_case.1 ⟨rfl, rfl⟩)
          · exact False.elim (hnot_tri_case.2.2.1 ⟨rfl, rfl⟩)
          · have hnaR : ¬ (blocks[i + 1]'hj).isAnc = true := by simp [(RightEndpoint.not_anc_m1_of_deep hy).1]
            obtain ⟨hp2, hq1, ht⟩ := h2 hnaR
            have hgt : 1 < eL + min (eR + cDev[i + 1 - i]?.getD 0)
                (min (eR + cRq) (if (blocks[i + 1]'hj).hasT = true then eR + 2 * cRq else eR + cRq)) := by
              cases hht : (blocks[i + 1]'hj).hasT
              · simp only [Bool.false_eq_true, ↓reduceIte, min_self]
                rcases le_total (eR + cDev[i + 1 - i]?.getD 0) (eR + cRq) with hle | hge
                · rw [min_eq_left hle]; exact hp2
                · rw [min_eq_right hge]; exact hq1
              · simp only [↓reduceIte]
                have htt := ht hht
                rcases le_total (eR + cRq) (eR + 2 * cRq) with hle1 | hge1
                · rw [min_eq_left hle1]
                  rcases le_total (eR + cDev[i + 1 - i]?.getD 0) (eR + cRq) with hle2 | hge2
                  · rw [min_eq_left hle2]; exact hp2
                  · rw [min_eq_right hge2]; exact hq1
                · rw [min_eq_right hge1]
                  rcases le_total (eR + cDev[i + 1 - i]?.getD 0) (eR + 2 * cRq) with hle2 | hge2
                  · rw [min_eq_left hle2]; exact hp2
                  · rw [min_eq_right hge2]; exact htt
            exact hfinish _ _ hL_proj.1 hR_proj.1 (by linarith [hmid0, hgt])
          · exact False.elim (hnot_tri_case.2.1 ⟨rfl, rfl⟩)
          · exact False.elim (hnot_tri_case.2.2.2 ⟨rfl, rfl⟩)
          · have hnaR : ¬ (blocks[i + 1]'hj).isAnc = true := by simp [(RightEndpoint.not_anc_m1_of_deep hy).1]
            exact hfinish _ _ hL_proj hR_proj.1 (by linarith [hmid0, h4 (LeftEndpoint.tri_of_q0 hx) hnaR])
          · have hnaL : ¬ (blocks[i]'hi).isAnc = true := by simp [(LeftEndpoint.not_anc_m1_of_deep hx).1]
            obtain ⟨hp2, hq1, ht⟩ := h1 hnaL
            have hgt : 1 < min (eL + cDev[0]?.getD 0)
                (min (eL + cLq) (if (blocks[i]'hi).hasT = true then eL + 2 * cLq else eL + cLq)) + eR := by
              cases hht : (blocks[i]'hi).hasT
              · simp only [Bool.false_eq_true, ↓reduceIte, min_self]
                rcases le_total (eL + cDev[0]?.getD 0) (eL + cLq) with hle | hge
                · rw [min_eq_left hle]; exact hp2
                · rw [min_eq_right hge]; exact hq1
              · simp only [↓reduceIte]
                have htt := ht hht
                rcases le_total (eL + cLq) (eL + 2 * cLq) with hle1 | hge1
                · rw [min_eq_left hle1]
                  rcases le_total (eL + cDev[0]?.getD 0) (eL + cLq) with hle2 | hge2
                  · rw [min_eq_left hle2]; exact hp2
                  · rw [min_eq_right hge2]; exact hq1
                · rw [min_eq_right hge1]
                  rcases le_total (eL + cDev[0]?.getD 0) (eL + 2 * cLq) with hle2 | hge2
                  · rw [min_eq_left hle2]; exact hp2
                  · rw [min_eq_right hge2]; exact htt
            exact hfinish _ _ hL_proj.1 hR_proj.1 (by linarith [hmid0, hgt])
          · have hnaL : ¬ (blocks[i]'hi).isAnc = true := by simp [(LeftEndpoint.not_anc_m1_of_deep hx).1]
            exact hfinish _ _ hL_proj.1 hR_proj (by linarith [hmid0, h5 hnaL (RightEndpoint.tri_of_q0 hy)])
          · have hnaL : ¬ (blocks[i]'hi).isAnc = true := by simp [(LeftEndpoint.not_anc_m1_of_deep hx).1]
            have hnaR : ¬ (blocks[i + 1]'hj).isAnc = true := by simp [(RightEndpoint.not_anc_m1_of_deep hy).1]
            exact hfinish _ _ hL_proj.1 hR_proj.1 (by linarith [hmid0, h3 hnaL hnaR])
      · -- (non-M1, M1):
        simp only [hmL, hmR, Bool.not_false, Bool.not_true, Bool.false_eq_true, and_false, and_true, ↓reduceIte] at hth hnm
        rcases hnm with ⟨rfl, rfl⟩
        have hnaL : ¬ (blocks[i]'hi).isAnc = true := by simp [(LeftEndpoint.not_anc_m1_of_deep hx).1]
        exact hfinish _ _ hL_proj.1 hR_proj.2 (by linarith [hmid0, hth hnaL])
      · -- (M1, non-M1):
        simp only [hmL, hmR, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_and, and_false, true_and, ↓reduceIte] at hth hnm
        rcases hnm with ⟨rfl, rfl⟩
        have hnaR : ¬ (blocks[i + 1]'hj).isAnc = true := by simp [(RightEndpoint.not_anc_m1_of_deep hy).1]
        exact hfinish _ _ hL_proj.2 hR_proj.1 (by linarith [hmid0, hth hnaR])
      · -- (M1, M1):
        simp only [hmL, hmR, Bool.not_true, Bool.false_eq_true, and_self, and_false, false_and, ↓reduceIte] at hth hnm
        rcases hnm with ⟨rfl, rfl⟩
        exact hfinish _ _ hL_proj.2 hR_proj.2 (by linarith [hmid0])
    · -- Non-adjacent (`i + 2 ≤ j`):
      have hjne : j ≠ i + 1 := by omega
      simp only [hadj, hjne, ↓reduceIte] at hth hnm
      have hbNext : sub.getD 1 defaultBlockSpec = blocks.getD (i + 1) defaultBlockSpec := by
        rw [hsub_get 1 (by omega), list_getD_eq_getElem' blocks (i + 1) defaultBlockSpec (by omega)]
      have hbPrev : sub.getD (sub.length - 2) defaultBlockSpec = blocks.getD (j - 1) defaultBlockSpec := by
        rw [hsub_get (sub.length - 2) (by omega), list_getD_eq_getElem' blocks (j - 1) defaultBlockSpec (by omega)]
        congr 1; omega
      by_cases hm1mid : sub.length = 3 ∧ (sub.getD 1 defaultBlockSpec).isM1 = true
      · have hj2 : j = i + 2 := by omega
        subst hj2
        have hm1mid' : (blocks.getD (i + 1) defaultBlockSpec).isM1 = true := by rw [← hbNext]; exact hm1mid.2
        simp only [hm1mid, hm1mid', true_and, ↓reduceIte] at hth hnm
        obtain ⟨hmain, hLq, hRq⟩ := hth
        set Ld := if (blocks[i]'hi).isAnc = true then eL else min eL (min (eL + cLq) (if (blocks[i]'hi).hasT = true then eL + 2 * cLq else eL + cLq))
        set Rd := if (blocks[i + 2]'hj).isAnc = true then eR else min eR (min (eR + cRq) (if (blocks[i + 2]'hj).hasT = true then eR + 2 * cRq else eR + cRq))
        have hLx_Ld : kL ≠ .q0 → Ld ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) := by
          intro hnq
          cases kL with
          | q0 => exact absurd rfl hnq
          | p1 =>
            dsimp only [Ld]; split_ifs <;> first | exact hL_proj.1 | exact le_trans (min_le_left _ _) hL_proj.1
          | deep =>
            have hna := (LeftEndpoint.not_anc_m1_of_deep hx).1
            dsimp only [Ld]; simp only [hna, Bool.false_eq_true, ↓reduceIte]; exact hL_proj.2
        have hRy_Rd : kR ≠ .q0 → Rd ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off (i + 2)))) (uVec φ) := by
          intro hnq
          cases kR with
          | q0 => exact absurd rfl hnq
          | p1 =>
            dsimp only [Rd]; split_ifs <;> first | exact hR_proj.1 | exact le_trans (min_le_left _ _) hR_proj.1
          | deep =>
            have hna := (RightEndpoint.not_anc_m1_of_deep hy).1
            dsimp only [Rd]; simp only [hna, Bool.false_eq_true, ↓reduceIte]; exact hR_proj.2
        cases kL <;> cases kR
        · exact hfinish _ _ (hLx_Ld (by decide)) (hRy_Rd (by decide)) hmain
        · exact hfinish _ _ (hLx_Ld (by decide)) hR_proj (hRq (RightEndpoint.tri_of_q0 hy))
        · exact hfinish _ _ (hLx_Ld (by decide)) (hRy_Rd (by decide)) hmain
        · exact hfinish _ _ hL_proj (hRy_Rd (by decide)) (hLq (LeftEndpoint.tri_of_q0 hx))
        · exact False.elim (hnm ⟨rfl, rfl⟩)
        · exact hfinish _ _ hL_proj (hRy_Rd (by decide)) (hLq (LeftEndpoint.tri_of_q0 hx))
        · exact hfinish _ _ (hLx_Ld (by decide)) (hRy_Rd (by decide)) hmain
        · exact hfinish _ _ (hLx_Ld (by decide)) hR_proj (hRq (RightEndpoint.tri_of_q0 hy))
        · exact hfinish _ _ (hLx_Ld (by decide)) (hRy_Rd (by decide)) hmain
      · have hm1mid' : ¬(j = i + 2 ∧ (blocks.getD (i + 1) defaultBlockSpec).isM1 = true) := by
          intro ⟨h2, hm⟩; exact hm1mid ⟨by omega, by rwa [hbNext]⟩
        simp only [hm1mid, hm1mid', ↓reduceIte] at hth hnm
        rw [hbNext, hbPrev] at hth
        set L_base := if (blocks[i]'hi).isM1 = true ∨ (blocks[i]'hi).isAnc = true then eL else
          min eL (min (eL + cLq) (if (blocks[i]'hi).hasT = true then eL + 2 * cLq else eL + cLq))
        set L_use := if ((blocks[i]'hi).isAnc = true ∧ (!((blocks[i]'hi).tL)) = true) ∨
            ((!((blocks[i]'hi).isAnc)) = true ∧ (blocks[i]'hi).tL = true ∧ (!((blocks.getD (i + 1) defaultBlockSpec).t0)) = true)
          then min L_base Lq0 else L_base
        set R_base := if (blocks[j]'hj).isM1 = true ∨ (blocks[j]'hj).isAnc = true then eR else
          min eR (min (eR + cRq) (if (blocks[j]'hj).hasT = true then eR + 2 * cRq else eR + cRq))
        set R_use := if ((blocks[j]'hj).isAnc = true ∧ (!((blocks[j]'hj).t0)) = true) ∨
            ((!((blocks[j]'hj).isAnc)) = true ∧ (blocks[j]'hj).t0 = true ∧ (!((blocks.getD (j - 1) defaultBlockSpec).tL)) = true)
          then min R_base Rq0 else R_base
        have hLx_use : L_use ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) := by
          cases kL with
          | p1 =>
            have h1 : L_base ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) := by
              dsimp only [L_base]; split_ifs <;> first | exact hL_proj.1 | exact le_trans (min_le_left _ _) hL_proj.1
            dsimp only [L_use]; split_ifs
            · exact le_trans (min_le_left _ _) h1
            · exact h1
          | q0 =>
            have hfl := hnm.1 rfl
            dsimp only [L_use]; simp only [hfl, ↓reduceIte]
            exact le_trans (min_le_right _ _) hL_proj
          | deep =>
            obtain ⟨hna, hnm1⟩ := LeftEndpoint.not_anc_m1_of_deep hx
            have h1 : L_base ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) := by
              dsimp only [L_base]; simp only [hna, hnm1, or_self, Bool.false_eq_true, ↓reduceIte]; exact hL_proj.2
            dsimp only [L_use]; split_ifs
            · exact le_trans (min_le_left _ _) h1
            · exact h1
        have hRy_use : R_use ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
          cases kR with
          | p1 =>
            have h1 : R_base ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
              dsimp only [R_base]; split_ifs <;> first | exact hR_proj.1 | exact le_trans (min_le_left _ _) hR_proj.1
            dsimp only [R_use]; split_ifs
            · exact le_trans (min_le_left _ _) h1
            · exact h1
          | q0 =>
            have hfl := hnm.2 rfl
            dsimp only [R_use]; simp only [hfl, ↓reduceIte]
            exact le_trans (min_le_right _ _) hR_proj
          | deep =>
            obtain ⟨hna, hnm1⟩ := RightEndpoint.not_anc_m1_of_deep hy
            have h1 : R_base ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
              dsimp only [R_base]; simp only [hna, hnm1, or_self, Bool.false_eq_true, ↓reduceIte]; exact hR_proj.2
            dsimp only [R_use]; split_ifs
            · exact le_trans (min_le_left _ _) h1
            · exact h1
        exact hfinish L_use R_use hLx_use hRy_use hth

/-- **End-to-End Rule-Level Separation Corollary (`ruleChordCert_pair_dist_gt_one`):**
Combines `checkRuleChordCert_sound`, `realizedWindow_of_outerBoundary`, and
`realPairCertified_dist_gt_one` into a single call from pure-kernel `checkRuleChordCert = true`! -/
theorem ruleChordCert_pair_dist_gt_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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
    ∀ {i j : Nat} (hij : i < j) (hj : j < blocks.length) {kL kR : EndKind} {x y : Plane},
      LeftEndpoint C i₀ (off i) (off (i + 1)) (blocks[i]'(by omega)) kL x →
      RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y →
      NonModeledPair blocks i j kL kR →
      1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
  intro blocks i₀ off i j hij hj kL kR x y hx hy hnm
  obtain ⟨ts, hbox, hwin⟩ :=
    realizedWindow_of_outerBoundary C nodeGeom r0 rule.la rule.ra rule.nodes hnodes_pos hmatch hla_tri hra_tri
  have hcert := checkRuleChordCert_sound hchk hbox hij hj
  exact realPairCertified_dist_gt_one C hwin hij hj hcert hx hy hnm

end Erdos1066.Lower19_72.OuterChordApply
