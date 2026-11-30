module

public import Erdos1066.Lower5_19_PolygonalJordan

@[expose] public section

/-!
# Simple Polygon Angle-Sum Dichotomy, `argmin` Outer-Face Walk, and Chord Curvature Split

Builds on `Erdos1066.Lower5_19_PolygonalJordan` (zero `sorry`, zero `native_decide`, standard axioms):

1. **`chainXor` / `edgesXor` list-algebra formulation of `inPoly`:**
   Eliminates dependent `Fin` index arithmetic when proving rotation, reversal, collinear-vertex
   deletion, and diagonal-split XOR cancellation (`inPoly P x = xor (inPoly P₁ x) (inPoly P₂ x)`).
2. **Polygon Operations (`rotatePoly`, `reversePoly`, `remove_collinear_zero`, `splitPoly`).**
3. **Simple Polygon Angle-Sum Dichotomy (`polygon_angle_sum_of_leftSideVal_true`,
   `polygon_angle_sum_dichotomy`):**
   Strong induction on `m ≥ 3` via collinear removal + barycentric single-diagonal splitting!
4. **Rotation-System `argmin` Outer-Face Walk (`outer_cycle_exists`, `(O1)`, `(O2)`, `(O3)`)** and
   **Zero-Subgraph Chord Curvature Bound (`chord_curvature_bound`)**.
-/

namespace Erdos1066.Lower5_19.PolygonalJordan

open SimplePoly

/-! ## Section 4.0: `SimplePoly.edges_disjoint_v` & `chainXor` / `edgesXor` List Algebra -/

/-- Sum of all `m` interior CCW angles `∑_{i : Fin m} polyAngle P i`. -/
noncomputable def angleSum (P : SimplePoly) : ℝ :=
  ∑ i : Fin P.verts.length, P.polyAngle i

lemma SimplePoly.edges_disjoint_v (P : SimplePoly) {i j : Fin P.verts.length} (hij : i ≠ j) :
    (P.next i ≠ j ∧ P.next j ≠ i →
      Disjoint (closedSeg (P.v i) (P.v (P.next i))) (closedSeg (P.v j) (P.v (P.next j)))) ∧
    (P.next i = j →
      closedSeg (P.v i) (P.v (P.next i)) ∩ closedSeg (P.v j) (P.v (P.next j)) = {P.v j}) :=
  P.edges_disjoint i j hij

/-- XOR of `crossesRay` along an open polygonal chain `[a₀, a₁, ..., a_r]`. -/
noncomputable def chainXor (x : Plane) : List Plane → Bool
  | a :: b :: rest => xor (crossesRay a b x) (chainXor x (b :: rest))
  | _ => false

/-- XOR of `crossesRay` around a closed vertex list `l` (using `l.zip (l.rotate 1)`). -/
noncomputable def edgesXor (l : List Plane) (x : Plane) : Bool :=
  (l.zip (l.rotate 1)).foldl (fun acc p => xor acc (crossesRay p.1 p.2 x)) false

lemma foldl_xor_append {α : Type*} (l₁ l₂ : List α) (f : α → Bool) :
    (l₁ ++ l₂).foldl (fun acc a => xor acc (f a)) false =
    xor (l₁.foldl (fun acc a => xor acc (f a)) false)
        (l₂.foldl (fun acc a => xor acc (f a)) false) := by
  rw [List.foldl_append, foldl_xor_init]

lemma foldl_xor_rotate {α : Type*} (l : List α) (k : ℕ) (f : α → Bool) :
    (l.rotate k).foldl (fun acc a => xor acc (f a)) false =
    l.foldl (fun acc a => xor acc (f a)) false := by
  rw [List.rotate_eq_drop_append_take_mod, foldl_xor_append, Bool.xor_comm, ← foldl_xor_append,
    List.take_append_drop]

lemma foldl_xor_reverse {α : Type*} (l : List α) (f : α → Bool) :
    l.reverse.foldl (fun acc a => xor acc (f a)) false =
    l.foldl (fun acc a => xor acc (f a)) false := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.reverse_cons, foldl_xor_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
    rw [Bool.xor_comm, ← foldl_xor_init]

lemma inPoly_eq_edgesXor (P : SimplePoly) (x : Plane) :
    inPoly P x = edgesXor P.verts x := by
  unfold inPoly edgesXor
  have hzip : P.verts.zip (P.verts.rotate 1) =
      (List.finRange P.verts.length).map (fun i => (P.v i, P.v (P.next i))) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hidx : idx < P.verts.length := by simp at h2; exact h2
      simp only [List.getElem_zip, List.getElem_rotate, List.getElem_map, List.getElem_finRange]
      rfl
  rw [hzip, List.foldl_map]

/-- Zip-list form of `chainXor`: `chainXor x (a :: rest)` equals XOR over adjacent pairs in `a :: rest`. -/
lemma chainXor_eq_zip_foldl (x : Plane) :
    ∀ (l : List Plane),
      chainXor x l = (l.zip l.tail).foldl (fun acc p => xor acc (crossesRay p.1 p.2 x)) false
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [chainXor, List.tail_cons, List.zip_cons_cons, List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init]
    congr 1
    exact chainXor_eq_zip_foldl x (b :: rest)

lemma zip_append_singleton_eq {α : Type*} (a c : α) (rest : List α) :
    (a :: rest).zip (rest ++ [c]) =
      ((a :: rest).zip rest) ++ [((a :: rest).getLast (List.cons_ne_nil a rest), c)] := by
  induction rest generalizing a with
  | nil => simp
  | cons b tl ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons (List.cons_ne_nil b tl)]
    rw [ih b]

/-- Closed cycle decomposition: `edgesXor (a :: rest) x = xor (chainXor x (a :: rest)) (crossesRay last a x)`. -/
lemma edgesXor_cons_eq_chainXor (x : Plane) (a : Plane) (rest : List Plane) :
    edgesXor (a :: rest) x =
      xor (chainXor x (a :: rest)) (crossesRay ((a :: rest).getLast (List.cons_ne_nil a rest)) a x) := by
  unfold edgesXor
  rw [chainXor_eq_zip_foldl]
  have hrot : (a :: rest).rotate 1 = rest ++ [a] := by
    simp [List.rotate_cons_succ]
  rw [hrot, zip_append_singleton_eq, foldl_xor_append]
  simp

/-- Chain concatenation: `chainXor x (l₁ ++ a :: l₂) = xor (chainXor x (l₁ ++ [a])) (chainXor x (a :: l₂))`. -/
lemma chainXor_append (x : Plane) (l₁ : List Plane) (a : Plane) (l₂ : List Plane) :
    chainXor x (l₁ ++ a :: l₂) = xor (chainXor x (l₁ ++ [a])) (chainXor x (a :: l₂)) := by
  induction l₁ with
  | nil => simp [chainXor]
  | cons hd tl ih =>
    cases tl with
    | nil => simp [chainXor]
    | cons b tl' =>
      simp only [List.cons_append, chainXor] at ih ⊢
      rw [ih, Bool.xor_assoc]

/-- Chain reversal: `chainXor x l.reverse = chainXor x l` (using `crossesRay_symm`). -/
lemma chainXor_reverse (x : Plane) (l : List Plane) :
    chainXor x l.reverse = chainXor x l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have h1 : (a :: b :: tl).reverse = (b :: tl).reverse ++ [a] := by simp
      have h2 : (b :: tl).reverse = tl.reverse ++ [b] := by simp
      rw [h1, h2, List.append_assoc, List.singleton_append, chainXor_append]
      rw [← h2, ih]
      simp only [chainXor, crossesRay_symm b a x, Bool.false_xor, Bool.xor_comm]

/-- Rotation invariance of `edgesXor` in 3 lines! -/
lemma edgesXor_rotate (l : List Plane) (k : ℕ) (x : Plane) :
    edgesXor (l.rotate k) x = edgesXor l x := by
  unfold edgesXor
  have hzip : (l.rotate k).zip ((l.rotate k).rotate 1) = (l.zip (l.rotate 1)).rotate k := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hidx : idx < l.length := by simp at h1; exact h1
      simp only [List.getElem_zip, List.getElem_rotate, List.length_rotate, List.length_zip, min_self]
      congr 1
      congr 1
      rw [Nat.add_mod ((idx + 1) % l.length), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((idx + k) % l.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
  rw [hzip, foldl_xor_rotate]

/-- Reversal invariance of `edgesXor` in 5 lines! -/
lemma edgesXor_reverse (l : List Plane) (x : Plane) :
    edgesXor l.reverse x = edgesXor l x := by
  cases l with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [edgesXor]
    | cons b tl =>
      have hne : (a :: b :: tl).reverse ≠ [] := by simp
      have hne' : a :: b :: tl ≠ [] := by simp
      cases hr : (a :: b :: tl).reverse with
      | nil => exact False.elim (hne hr)
      | cons hd tail =>
        have hhd : hd = (a :: b :: tl).getLast hne' := by
          have h1 := List.getLast_eq_head_reverse hne'
          simp only [hr, List.head_cons] at h1; exact h1.symm
        have htl_last : (hd :: tail).getLast (List.cons_ne_nil hd tail) = a := by
          have h1 := List.getLast_reverse (l := a :: b :: tl) (h := hne)
          simp only [hr] at h1; exact h1
        rw [edgesXor_cons_eq_chainXor, edgesXor_cons_eq_chainXor, htl_last, ← hr,
          chainXor_reverse, hhd, crossesRay_symm a _ x]

/-- Exact 8-line collinear splitting identity for `crossesRay`: if `b = (1 - t) • a + t • c`
with `0 < t < 1`, then `crossesRay a c x = xor (crossesRay a b x) (crossesRay b c x)` for ALL `x`! -/
lemma crossesRay_collinear_xor {a b c x : Plane} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hb : b = (1 - t) • a + t • c) :
    crossesRay a c x = xor (crossesRay a b x) (crossesRay b c x) := by
  have hb0 : b 0 = (1 - t) * a 0 + t * c 0 := by
    have := congrArg (fun p : Plane => p 0) hb
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hb1 : b 1 = (1 - t) * a 1 + t * c 1 := by
    have := congrArg (fun p : Plane => p 1) hb
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  by_cases hhor : a 1 = c 1
  · have h1 : a 1 = b 1 := by rw [hb1, ← hhor]; ring
    have h2 : b 1 = c 1 := by rw [← h1, hhor]
    rw [crossesRay_horiz hhor, crossesRay_horiz h1, crossesRay_horiz h2]; rfl
  · have hab1 : b 1 - a 1 = t * (c 1 - a 1) := by rw [hb1]; ring
    have hbc1 : c 1 - b 1 = (1 - t) * (c 1 - a 1) := by rw [hb1]; ring
    have hne_ac : c 1 - a 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hhor)
    set L := a 0 + (x 1 - a 1) * (c 0 - a 0) / (c 1 - a 1)
    have hLab : a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) = L := by
      rw [hab1]; simp only [L, hb0]; field_simp [hne_ac, ne_of_gt ht0]; ring
    have hLbc : b 0 + (x 1 - b 1) * (c 0 - b 0) / (c 1 - b 1) = L := by
      rw [hbc1]; simp only [L, hb0, hb1]; field_simp [hne_ac, show 1 - t ≠ 0 by linarith]; ring
    unfold crossesRay
    rw [hLab, hLbc]
    change (decide ((x 1 < a 1) ≠ (x 1 < c 1)) && decide (x 0 < L)) =
           xor (decide ((x 1 < a 1) ≠ (x 1 < b 1)) && decide (x 0 < L))
               (decide ((x 1 < b 1) ≠ (x 1 < c 1)) && decide (x 0 < L))
    by_cases hL : x 0 < L
    · simp only [hL, decide_true, Bool.and_true]
      by_cases ha : x 1 < a 1 <;> by_cases hbb : x 1 < b 1 <;> by_cases hc : x 1 < c 1 <;> simp [ha, hbb, hc]
    · simp [hL]

/-- **Pointwise `edgesXor` diagonal split identity (5 lines!):**
For ANY `v0, vk`, lists `mid1, mid2`, and EVERY `x : Plane`:
`edgesXor ((v0 :: mid1) ++ vk :: mid2) x = xor (edgesXor ((v0 :: mid1) ++ [vk]) x) (edgesXor (v0 :: vk :: mid2) x)`. -/
lemma edgesXor_split (x : Plane) (v0 vk : Plane) (mid1 mid2 : List Plane) :
    edgesXor (v0 :: (mid1 ++ vk :: mid2)) x =
      xor (edgesXor (v0 :: (mid1 ++ [vk])) x) (edgesXor (v0 :: vk :: mid2) x) := by
  rw [edgesXor_cons_eq_chainXor, edgesXor_cons_eq_chainXor, edgesXor_cons_eq_chainXor]
  have hlast1 : (v0 :: (mid1 ++ [vk])).getLast (by simp) = vk := by
    have : v0 :: (mid1 ++ [vk]) = (v0 :: mid1) ++ [vk] := rfl
    simp only [this, List.getLast_append_singleton]
  have hlast_eq : (v0 :: (mid1 ++ vk :: mid2)).getLast (by simp) =
                  (v0 :: vk :: mid2).getLast (by simp) := by
    clear hlast1
    induction mid1 generalizing v0 with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.cons_append, List.getLast_cons (List.cons_ne_nil hd _),
        List.getLast_cons (List.cons_ne_nil vk _)]
      simpa only [List.getLast_cons (List.cons_ne_nil vk _)] using ih hd
  rw [hlast1, hlast_eq]
  have hch1 : chainXor x (v0 :: (mid1 ++ vk :: mid2)) =
      xor (chainXor x (v0 :: (mid1 ++ [vk]))) (chainXor x (vk :: mid2)) :=
    chainXor_append x (v0 :: mid1) vk mid2
  have hch2 : chainXor x (v0 :: vk :: mid2) = xor (crossesRay v0 vk x) (chainXor x (vk :: mid2)) := rfl
  rw [hch1, hch2, crossesRay_symm vk v0 x]
  cases chainXor x (v0 :: (mid1 ++ [vk])) <;> cases chainXor x (vk :: mid2) <;>
    cases crossesRay v0 vk x <;> cases crossesRay ((v0 :: vk :: mid2).getLast (by simp)) v0 x <;> rfl

/-! ### 4.1 Cyclic Rotation `rotatePoly` -/

/-- Helper index shift `(i + k) % m` on `Fin m`. -/
def finShift {m : ℕ} (hm : 0 < m) (k : ℕ) : Fin m ≃ Fin m where
  toFun i := ⟨(i.val + k) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + (m - k % m)) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    ext; dsimp only
    rw [Nat.mod_add_mod, add_assoc]
    have hlt : k % m < m := Nat.mod_lt k hm
    have h1 : k + (m - k % m) = (k / m + 1) * m := by
      calc k + (m - k % m) = m * (k / m) + k % m + (m - k % m) := by rw [Nat.div_add_mod]
        _ = m * (k / m) + m := by omega
        _ = (k / m + 1) * m := by ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; dsimp only
    rw [Nat.mod_add_mod, add_assoc]
    have hlt : k % m < m := Nat.mod_lt k hm
    have h1 : (m - k % m) + k = (k / m + 1) * m := by
      calc (m - k % m) + k = (m - k % m) + (m * (k / m) + k % m) := by rw [Nat.div_add_mod]
        _ = m * (k / m) + m := by omega
        _ = (k / m + 1) * m := by ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

lemma get_rotate_eq {α : Type*} (l : List α) (k : ℕ) (i : Fin (l.rotate k).length) :
    (l.rotate k).get i = l.get ⟨(i.val + k) % l.length,
      Nat.mod_lt _ (by have : i.val < l.length := (by simpa using i.isLt); omega)⟩ := by
  simp only [List.get_eq_getElem, List.getElem_rotate]

/-- Cyclically rotate a `SimplePoly` by `k` steps (`w'_i = w_{(i+k) % m}`). -/
def rotatePoly (P : SimplePoly) (k : ℕ) : SimplePoly where
  verts := P.verts.rotate k
  len_ge := by rw [List.length_rotate]; exact P.len_ge
  nodup := List.nodup_rotate.mpr P.nodup
  edges_disjoint := by
    intro i j; dsimp only; intro hij
    have hm : 0 < P.verts.length := by have := P.len_ge; omega
    let e : Fin (P.verts.rotate k).length ≃ Fin P.verts.length :=
      (finCongr (List.length_rotate P.verts k)).trans (finShift hm k)
    have hget : ∀ a : Fin (P.verts.rotate k).length, (P.verts.rotate k).get a = P.v (e a) :=
      fun a => get_rotate_eq P.verts k a
    have hnext : ∀ a : Fin (P.verts.rotate k).length,
        e ⟨(a.val + 1) % (P.verts.rotate k).length, Nat.mod_lt _ (by rw [List.length_rotate]; exact hm)⟩ =
        P.next (e a) := by
      intro a; ext
      simp only [e, finCongr, finShift, SimplePoly.next, Equiv.trans_apply, Equiv.coe_fn_mk,
        List.length_rotate, Fin.val_cast]
      rw [Nat.add_mod ((a.val + 1) % P.verts.length), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((a.val + k) % P.verts.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hbase := P.edges_disjoint_v (fun h => hij (e.injective h))
    rw [hget i, hget j, hget _, hget _, hnext i, hnext j]
    constructor
    · rintro ⟨h1, h2⟩
      exact hbase.1 ⟨fun h => h1 (e.injective (by rw [hnext]; exact h)),
                     fun h => h2 (e.injective (by rw [hnext]; exact h))⟩
    · intro h
      exact hbase.2 (by rw [← hnext i, h])

lemma rotatePoly_v (P : SimplePoly) (k : ℕ) (i : Fin (rotatePoly P k).verts.length) :
    (rotatePoly P k).v i = P.v ⟨(i.val + k) % P.verts.length,
      Nat.mod_lt _ (by have := P.len_ge; omega)⟩ :=
  get_rotate_eq P.verts k i

lemma rotatePoly_inPoly (P : SimplePoly) (k : ℕ) (x : Plane) :
    inPoly (rotatePoly P k) x = inPoly P x := by
  rw [inPoly_eq_edgesXor, inPoly_eq_edgesXor]
  exact edgesXor_rotate P.verts k x

lemma rotatePoly_polyAngle (P : SimplePoly) (k : ℕ) (i : Fin (rotatePoly P k).verts.length) :
    (rotatePoly P k).polyAngle i =
    P.polyAngle ⟨(i.val + k) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩ := by
  have hm : 0 < P.verts.length := by have := P.len_ge; omega
  have hlen : (rotatePoly P k).verts.length = P.verts.length := List.length_rotate P.verts k
  have hv0 : (rotatePoly P k).v i = P.v ⟨(i.val + k) % P.verts.length, Nat.mod_lt _ hm⟩ :=
    rotatePoly_v P k i
  have hv1 : (rotatePoly P k).v ((rotatePoly P k).next i) =
      P.v (P.next ⟨(i.val + k) % P.verts.length, Nat.mod_lt _ hm⟩) := by
    rw [rotatePoly_v]; congr 1; ext
    simp only [SimplePoly.next, hlen]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  have hv2 : (rotatePoly P k).v ((rotatePoly P k).prev i) =
      P.v (P.prev ⟨(i.val + k) % P.verts.length, Nat.mod_lt _ hm⟩) := by
    rw [rotatePoly_v]; congr 1; ext
    simp only [SimplePoly.prev, hlen]
    rw [Nat.mod_add_mod]
    have h2 : i.val + P.verts.length - 1 + k = (i.val + k) + (P.verts.length - 1) := by omega
    have h3 : (i.val + k) % P.verts.length + P.verts.length - 1 =
        (i.val + k) % P.verts.length + (P.verts.length - 1) := by omega
    rw [h2, h3, Nat.mod_add_mod]
  simp only [SimplePoly.polyAngle, hv0, hv1, hv2]

lemma rotatePoly_angleSum (P : SimplePoly) (k : ℕ) :
    angleSum (rotatePoly P k) = angleSum P := by
  have hm : 0 < P.verts.length := by have := P.len_ge; omega
  let e : Fin (rotatePoly P k).verts.length ≃ Fin P.verts.length :=
    (finCongr (List.length_rotate P.verts k)).trans (finShift hm k)
  unfold angleSum
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  exact rotatePoly_polyAngle P k i

lemma rotatePoly_leftSideVal (P : SimplePoly) (k : ℕ) :
    leftSideVal (rotatePoly P k) = leftSideVal P := by
  have hm : 0 < P.verts.length := by have := P.len_ge; omega
  set i0 : Fin (rotatePoly P k).verts.length := ⟨0, by simp [rotatePoly, hm]⟩
  set j0 : Fin P.verts.length := ⟨k % P.verts.length, Nat.mod_lt _ hm⟩
  have hv0 : (rotatePoly P k).v i0 = P.v j0 := by
    rw [rotatePoly_v]; congr 1; ext; simp [i0, j0]
  have hv1 : (rotatePoly P k).v ((rotatePoly P k).next i0) = P.v (P.next j0) := by
    rw [rotatePoly_v]; congr 1; ext
    simp only [SimplePoly.next, i0, j0, rotatePoly, List.length_rotate]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  have hang : (rotatePoly P k).polyAngle i0 = P.polyAngle j0 := by
    have := rotatePoly_polyAngle P k i0
    simpa [i0, j0] using this
  obtain ⟨δ1, hδ1, _, _, hclear1⟩ := vertex_clearance (rotatePoly P k) i0
  obtain ⟨δ2, hδ2, _, _, hclear2⟩ := vertex_clearance P j0
  set r := min (δ1 / 2) (δ2 / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  set uout := dirVec (P.v j0) (P.v (P.next j0))
  have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next j0)
  set umid := polarVec (unitAngle uout + P.polyAngle j0 / 2)
  have hmid_u : umid 0 ^ 2 + umid 1 ^ 2 = 1 := polarVec_unit _
  have hmid_ang : ccwAngle uout umid = P.polyAngle j0 / 2 :=
    ccwAngle_polarVec_of_Ioo hout (by linarith [(P.polyAngle_mem_Ioo j0).1])
      (by linarith [(P.polyAngle_mem_Ioo j0).2, Real.pi_pos])
  have hmid_left : 0 < ccwAngle uout umid ∧ ccwAngle uout umid < P.polyAngle j0 := by
    rw [hmid_ang]; constructor <;> linarith [(P.polyAngle_mem_Ioo j0).1]
  have hL1 := inPoly_eq_leftValAt (rotatePoly P k) i0 hδ1 hclear1 hmid_u (r := r) hr
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by simpa only [hv0, hv1, hang] using hmid_left)
  have hL2 := inPoly_eq_leftValAt P j0 hδ2 hclear2 hmid_u (r := r) hr
    (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hmid_left
  rw [← leftValAt_eq_leftSideVal (rotatePoly P k) i0, ← leftValAt_eq_leftSideVal P j0,
    ← hL1, ← hL2, hv0, rotatePoly_inPoly]

/-! ### 4.2 Polygon Reversal `reversePoly` -/

lemma get_reverse_eq {α : Type*} (l : List α) (i : Fin l.reverse.length) :
    l.reverse.get i = l.get ⟨l.length - 1 - i.val,
      by have : i.val < l.length := (by simpa using i.isLt); omega⟩ := by
  simp only [List.get_eq_getElem, List.getElem_reverse]

/-- Reverse the vertex order of a `SimplePoly` (`w'_i = w_{m-1-i}`). -/
def reversePoly (P : SimplePoly) : SimplePoly where
  verts := P.verts.reverse
  len_ge := by rw [List.length_reverse]; exact P.len_ge
  nodup := List.nodup_reverse.mpr P.nodup
  edges_disjoint := by
    intro i j; dsimp only; intro hij
    have hm := P.len_ge
    let revIdx : Fin P.verts.reverse.length → Fin P.verts.length :=
      fun a => ⟨P.verts.length - 1 - a.val, by have : a.val < P.verts.length := (by simpa using a.isLt); omega⟩
    have hrev_inj : Function.Injective revIdx := by
      intro a b hab
      have ha : a.val < P.verts.length := by simpa using a.isLt
      have hb : b.val < P.verts.length := by simpa using b.isLt
      have hv := congrArg Fin.val hab; dsimp only [revIdx] at hv
      ext; omega
    have hget : ∀ a, P.verts.reverse.get a = P.v (revIdx a) := fun a => get_reverse_eq P.verts a
    have hnext_rev : ∀ a : Fin P.verts.reverse.length,
        revIdx ⟨(a.val + 1) % P.verts.reverse.length, Nat.mod_lt _ (by rw [List.length_reverse]; omega)⟩ =
        P.prev (revIdx a) := by
      intro a
      have ha : a.val < P.verts.length := by simpa using a.isLt
      ext; simp only [revIdx, SimplePoly.prev, List.length_reverse]
      by_cases hl : a.val + 1 = P.verts.length
      · rw [hl, Nat.mod_self, Nat.sub_zero]
        have h0 : P.verts.length - 1 - a.val = 0 := by omega
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
        have h1 : P.verts.length - 1 - a.val + P.verts.length - 1 =
            (P.verts.length - 1 - (a.val + 1)) + P.verts.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let ei := P.prev (revIdx i)
    let ej := P.prev (revIdx j)
    have hnei : P.next ei = revIdx i := P.next_prev _
    have hnej : P.next ej = revIdx j := P.next_prev _
    have hei_ne_ej : ei ≠ ej := fun h =>
      hij (hrev_inj (by rw [← hnei, ← hnej, h]))
    have hseg_eq : ∀ a : Fin P.verts.reverse.length,
        closedSeg (P.verts.reverse.get a)
          (P.verts.reverse.get ⟨(a.val + 1) % P.verts.reverse.length,
            Nat.mod_lt _ (by rw [List.length_reverse]; omega)⟩) =
        closedSeg (P.v (P.prev (revIdx a))) (P.v (P.next (P.prev (revIdx a)))) := by
      intro a; rw [hget, hget, hnext_rev, P.next_prev, closedSeg_symm]
    rw [hseg_eq i, hseg_eq j]
    have hbase := P.edges_disjoint_v (Ne.symm hei_ne_ej)
    constructor
    · rintro ⟨h1, h2⟩
      exact (hbase.1 ⟨fun h => h1 (hrev_inj (by rw [hnext_rev i]; exact h.symm.trans hnej)),
                      fun h => h2 (hrev_inj (by rw [hnext_rev j]; exact h.symm.trans hnei))⟩).symm
    · intro h
      have heq : P.next ej = ei := by rw [hnej, ← h, hnext_rev i]
      rw [Set.inter_comm, hget j]
      change closedSeg (P.v ej) (P.v (P.next ej)) ∩ closedSeg (P.v ei) (P.v (P.next ei)) = {P.v (revIdx j)}
      rw [hbase.2 heq, ← heq, hnej]

lemma reversePoly_v (P : SimplePoly) (i : Fin (reversePoly P).verts.length) :
    (reversePoly P).v i = P.v ⟨P.verts.length - 1 - i.val,
      by have := i.isLt; simp only [reversePoly, List.length_reverse] at this; omega⟩ :=
  get_reverse_eq P.verts i

lemma reversePoly_inPoly (P : SimplePoly) (x : Plane) :
    inPoly (reversePoly P) x = inPoly P x := by
  rw [inPoly_eq_edgesXor, inPoly_eq_edgesXor]
  exact edgesXor_reverse P.verts x

lemma reversePoly_polyAngle (P : SimplePoly) (i : Fin (reversePoly P).verts.length) :
    (reversePoly P).polyAngle i =
    2 * Real.pi - P.polyAngle ⟨P.verts.length - 1 - i.val,
      by have := i.isLt; simp only [reversePoly, List.length_reverse] at this; omega⟩ := by
  have hm := P.len_ge
  have hi : i.val < P.verts.length := by
    have := i.isLt; simp only [reversePoly, List.length_reverse] at this; exact this
  set j : Fin P.verts.length := ⟨P.verts.length - 1 - i.val, by omega⟩
  have hv0 : (reversePoly P).v i = P.v j := reversePoly_v P i
  have hv_next : (reversePoly P).v ((reversePoly P).next i) = P.v (P.prev j) := by
    rw [reversePoly_v]; congr 1; ext
    simp only [j, SimplePoly.prev, SimplePoly.next, reversePoly, List.length_reverse]
    by_cases hl : i.val + 1 = P.verts.length
    · rw [hl, Nat.mod_self, Nat.sub_zero]
      have h0 : P.verts.length - 1 - i.val = 0 := by omega
      rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      have h2 : P.verts.length - 1 - i.val + P.verts.length - 1 =
          (P.verts.length - 1 - (i.val + 1)) + P.verts.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hv_prev : (reversePoly P).v ((reversePoly P).prev i) = P.v (P.next j) := by
    rw [reversePoly_v]; congr 1; ext
    simp only [j, SimplePoly.prev, SimplePoly.next, reversePoly, List.length_reverse]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.sub_zero,
        show P.verts.length - 1 + 1 = P.verts.length by omega, Nat.mod_self]; omega
    · have h1 : (i.val + P.verts.length - 1) % P.verts.length = i.val - 1 := by
        rw [show i.val + P.verts.length - 1 = (i.val - 1) + P.verts.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [SimplePoly.polyAngle, hv0, hv_next, hv_prev]
  have hsym := ccwAngle_add_symm (dirVec_unit (P.v_ne_next j)) (dirVec_unit (P.v_ne_prev j))
    (P.dirVec_next_ne_prev j)
  linarith

lemma reversePoly_angleSum (P : SimplePoly) :
    angleSum (reversePoly P) = 2 * (P.verts.length : ℝ) * Real.pi - angleSum P := by
  let e : Fin (reversePoly P).verts.length ≃ Fin P.verts.length :=
    (finCongr List.length_reverse).trans Fin.revPerm
  unfold angleSum
  have hsum : ∑ i : Fin (reversePoly P).verts.length, (reversePoly P).polyAngle i =
      ∑ i : Fin (reversePoly P).verts.length, (2 * Real.pi - P.polyAngle (e i)) := by
    apply Finset.sum_congr rfl
    intro i _
    have he : e i = ⟨P.verts.length - 1 - i.val,
        by have := i.isLt; simp only [reversePoly, List.length_reverse] at this; omega⟩ := by
      ext
      change (Fin.rev (finCongr List.length_reverse i)).val = P.verts.length - 1 - i.val
      rw [Fin.val_rev]; dsimp only [finCongr, Equiv.coe_fn_mk, Fin.cast]; omega
    rw [he]; exact reversePoly_polyAngle P i
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Equiv.sum_comp e, show (reversePoly P).verts.length = P.verts.length from List.length_reverse,
    nsmul_eq_mul]
  ring

lemma reversePoly_leftSideVal (P : SimplePoly) :
    leftSideVal (reversePoly P) = !(leftSideVal P) := by
  have hm := P.len_ge
  set i0 : Fin (reversePoly P).verts.length := ⟨0, by simp [reversePoly]; omega⟩
  set j0 : Fin P.verts.length := ⟨P.verts.length - 1, by omega⟩
  have hv0 : (reversePoly P).v i0 = P.v j0 := by rw [reversePoly_v]; simp [i0, j0]
  have hv_next : (reversePoly P).v ((reversePoly P).next i0) = P.v (P.prev j0) := by
    rw [reversePoly_v]; congr 1; ext
    simp only [i0, j0, SimplePoly.next, SimplePoly.prev, reversePoly, List.length_reverse]
    rw [Nat.mod_eq_of_lt (by omega),
      show P.verts.length - 1 + P.verts.length - 1 = (P.verts.length - 2) + P.verts.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨δ1, hδ1, _, _, hclear1⟩ := vertex_clearance (reversePoly P) i0
  obtain ⟨δ2, hδ2, _, _, hclear2⟩ := vertex_clearance P j0
  set r := min (δ1 / 2) (δ2 / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  set uoutP := dirVec (P.v j0) (P.v (P.next j0))
  set uinP := dirVec (P.v j0) (P.v (P.prev j0))
  have houtP : uoutP 0 ^ 2 + uoutP 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next j0)
  have hinP : uinP 0 ^ 2 + uinP 1 ^ 2 = 1 := dirVec_unit (P.v_ne_prev j0)
  set umid := polarVec (unitAngle uoutP + (P.polyAngle j0 + 2 * Real.pi) / 2)
  have hmid_u : umid 0 ^ 2 + umid 1 ^ 2 = 1 := polarVec_unit _
  have hmid_angP : ccwAngle uoutP umid = (P.polyAngle j0 + 2 * Real.pi) / 2 :=
    ccwAngle_polarVec_of_Ioo houtP (by linarith [(P.polyAngle_mem_Ioo j0).1, Real.pi_pos])
      (by linarith [(P.polyAngle_mem_Ioo j0).2])
  have hmid_rightP : P.polyAngle j0 < ccwAngle uoutP umid := by
    rw [hmid_angP]; linarith [(P.polyAngle_mem_Ioo j0).2]
  have hmid_leftR : 0 < ccwAngle uinP umid ∧ ccwAngle uinP umid < (reversePoly P).polyAngle i0 := by
    have hadd := ccwAngle_add houtP hinP hmid_u (le_of_lt hmid_rightP)
    have hθP : ccwAngle uoutP uinP = P.polyAngle j0 := rfl
    have hθR : (reversePoly P).polyAngle i0 = 2 * Real.pi - P.polyAngle j0 := by
      have := reversePoly_polyAngle P i0; simpa [i0, j0] using this
    rw [hθP, hmid_angP] at hadd
    rw [hθR]; constructor <;> linarith [(P.polyAngle_mem_Ioo j0).2]
  have h1 := inPoly_eq_leftValAt (reversePoly P) i0 hδ1 hclear1 hmid_u (r := r) hr
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by simpa only [hv0, hv_next] using hmid_leftR)
  have h2 := inPoly_eq_rightValAt P j0 hδ2 hclear2 hmid_u (r := r) hr
    (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hmid_rightP
  rw [← leftValAt_eq_leftSideVal (reversePoly P) i0, ← rightSideVal_eq_not_leftSideVal P,
    ← rightValAt_eq_rightSideVal P j0, ← h1, ← h2, hv0, reversePoly_inPoly]

/-! ### 4.3 Collinear-Vertex Removal (`polyAngle P 0 = π`) -/

/-- Deleting vertex `0` when `P.polyAngle 0 = π` yields a simple `(m-1)`-gon `P'` with identical
`inPoly`, identical `leftSideVal`, and `angleSum P = π + angleSum P'`. -/
lemma remove_collinear_zero (P : SimplePoly) (hm4 : 4 ≤ P.verts.length)
    (hcol : P.polyAngle ⟨0, by omega⟩ = Real.pi) :
    ∃ P' : SimplePoly, P'.verts.length = P.verts.length - 1 ∧
      leftSideVal P' = leftSideVal P ∧
      angleSum P = Real.pi + angleSum P' := by
  set i0 : Fin P.verts.length := ⟨0, by omega⟩
  set i1 : Fin P.verts.length := ⟨1, by omega⟩
  set ilast : Fin P.verts.length := ⟨P.verts.length - 1, by omega⟩
  have hnext0 : P.next i0 = i1 := by
    ext; simp [SimplePoly.next, i0, i1, Nat.mod_eq_of_lt (show 1 < P.verts.length by omega)]
  have hprev0 : P.prev i0 = ilast := by
    ext; simp [SimplePoly.prev, i0, ilast, Nat.mod_eq_of_lt (show P.verts.length - 1 < P.verts.length by omega)]
  have hlast_next : P.next ilast = i0 := by
    ext; simp [SimplePoly.next, ilast, i0, show P.verts.length - 1 + 1 = P.verts.length by omega]
  have hdir_opp : dirVec (P.v i0) (P.v ilast) = -dirVec (P.v i0) (P.v i1) := by
    have h := (ccwAngle_eq_pi_iff (dirVec_unit (P.v_ne_next i0)) (dirVec_unit (P.v_ne_prev i0))).mp hcol
    simpa only [hnext0, hprev0] using h
  set d1 := dist (P.v i0) (P.v i1)
  set d2 := dist (P.v i0) (P.v ilast)
  have hd1 : 0 < d1 := dist_pos.mpr (by rw [← hnext0]; exact P.v_ne_next i0)
  have hd2 : 0 < d2 := dist_pos.mpr (by rw [← hprev0]; exact P.v_ne_prev i0)
  set t0 := d2 / (d1 + d2)
  have ht0_pos : 0 < t0 := by positivity
  have ht0_lt1 : t0 < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hv0_comb : P.v i0 = (1 - t0) • P.v ilast + t0 • P.v i1 := by
    have h1 := dirVec_eq_smul (show P.v i0 ≠ P.v i1 by rw [← hnext0]; exact P.v_ne_next i0)
    have h2 := dirVec_eq_smul (show P.v i0 ≠ P.v ilast by rw [← hprev0]; exact P.v_ne_prev i0)
    rw [hdir_opp, smul_neg] at h2
    ext c
    have hc1 := congrArg (fun p : Plane => p c) h1
    have hc2 := congrArg (fun p : Plane => p c) h2
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hc1 hc2
    simp only [t0, d1, d2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum_ne : dist (P.v i0) (P.v i1) + dist (P.v i0) (P.v ilast) ≠ 0 := by positivity
    field_simp [hsum_ne]
    nlinarith [hc1, hc2]
  have hseg_union : closedSeg (P.v ilast) (P.v i1) =
      closedSeg (P.v ilast) (P.v i0) ∪ closedSeg (P.v i0) (P.v i1) := by
    ext z; simp only [Set.mem_union]
    constructor
    · rintro ⟨s, hs0, hs1, rfl⟩
      by_cases hs : s ≤ t0
      · left
        refine ⟨s / t0, div_nonneg hs0 (le_of_lt ht0_pos), (div_le_one ht0_pos).mpr hs, ?_⟩
        rw [hv0_comb]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt ht0_pos]; ring
      · right; push Not at hs
        refine ⟨(s - t0) / (1 - t0), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        rw [hv0_comb]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [show 1 - t0 ≠ 0 by linarith]; ring
    · rintro (⟨s, hs0, hs1, rfl⟩ | ⟨s, hs0, hs1, rfl⟩)
      · refine ⟨s * t0, by positivity, by nlinarith, ?_⟩
        rw [hv0_comb]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · refine ⟨t0 + s * (1 - t0), by nlinarith, by nlinarith, ?_⟩
        rw [hv0_comb]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have htail_len : P.verts.tail.length = P.verts.length - 1 := List.length_tail
  have htail_get : ∀ a : Fin P.verts.tail.length,
      P.verts.tail.get a = P.v ⟨a.val + 1, by omega⟩ := fun a => by
    simp only [SimplePoly.v, List.get_eq_getElem, List.getElem_tail]
  have htail_nodup : P.verts.tail.Nodup := by
    have hnd := P.nodup
    cases h : P.verts with
    | nil => simp [h] at hm4
    | cons hd tl => rw [h] at hnd; exact (List.nodup_cons.mp hnd).2
  let P' : SimplePoly := {
    verts := P.verts.tail
    len_ge := by omega
    nodup := htail_nodup
    edges_disjoint := by
      intro a b; dsimp only; intro hab
      have ha : a.val < P.verts.length - 1 := by omega
      have hb : b.val < P.verts.length - 1 := by omega
      let lift : Fin P.verts.tail.length → Fin P.verts.length := fun c => ⟨c.val + 1, by omega⟩
      have hl_inj : Function.Injective lift := fun x y hxy => by
        ext; have := congrArg Fin.val hxy; dsimp [lift] at this; omega
      have hl_next : ∀ c : Fin P.verts.tail.length, c.val + 1 < P.verts.tail.length →
          lift ⟨(c.val + 1) % P.verts.tail.length, Nat.mod_lt _ (by omega)⟩ = P.next (lift c) := by
        intro c hc; ext; simp only [lift, SimplePoly.next]
        rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
      have hlast_eq : ∀ c : Fin P.verts.tail.length, c.val + 1 = P.verts.tail.length →
          lift c = ilast ∧ lift ⟨(c.val + 1) % P.verts.tail.length, Nat.mod_lt _ (by omega)⟩ = i1 := by
        intro c hc; constructor
        · ext; simp only [lift, ilast]; omega
        · ext; simp only [lift, i1, hc, Nat.mod_self]
      have hseg_is : ∀ c : Fin P.verts.tail.length,
          (c.val + 1 < P.verts.tail.length →
            closedSeg (P.verts.tail.get c)
              (P.verts.tail.get ⟨(c.val + 1) % P.verts.tail.length, Nat.mod_lt _ (by omega)⟩) =
            closedSeg (P.v (lift c)) (P.v (P.next (lift c)))) ∧
          (c.val + 1 = P.verts.tail.length →
            closedSeg (P.verts.tail.get c)
              (P.verts.tail.get ⟨(c.val + 1) % P.verts.tail.length, Nat.mod_lt _ (by omega)⟩) =
            closedSeg (P.v ilast) (P.v i0) ∪ closedSeg (P.v i0) (P.v i1)) := by
        intro c; constructor
        · intro hc
          rw [htail_get, htail_get]
          change closedSeg (P.v (lift c)) (P.v (lift _)) = _
          rw [hl_next c hc]
        · intro hc
          rw [htail_get, htail_get]
          change closedSeg (P.v (lift c)) (P.v (lift _)) = _
          rw [(hlast_eq c hc).1, (hlast_eq c hc).2, hseg_union]
      have hvs_merged : ∀ k : Fin P.verts.length, 1 ≤ k.val → k.val + 1 < P.verts.length →
          (k ≠ i1 ∧ P.next k ≠ ilast →
            Disjoint (closedSeg (P.v k) (P.v (P.next k)))
                     (closedSeg (P.v ilast) (P.v i0) ∪ closedSeg (P.v i0) (P.v i1))) ∧
          (k = i1 → (closedSeg (P.v ilast) (P.v i0) ∪ closedSeg (P.v i0) (P.v i1)) ∩
                     closedSeg (P.v k) (P.v (P.next k)) = {P.v i1}) ∧
          (P.next k = ilast → closedSeg (P.v k) (P.v (P.next k)) ∩
                     (closedSeg (P.v ilast) (P.v i0) ∪ closedSeg (P.v i0) (P.v i1)) = {P.v ilast}) := by
        intro k hk1 hkl
        have hk_ne_0 : k ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
        have hk_ne_last : k ≠ ilast := fun h => by have := congrArg Fin.val h; simp [ilast] at this; omega
        have hnk_ne_0 : P.next k ≠ i0 := by
          intro h; have := congrArg Fin.val h; simp [SimplePoly.next, i0] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hk_ne_1, hnk_ne_last⟩
          rw [Set.disjoint_union_right]
          constructor
          · have h1 := (P.edges_disjoint_v hk_ne_last).1 ⟨hnk_ne_last, by rw [hlast_next]; exact hk_ne_0.symm⟩
            rwa [hlast_next] at h1
          · have h2 := (P.edges_disjoint_v hk_ne_0).1 ⟨hnk_ne_0, by rw [hnext0]; exact hk_ne_1.symm⟩
            rwa [hnext0] at h2
        · intro rfl
          have hd_last := (P.edges_disjoint_v (i := ilast) (j := i1)
            (fun h => by have := congrArg Fin.val h; simp [ilast, i1] at this; omega)).1
            ⟨by rw [hlast_next]; intro h; have := congrArg Fin.val h; simp [i0, i1] at this,
             by intro h; have := congrArg Fin.val h; simp [SimplePoly.next, i1, ilast] at this
                rw [Nat.mod_eq_of_lt (by omega)] at this; omega⟩
          rw [hlast_next] at hd_last
          have hi_0 := (P.edges_disjoint_v (i := i0) (j := i1)
            (fun h => by have := congrArg Fin.val h; simp [i0, i1] at this)).2 hnext0
          rw [hnext0] at hi_0
          rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp hd_last, hi_0, Set.empty_union]
        · intro hnk
          have hd_0 := (P.edges_disjoint_v hk_ne_0).1
            ⟨hnk_ne_0, by rw [hnext0]; intro h; subst h
                          have := congrArg Fin.val hnk; simp [SimplePoly.next, i1, ilast] at this
                          rw [Nat.mod_eq_of_lt (by omega)] at this; omega⟩
          rw [hnext0] at hd_0
          have hi_last := (P.edges_disjoint_v hk_ne_last).2 hnk
          rw [hlast_next] at hi_last
          rw [Set.inter_union_distrib_left, hi_last, Set.disjoint_iff_inter_eq_empty.mp hd_0, Set.union_empty]
      by_cases ha_last : a.val + 1 = P.verts.tail.length
      · have hb_lt : b.val + 1 < P.verts.tail.length := by omega
        rw [(hseg_is a).2 ha_last, (hseg_is b).1 hb_lt]
        have hvm := hvs_merged (lift b) (by simp [lift]) (by simp [lift]; omega)
        constructor
        · rintro ⟨h1, h2⟩
          have hb_ne1 : lift b ≠ i1 := by
            intro h; apply h1; ext; have := congrArg Fin.val h; simp [lift, i1, ha_last] at this ⊢; omega
          have hnb_ne_last : P.next (lift b) ≠ ilast := by
            intro h; apply h2; ext; have := congrArg Fin.val h
            simp only [lift, SimplePoly.next, ilast, Nat.mod_eq_of_lt (show b.val + 1 + 1 < P.verts.length by omega)] at this
            dsimp only; rw [Nat.mod_eq_of_lt hb_lt]; omega
          exact (hvm.1 ⟨hb_ne1, hnb_ne_last⟩).symm
        · intro h
          have hb0 : b.val = 0 := by have := congrArg Fin.val h; simp [ha_last] at this; exact this.symm
          have hlb1 : lift b = i1 := by ext; simp [lift, i1, hb0]
          rw [htail_get b, hvm.2.1 hlb1]
          congr 2; exact hlb1.symm
      · have ha_lt : a.val + 1 < P.verts.tail.length := by omega
        by_cases hb_last : b.val + 1 = P.verts.tail.length
        · rw [(hseg_is a).1 ha_lt, (hseg_is b).2 hb_last]
          have hvm := hvs_merged (lift a) (by simp [lift]) (by simp [lift]; omega)
          constructor
          · rintro ⟨h1, h2⟩
            have ha_ne1 : lift a ≠ i1 := by
              intro h; apply h2; ext; have := congrArg Fin.val h; simp [lift, i1, hb_last] at this ⊢; omega
            have hna_ne_last : P.next (lift a) ≠ ilast := by
              intro h; apply h1; ext; have := congrArg Fin.val h
              simp only [lift, SimplePoly.next, ilast, Nat.mod_eq_of_lt (show a.val + 1 + 1 < P.verts.length by omega)] at this
              dsimp only; rw [Nat.mod_eq_of_lt ha_lt]; omega
            exact hvm.1 ⟨ha_ne1, hna_ne_last⟩
          · intro h
            have ha_prev : a.val + 1 = b.val := by
              have := congrArg Fin.val h; dsimp only at this; rw [Nat.mod_eq_of_lt ha_lt] at this; exact this
            have hna_last : P.next (lift a) = ilast := by
              ext; simp [lift, SimplePoly.next, ilast,
                Nat.mod_eq_of_lt (show a.val + 1 + 1 < P.verts.length by omega)]; omega
            rw [htail_get b, hvm.2.2 hna_last]
            congr 2; exact (hlast_eq b hb_last).1.symm
        · have hb_lt : b.val + 1 < P.verts.tail.length := by omega
          rw [(hseg_is a).1 ha_lt, (hseg_is b).1 hb_lt]
          have hbase := P.edges_disjoint_v (fun h => hab (hl_inj h))
          constructor
          · rintro ⟨h1, h2⟩
            apply hbase.1
            constructor
            · intro h; apply h1; ext; have := congrArg Fin.val h
              simp only [lift, SimplePoly.next, Nat.mod_eq_of_lt (show a.val + 1 + 1 < P.verts.length by omega)] at this
              dsimp only; rw [Nat.mod_eq_of_lt ha_lt]; omega
            · intro h; apply h2; ext; have := congrArg Fin.val h
              simp only [lift, SimplePoly.next, Nat.mod_eq_of_lt (show b.val + 1 + 1 < P.verts.length by omega)] at this
              dsimp only; rw [Nat.mod_eq_of_lt hb_lt]; omega
          · intro h
            have heq : P.next (lift a) = lift b := by
              ext; have := congrArg Fin.val h; dsimp only at this; rw [Nat.mod_eq_of_lt ha_lt] at this
              simp [lift, SimplePoly.next,
                Nat.mod_eq_of_lt (show a.val + 1 + 1 < P.verts.length by omega)]; omega
            rw [htail_get b]
            exact hbase.2 heq
  }
  have hP'_len : P'.verts.length = P.verts.length - 1 := htail_len
  have hP'_v : ∀ a : Fin P'.verts.length, P'.v a = P.v ⟨a.val + 1, by omega⟩ := htail_get
  -- 5-line proof of `inPoly P' x = inPoly P x` for ALL `x` via `edgesXor` + `crossesRay_collinear_xor`!
  have hin_eq : ∀ x : Plane, inPoly P' x = inPoly P x := by
    intro x
    rw [inPoly_eq_edgesXor, inPoly_eq_edgesXor]
    have hcons : ∃ rest : List Plane, P.verts = P.v i0 :: P.v i1 :: rest := by
      cases hv : P.verts with
      | nil => simp [hv] at hm4
      | cons a l1 =>
        cases l1 with
        | nil => simp [hv] at hm4
        | cons b rest =>
          have ha : a = P.v i0 := by simp [SimplePoly.v, i0, hv]
          have hb : b = P.v i1 := by simp [SimplePoly.v, i1, hv]
          exact ⟨rest, by rw [ha, hb]⟩
    obtain ⟨rest, hverts⟩ := hcons
    have htail_eq : P'.verts = P.v i1 :: rest := by simp [P', hverts]
    have hlast_eq : (P.v i1 :: rest).getLast (by simp) = P.v ilast := by
      have hneP : P.verts ≠ [] := fun h => by simp [h] at hm4
      have h0 : P.verts.getLast hneP = P.v ilast := by
        rw [List.getLast_eq_getElem]; rfl
      rw [← h0]
      simp only [hverts, List.getLast_cons (List.cons_ne_nil (P.v i1) rest)]
    rw [htail_eq, hverts, edgesXor_cons_eq_chainXor, edgesXor_cons_eq_chainXor]
    have hlast_eq2 : (P.v i0 :: P.v i1 :: rest).getLast (by simp) = P.v ilast := by
      rw [List.getLast_cons (by simp), hlast_eq]
    rw [hlast_eq, hlast_eq2]
    change xor (chainXor x (P.v i1 :: rest)) (crossesRay (P.v ilast) (P.v i1) x) =
           xor (xor (crossesRay (P.v i0) (P.v i1) x) (chainXor x (P.v i1 :: rest)))
               (crossesRay (P.v ilast) (P.v i0) x)
    rw [crossesRay_collinear_xor ht0_pos ht0_lt1 hv0_comb]
    cases chainXor x (P.v i1 :: rest) <;> cases crossesRay (P.v ilast) (P.v i0) x <;>
      cases crossesRay (P.v i0) (P.v i1) x <;> rfl
  refine ⟨P', hP'_len, ?_, ?_⟩
  · set a1 : Fin P'.verts.length := ⟨1, by omega⟩
    set b2 : Fin P.verts.length := ⟨2, by omega⟩
    have hv_a1 : P'.v a1 = P.v b2 := hP'_v a1
    have hv_a1_prev : P'.v (P'.prev a1) = P.v (P.prev b2) := by
      have hp1 : P'.prev a1 = ⟨0, by omega⟩ := by
        ext; simp [SimplePoly.prev, a1, hP'_len]
      have hp2 : P.prev b2 = i1 := by
        ext; simp [SimplePoly.prev, b2, i1, Nat.mod_eq_of_lt (show 1 < P.verts.length by omega)]
      rw [hp1, hp2, hP'_v]
    have hv_a1_next : P'.v (P'.next a1) = P.v (P.next b2) := by
      have hn1 : P'.next a1 = ⟨2, by omega⟩ := by
        ext; simp [SimplePoly.next, a1, hP'_len, Nat.mod_eq_of_lt (show 2 < P.verts.length - 1 by omega)]
      have hn2 : P.next b2 = ⟨3, by omega⟩ := by
        ext; simp [SimplePoly.next, b2, Nat.mod_eq_of_lt (show 3 < P.verts.length by omega)]
      rw [hn1, hn2, hP'_v]
    have hang_eq : P'.polyAngle a1 = P.polyAngle b2 := by
      simp only [SimplePoly.polyAngle, hv_a1, hv_a1_next, hv_a1_prev]
    obtain ⟨δ1, hδ1, _, _, hclear1⟩ := vertex_clearance P' a1
    obtain ⟨δ2, hδ2, _, _, hclear2⟩ := vertex_clearance P b2
    set r := min (δ1 / 2) (δ2 / 2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    set uout := dirVec (P.v b2) (P.v (P.next b2))
    have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next b2)
    set umid := polarVec (unitAngle uout + P.polyAngle b2 / 2)
    have hmid_u : umid 0 ^ 2 + umid 1 ^ 2 = 1 := polarVec_unit _
    have hmid_ang : ccwAngle uout umid = P.polyAngle b2 / 2 :=
      ccwAngle_polarVec_of_Ioo hout (by linarith [(P.polyAngle_mem_Ioo b2).1])
        (by linarith [(P.polyAngle_mem_Ioo b2).2, Real.pi_pos])
    have hmid_left : 0 < ccwAngle uout umid ∧ ccwAngle uout umid < P.polyAngle b2 := by
      rw [hmid_ang]; constructor <;> linarith [(P.polyAngle_mem_Ioo b2).1]
    have hL1 := inPoly_eq_leftValAt P' a1 hδ1 hclear1 hmid_u (r := r) hr
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (by simpa only [hv_a1, hv_a1_next, hang_eq] using hmid_left)
    have hL2 := inPoly_eq_leftValAt P b2 hδ2 hclear2 hmid_u (r := r) hr
      (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hmid_left
    rw [← leftValAt_eq_leftSideVal P' a1, ← leftValAt_eq_leftSideVal P b2, ← hL1, ← hL2, hv_a1]
    exact hin_eq _
  · have hdir1 : dirVec (P.v i1) (P.v ilast) = dirVec (P.v i1) (P.v i0) := by
      have hv_mem : P.v i0 ∈ closedSeg (P.v i1) (P.v ilast) := by
        rw [closedSeg_symm]; exact ⟨t0, le_of_lt ht0_pos, le_of_lt ht0_lt1, hv0_comb⟩
      have hne1 : P.v i1 ≠ P.v ilast := fun h => by
        have := congrArg Fin.val (P.v_inj h); simp [i1, ilast] at this; omega
      have hne0 : P.v i0 ≠ P.v i1 := by rw [← hnext0]; exact P.v_ne_next i0
      exact (dirVec_of_mem_closedSeg hv_mem hne0 hne1).symm
    have hdir_last : dirVec (P.v ilast) (P.v i1) = dirVec (P.v ilast) (P.v i0) := by
      have hv_mem : P.v i0 ∈ closedSeg (P.v ilast) (P.v i1) :=
        ⟨t0, le_of_lt ht0_pos, le_of_lt ht0_lt1, hv0_comb⟩
      have hne1 : P.v ilast ≠ P.v i1 := fun h => by
        have := congrArg Fin.val (P.v_inj h); simp [i1, ilast] at this; omega
      have hne0 : P.v i0 ≠ P.v ilast := by rw [← hprev0]; exact P.v_ne_prev i0
      exact (dirVec_of_mem_closedSeg hv_mem hne0 hne1).symm
    have hang_all : ∀ a : Fin P'.verts.length,
        P'.polyAngle a = P.polyAngle ⟨a.val + 1, by omega⟩ := by
      intro a
      have ha : a.val < P.verts.length - 1 := by omega
      have hv0 : P'.v a = P.v ⟨a.val + 1, by omega⟩ := hP'_v a
      have hdir_n : dirVec (P'.v a) (P'.v (P'.next a)) =
          dirVec (P.v ⟨a.val + 1, by omega⟩) (P.v (P.next ⟨a.val + 1, by omega⟩)) := by
        rw [hv0]
        by_cases hal : a.val + 1 = P.verts.length - 1
        · have hna : P'.next a = ⟨0, by omega⟩ := by
            ext; simp [SimplePoly.next, hP'_len, hal]
          have hlift : (⟨a.val + 1, by omega⟩ : Fin P.verts.length) = ilast := by ext; simp [ilast, hal]
          rw [hna, hP'_v, hlift, hlast_next]; exact hdir_last
        · have hna : P'.next a = ⟨a.val + 1, by omega⟩ := by
            ext; simp [SimplePoly.next, hP'_len, Nat.mod_eq_of_lt (show a.val + 1 < P.verts.length - 1 by omega)]
          have hnp : P.next ⟨a.val + 1, by omega⟩ = ⟨a.val + 2, by omega⟩ := by
            ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (show a.val + 1 + 1 < P.verts.length by omega)]
          rw [hna, hP'_v, hnp]
      have hdir_p : dirVec (P'.v a) (P'.v (P'.prev a)) =
          dirVec (P.v ⟨a.val + 1, by omega⟩) (P.v (P.prev ⟨a.val + 1, by omega⟩)) := by
        rw [hv0]
        by_cases ha0 : a.val = 0
        · have hpa : P'.prev a = ⟨P.verts.length - 2, by omega⟩ := by
            ext; simp [SimplePoly.prev, hP'_len, ha0]; omega
          have hlift : (⟨a.val + 1, by omega⟩ : Fin P.verts.length) = i1 := by ext; simp [i1, ha0]
          have hp1 : P.prev i1 = i0 := by
            ext; simp [SimplePoly.prev, i1, i0, show 1 + P.verts.length - 1 = P.verts.length by omega]
          have hv_l : P'.v (P'.prev a) = P.v ilast := by
            rw [hpa, hP'_v]; congr 1; ext; simp [ilast]; omega
          rw [hv_l, hlift, hp1]; exact hdir1
        · have hpa : P'.prev a = ⟨a.val - 1, by omega⟩ := by
            ext; simp [SimplePoly.prev, hP'_len]
            rw [show a.val + (P.verts.length - 1) - 1 = (a.val - 1) + (P.verts.length - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hpp : P.prev ⟨a.val + 1, by omega⟩ = ⟨a.val, by omega⟩ := by
            ext; simp [SimplePoly.prev, Nat.mod_eq_of_lt (show a.val < P.verts.length by omega)]
          have hvv : P'.v (P'.prev a) = P.v ⟨a.val, by omega⟩ := by
            rw [hpa, hP'_v]; congr 1; ext; dsimp only; omega
          rw [hvv, hpp]
      simp only [SimplePoly.polyAngle, hdir_n, hdir_p]
    unfold angleSum
    have hpeel : ∑ i : Fin P.verts.length, P.polyAngle i =
        P.polyAngle i0 + ∑ a : Fin (P.verts.length - 1), P.polyAngle ⟨a.val + 1, by omega⟩ := by
      have hm1 : P.verts.length = (P.verts.length - 1) + 1 := by omega
      let e : Fin ((P.verts.length - 1) + 1) ≃ Fin P.verts.length := finCongr hm1.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      congr 1
    rw [hpeel, hcol]
    congr 1
    let e' : Fin P'.verts.length ≃ Fin (P.verts.length - 1) := finCongr hP'_len
    rw [← Equiv.sum_comp e']
    apply Finset.sum_congr rfl
    intro a _
    exact (hang_all a).symm

/-! ### 4.4 Diagonal Split `splitPoly_exists` -/

/-- A vertex `P.v a` lies on edge `e_j` iff `a = j` or `a = P.next j`. -/
lemma SimplePoly.v_mem_edge_iff (P : SimplePoly) (a j : Fin P.verts.length) :
    P.v a ∈ closedSeg (P.v j) (P.v (P.next j)) ↔ a = j ∨ a = P.next j := by
  constructor
  · intro hmem
    by_contra h
    push Not at h
    rcases h with ⟨hne_j, hne_nj⟩
    have hmem_a : P.v a ∈ closedSeg (P.v a) (P.v (P.next a)) := left_mem_closedSeg _ _
    have hbase := P.edges_disjoint_v hne_j
    by_cases hna : P.next a = j
    · have hinter := hbase.2 hna
      have : P.v a ∈ closedSeg (P.v a) (P.v (P.next a)) ∩ closedSeg (P.v j) (P.v (P.next j)) :=
        ⟨hmem_a, hmem⟩
      rw [hinter, Set.mem_singleton_iff] at this
      exact hne_j (P.v_inj this)
    · have hdisj := hbase.1 ⟨hna, Ne.symm hne_nj⟩
      exact Set.disjoint_left.mp hdisj hmem_a hmem
  · rintro (rfl | rfl)
    · exact left_mem_closedSeg _ _
    · exact right_mem_closedSeg _ _

lemma mem_closedSeg_iff_endpoints_or_openSeg {a b z : Plane} :
    z ∈ closedSeg a b ↔ z = a ∨ z = b ∨ z ∈ openSeg a b := by
  constructor
  · rintro ⟨t, ht0, ht1, hz⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · left; simpa using hz
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · right; left; simpa using hz
      · right; right; exact ⟨t, ht0', ht1', hz⟩
  · rintro (hz | hz | ⟨t, ht0, ht1, hz⟩)
    · rw [hz]; exact left_mem_closedSeg a b
    · rw [hz]; exact right_mem_closedSeg a b
    · exact ⟨t, le_of_lt ht0, le_of_lt ht1, hz⟩

lemma openSeg_symm (a b : Plane) : openSeg a b = openSeg b a := by
  ext z; constructor <;> rintro ⟨t, ht0, ht1, rfl⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by ext c; simp; ring⟩

/-- Any point `a + r • dirVec a b` with `0 < r < dist a b` lies on `openSeg a b`. -/
lemma add_smul_dirVec_mem_openSeg {a b : Plane} {r : ℝ} (hr0 : 0 < r) (hr1 : r < dist a b) :
    a + r • dirVec a b ∈ openSeg a b := by
  have hd : 0 < dist a b := lt_trans hr0 hr1
  refine ⟨r / dist a b, div_pos hr0 hd, (div_lt_one hd).mpr hr1, ?_⟩
  ext c
  simp only [dirVec, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [ne_of_gt hd]; ring

/-- Any point `a + r • dirVec a b` with `0 ≤ r ≤ dist a b` lies on `closedSeg a b`. -/
lemma add_smul_dirVec_mem_closedSeg {a b : Plane} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ dist a b)
    (hne : a ≠ b) : a + r • dirVec a b ∈ closedSeg a b := by
  have hd : 0 < dist a b := dist_pos.mpr hne
  refine ⟨r / dist a b, div_nonneg hr0 (le_of_lt hd), (div_le_one hd).mpr hr1, ?_⟩
  ext c
  simp only [dirVec, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [ne_of_gt hd]; ring

/-- If `z ∈ openSeg a b` and `openSeg a b` is disjoint from `P.boundary`, then `inPoly P z` equals
`inPoly P ((1/2)•a + (1/2)•b)`. -/
lemma inPoly_eq_mid_of_openSeg {P : SimplePoly} {a b z : Plane}
    (hdisj : Disjoint (openSeg a b) P.boundary) (hz : z ∈ openSeg a b) :
    inPoly P z = inPoly P ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
  apply inPoly_segment_inv P
  rw [Set.disjoint_left]
  intro y hy
  have hy_open : y ∈ openSeg a b := by
    rcases hz with ⟨tz, htz0, htz1, rfl⟩
    rcases hy with ⟨s, hs0, hs1, rfl⟩
    refine ⟨(1 - s) * tz + s * (1 / 2), by nlinarith, by nlinarith, ?_⟩
    ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact Set.disjoint_left.mp hdisj hy_open

/-- If an interior diagonal `[P.v i, P.v j]` is disjoint from `P.boundary` on its open segment and
its midpoint has `inPoly P mid = leftSideVal P`, then `dirVec (P.v i) (P.v j)` lies strictly inside
the left sector `(0, P.polyAngle i)` at `P.v i`. -/
lemma diag_dir_in_left_sector (P : SimplePoly) {i j : Fin P.verts.length} (hne : i ≠ j)
    (hdisj : Disjoint (openSeg (P.v i) (P.v j)) P.boundary)
    (hmid : inPoly P ((1 / 2 : ℝ) • P.v i + (1 / 2 : ℝ) • P.v j) = leftSideVal P) :
    0 < ccwAngle (dirVec (P.v i) (P.v (P.next i))) (dirVec (P.v i) (P.v j)) ∧
    ccwAngle (dirVec (P.v i) (P.v (P.next i))) (dirVec (P.v i) (P.v j)) < P.polyAngle i := by
  have hv_ne : P.v i ≠ P.v j := fun h => hne (P.v_inj h)
  have hd : 0 < dist (P.v i) (P.v j) := dist_pos.mpr hv_ne
  obtain ⟨δ, hδ, hδ_n, hδ_p, hclear⟩ := vertex_clearance P i
  set r := min (δ / 2) (dist (P.v i) (P.v j) / 2)
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_d : r < dist (P.v i) (P.v j) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set uout := dirVec (P.v i) (P.v (P.next i))
  set uin := dirVec (P.v i) (P.v (P.prev i))
  set ud := dirVec (P.v i) (P.v j)
  have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i)
  have hin : uin 0 ^ 2 + uin 1 ^ 2 = 1 := dirVec_unit (P.v_ne_prev i)
  have hud : ud 0 ^ 2 + ud 1 ^ 2 = 1 := dirVec_unit hv_ne
  set z := P.v i + r • ud
  have hz_open : z ∈ openSeg (P.v i) (P.v j) := add_smul_dirVec_mem_openSeg hr0 hr_d
  have hz_not_bd : z ∉ P.boundary := Set.disjoint_left.mp hdisj hz_open
  have hz_in : inPoly P z = leftSideVal P := (inPoly_eq_mid_of_openSeg hdisj hz_open).trans hmid
  have hud_ne_out : ud ≠ uout := by
    intro h
    apply hz_not_bd
    have hmem : z ∈ closedSeg (P.v i) (P.v (P.next i)) := by
      simp only [z, h]; exact add_smul_dirVec_mem_closedSeg (le_of_lt hr0) (by linarith) (P.v_ne_next i)
    exact Set.mem_iUnion.mpr ⟨i, hmem⟩
  have hud_ne_in : ud ≠ uin := by
    intro h
    apply hz_not_bd
    have hmem : z ∈ closedSeg (P.v (P.prev i)) (P.v i) := by
      rw [closedSeg_symm]; simp only [z, h]
      exact add_smul_dirVec_mem_closedSeg (le_of_lt hr0) (by linarith) (P.v_ne_prev i)
    refine Set.mem_iUnion.mpr ⟨P.prev i, ?_⟩
    rwa [P.next_prev]
  have hpos : 0 < ccwAngle uout ud := ccwAngle_pos_of_ne hout hud hud_ne_out.symm
  have hne_ang : ccwAngle uout ud ≠ P.polyAngle i := by
    intro heq
    have h1 : ccwAngle uout ud = ccwAngle uout uin := heq
    have hcos_eq : dot2 uout ud = dot2 uout uin := by
      rw [← cos_ccwAngle hout hud, ← cos_ccwAngle hout hin, h1]
    have hsin_eq : cross2 uout ud = cross2 uout uin := by
      rw [← sin_ccwAngle hout hud, ← sin_ccwAngle hout hin, h1]
    apply hud_ne_in
    have hdet : uout 0 * uout 0 + uout 1 * uout 1 = 1 := by linarith [hout]
    unfold dot2 at hcos_eq
    unfold cross2 at hsin_eq
    ext c; fin_cases c
    · change ud 0 = uin 0
      linear_combination uout 0 * hcos_eq - uout 1 * hsin_eq + (uin 0 - ud 0) * hdet
    · change ud 1 = uin 1
      linear_combination uout 1 * hcos_eq + uout 0 * hsin_eq + (uin 1 - ud 1) * hdet
  refine ⟨hpos, ?_⟩
  by_contra hge
  push Not at hge
  have hgt : P.polyAngle i < ccwAngle uout ud := lt_of_le_of_ne hge hne_ang.symm
  have hright := inPoly_eq_rightValAt P i hδ hclear hud hr0 hr_δ hgt
  rw [rightValAt_eq_rightSideVal, rightSideVal_eq_not_leftSideVal, hz_in] at hright
  cases hL : leftSideVal P <;> rw [hL] at hright <;> simp at hright

private lemma diag_vs_edge_aux (P : SimplePoly) {i0 ik : Fin P.verts.length}
    (hdiag_disj : Disjoint (openSeg (P.v i0) (P.v ik)) P.boundary) (j : Fin P.verts.length) :
    (j ≠ i0 ∧ P.next j ≠ i0 ∧ j ≠ ik ∧ P.next j ≠ ik →
      Disjoint (closedSeg (P.v i0) (P.v ik)) (closedSeg (P.v j) (P.v (P.next j)))) ∧
    ((j = i0 ∨ P.next j = i0) ∧ j ≠ ik ∧ P.next j ≠ ik →
      closedSeg (P.v i0) (P.v ik) ∩ closedSeg (P.v j) (P.v (P.next j)) = {P.v i0}) ∧
    ((j = ik ∨ P.next j = ik) ∧ j ≠ i0 ∧ P.next j ≠ i0 →
      closedSeg (P.v i0) (P.v ik) ∩ closedSeg (P.v j) (P.v (P.next j)) = {P.v ik}) := by
  have hsub : closedSeg (P.v j) (P.v (P.next j)) ⊆ P.boundary := fun z hz => Set.mem_iUnion.mpr ⟨j, hz⟩
  have hopen_disj : ∀ z, z ∈ openSeg (P.v i0) (P.v ik) → z ∉ closedSeg (P.v j) (P.v (P.next j)) :=
    fun z hz hmem => Set.disjoint_left.mp hdiag_disj hz (hsub hmem)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hz1 with rfl | rfl | ho
    · rcases (P.v_mem_edge_iff i0 j).mp hz2 with h | h
      · exact h1 h.symm
      · exact h2 h.symm
    · rcases (P.v_mem_edge_iff ik j).mp hz2 with h | h
      · exact h3 h.symm
      · exact h4 h.symm
    · exact hopen_disj z ho hz2
  · rintro ⟨h12, h3, h4⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz1, hz2⟩
      rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hz1 with rfl | rfl | ho
      · rfl
      · exfalso; rcases (P.v_mem_edge_iff ik j).mp hz2 with h | h
        · exact h3 h.symm
        · exact h4 h.symm
      · exact False.elim (hopen_disj z ho hz2)
    · rintro rfl
      exact ⟨left_mem_closedSeg _ _, (P.v_mem_edge_iff i0 j).mpr (by rcases h12 with h | h <;> [left; right] <;> exact h.symm)⟩
  · rintro ⟨h34, h1, h2⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz1, hz2⟩
      rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hz1 with rfl | rfl | ho
      · exfalso; rcases (P.v_mem_edge_iff i0 j).mp hz2 with h | h
        · exact h1 h.symm
        · exact h2 h.symm
      · rfl
      · exact False.elim (hopen_disj z ho hz2)
    · rintro rfl
      exact ⟨right_mem_closedSeg _ _, (P.v_mem_edge_iff ik j).mpr (by rcases h34 with h | h <;> [left; right] <;> exact h.symm)⟩

/-- Left polygon `P.verts.take (k + 1)` obtained by splitting `P` along diagonal `[w_0, w_k]`. -/
private def splitPolyLeft (P : SimplePoly) (hm4 : 4 ≤ P.verts.length)
    {k : ℕ} (hk2 : 2 ≤ k) (hkm : k + 2 ≤ P.verts.length)
    (hdiag_disj : Disjoint (openSeg (P.v ⟨0, by omega⟩) (P.v ⟨k, by omega⟩)) P.boundary) :
    SimplePoly := by
  set i0 : Fin P.verts.length := ⟨0, by omega⟩
  set ik : Fin P.verts.length := ⟨k, by omega⟩
  have hlen1 : (P.verts.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have hget1 : ∀ a : Fin (P.verts.take (k + 1)).length,
      (P.verts.take (k + 1)).get a = P.v ⟨a.val, by omega⟩ := fun a => by
    simp only [SimplePoly.v, List.get_eq_getElem, List.getElem_take]
  exact {
    verts := P.verts.take (k + 1)
    len_ge := by omega
    nodup := P.nodup.sublist (List.take_sublist (k + 1) P.verts)
    edges_disjoint := by
      intro a b; dsimp only; intro hab
      have ha : a.val < k + 1 := by omega
      have hb : b.val < k + 1 := by omega
      let lift1 : Fin (P.verts.take (k + 1)).length → Fin P.verts.length := fun c => ⟨c.val, by omega⟩
      have hl1_inj : Function.Injective lift1 := fun x y hxy => by
        ext; have := congrArg Fin.val hxy; dsimp [lift1] at this; exact this
      have hseg1 : ∀ c : Fin (P.verts.take (k + 1)).length,
          (c.val < k → closedSeg ((P.verts.take (k + 1)).get c)
            ((P.verts.take (k + 1)).get ⟨(c.val + 1) % (P.verts.take (k + 1)).length, Nat.mod_lt _ (by omega)⟩) =
            closedSeg (P.v (lift1 c)) (P.v (P.next (lift1 c)))) ∧
          (c.val = k → closedSeg ((P.verts.take (k + 1)).get c)
            ((P.verts.take (k + 1)).get ⟨(c.val + 1) % (P.verts.take (k + 1)).length, Nat.mod_lt _ (by omega)⟩) =
            closedSeg (P.v i0) (P.v ik)) := by
        intro c; constructor
        · intro hc
          rw [hget1, hget1]
          congr 2; ext; simp only [lift1, SimplePoly.next]
          rw [Nat.mod_eq_of_lt (show c.val + 1 < (P.verts.take (k + 1)).length by omega),
            Nat.mod_eq_of_lt (by omega)]
        · intro hc
          rw [hget1, hget1, closedSeg_symm]
          have h1 : (⟨c.val, by omega⟩ : Fin P.verts.length) = ik := by ext; simp [ik, hc]
          have h2 : (⟨(c.val + 1) % (P.verts.take (k + 1)).length, by
              have : (c.val + 1) % (P.verts.take (k + 1)).length < (P.verts.take (k + 1)).length :=
                Nat.mod_lt _ (by omega)
              omega⟩ : Fin P.verts.length) = i0 := by
            ext; simp only [i0, hlen1, hc, Nat.mod_self]
          rw [h1, h2]
      by_cases hak : a.val = k
      · have hbk : b.val < k := by
          have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
        rw [(hseg1 a).2 hak, (hseg1 b).1 hbk]
        have hd_b := diag_vs_edge_aux P hdiag_disj (lift1 b)
        have hbn_ne_0 : P.next (lift1 b) ≠ i0 := by
          intro h; have := congrArg Fin.val h
          simp [lift1, SimplePoly.next, i0, Nat.mod_eq_of_lt (show b.val + 1 < P.verts.length by omega)] at this
        have hb_ne_k : lift1 b ≠ ik := by
          intro h; have := congrArg Fin.val h; simp [lift1, ik] at this; omega
        constructor
        · rintro ⟨h1, h2⟩
          have hb_ne_0 : lift1 b ≠ i0 := by
            intro h; apply h1; ext; have := congrArg Fin.val h; simp [lift1, i0, hlen1, hak] at this ⊢; exact this.symm
          have hbn_ne_k : P.next (lift1 b) ≠ ik := by
            intro h; apply h2; ext; have := congrArg Fin.val h
            simp only [lift1, SimplePoly.next, ik, Nat.mod_eq_of_lt (show b.val + 1 < P.verts.length by omega)] at this
            dsimp only; rw [Nat.mod_eq_of_lt (show b.val + 1 < (P.verts.take (k + 1)).length by omega)]; omega
          exact hd_b.1 ⟨hb_ne_0, hbn_ne_0, hb_ne_k, hbn_ne_k⟩
        · intro h
          have hb0 : b.val = 0 := by have := congrArg Fin.val h; simp [hlen1, hak] at this; exact this.symm
          have hlb0 : lift1 b = i0 := by ext; simp [lift1, i0, hb0]
          have hbn_ne_k : P.next (lift1 b) ≠ ik := by
            intro h'; have := congrArg Fin.val h'
            simp [lift1, SimplePoly.next, ik, hb0, Nat.mod_eq_of_lt (show 1 < P.verts.length by omega)] at this; omega
          rw [hget1 b, hd_b.2.1 ⟨Or.inl hlb0, hb_ne_k, hbn_ne_k⟩]
          congr 2; exact hlb0.symm
      · have hak_lt : a.val < k := by omega
        by_cases hbk : b.val = k
        · rw [(hseg1 a).1 hak_lt, (hseg1 b).2 hbk]
          have hd_a := diag_vs_edge_aux P hdiag_disj (lift1 a)
          have han_ne_0 : P.next (lift1 a) ≠ i0 := by
            intro h; have := congrArg Fin.val h
            simp [lift1, SimplePoly.next, i0, Nat.mod_eq_of_lt (show a.val + 1 < P.verts.length by omega)] at this
          have ha_ne_k : lift1 a ≠ ik := by
            intro h; have := congrArg Fin.val h; simp [lift1, ik] at this; omega
          constructor
          · rintro ⟨h1, h2⟩
            have ha_ne_0 : lift1 a ≠ i0 := by
              intro h; apply h2; ext; have := congrArg Fin.val h; simp [lift1, i0, hlen1, hbk] at this ⊢; exact this.symm
            have han_ne_k : P.next (lift1 a) ≠ ik := by
              intro h; apply h1; ext; have := congrArg Fin.val h
              simp only [lift1, SimplePoly.next, ik, Nat.mod_eq_of_lt (show a.val + 1 < P.verts.length by omega)] at this
              dsimp only; rw [Nat.mod_eq_of_lt (show a.val + 1 < (P.verts.take (k + 1)).length by omega)]; omega
            exact (hd_a.1 ⟨ha_ne_0, han_ne_0, ha_ne_k, han_ne_k⟩).symm
          · intro h
            have ha_prev : a.val + 1 = k := by
              have := congrArg Fin.val h; dsimp only at this
              rw [Nat.mod_eq_of_lt (show a.val + 1 < (P.verts.take (k + 1)).length by omega)] at this; omega
            have han_k : P.next (lift1 a) = ik := by
              ext; simp [lift1, SimplePoly.next, ik, Nat.mod_eq_of_lt (show a.val + 1 < P.verts.length by omega)]; exact ha_prev
            have ha_ne_0 : lift1 a ≠ i0 := by
              intro h'; have := congrArg Fin.val h'; simp [lift1, i0] at this; omega
            rw [Set.inter_comm, hget1 b, hd_a.2.2 ⟨Or.inr han_k, ha_ne_0, han_ne_0⟩]
            congr 2; ext; simp [ik, hbk]
        · have hbk_lt : b.val < k := by omega
          rw [(hseg1 a).1 hak_lt, (hseg1 b).1 hbk_lt]
          have hbase := P.edges_disjoint_v (fun h => hab (hl1_inj h))
          constructor
          · rintro ⟨h1, h2⟩
            apply hbase.1; constructor
            · intro h; apply h1; ext; have := congrArg Fin.val h
              simp only [lift1, SimplePoly.next, Nat.mod_eq_of_lt (show a.val + 1 < P.verts.length by omega)] at this
              dsimp only; rw [Nat.mod_eq_of_lt (show a.val + 1 < (P.verts.take (k + 1)).length by omega)]; exact this
            · intro h; apply h2; ext; have := congrArg Fin.val h
              simp only [lift1, SimplePoly.next, Nat.mod_eq_of_lt (show b.val + 1 < P.verts.length by omega)] at this
              dsimp only; rw [Nat.mod_eq_of_lt (show b.val + 1 < (P.verts.take (k + 1)).length by omega)]; exact this
          · intro h
            have heq : P.next (lift1 a) = lift1 b := by
              ext; have := congrArg Fin.val h; dsimp only at this
              rw [Nat.mod_eq_of_lt (show a.val + 1 < (P.verts.take (k + 1)).length by omega)] at this
              simp [lift1, SimplePoly.next, Nat.mod_eq_of_lt (show a.val + 1 < P.verts.length by omega)]; exact this
            rw [hget1 b]; exact hbase.2 heq
  }

set_option maxHeartbeats 400000 in
/-- Right polygon `P.v 0 :: P.verts.drop k` obtained by splitting `P` along diagonal `[w_0, w_k]`. -/
private def splitPolyRight (P : SimplePoly) (hm4 : 4 ≤ P.verts.length)
    {k : ℕ} (hk2 : 2 ≤ k) (hkm : k + 2 ≤ P.verts.length)
    (hdiag_disj : Disjoint (openSeg (P.v ⟨0, by omega⟩) (P.v ⟨k, by omega⟩)) P.boundary) :
    SimplePoly := by
  set i0 : Fin P.verts.length := ⟨0, by omega⟩
  set ik : Fin P.verts.length := ⟨k, by omega⟩
  let verts2 : List Plane := P.v i0 :: P.verts.drop k
  have hlen2 : verts2.length = P.verts.length - k + 1 := by simp [verts2]
  have hget2_0 : ∀ a : Fin verts2.length, a.val = 0 → verts2.get a = P.v i0 := by
    intro a ha0; simp only [verts2, List.get_eq_getElem, ha0, List.getElem_cons_zero]
  have hget2_pos : ∀ a : Fin verts2.length, 1 ≤ a.val →
      verts2.get a = P.v ⟨k + a.val - 1, by omega⟩ := by
    intro a ha1
    obtain ⟨r, hr⟩ : ∃ r, a.val = r + 1 := ⟨a.val - 1, by omega⟩
    simp only [verts2, SimplePoly.v, List.get_eq_getElem, hr, List.getElem_cons_succ, List.getElem_drop]
    congr 1
  have hnodup2 : verts2.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, P.nodup.sublist (List.drop_sublist k P.verts)⟩
    intro hmem
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    rw [List.getElem_drop] at heq
    have : (⟨k + idx, by rw [List.length_drop] at hidx; omega⟩ : Fin P.verts.length) = i0 :=
      P.v_inj heq
    have := congrArg Fin.val this; simp [i0] at this; omega
  exact {
    verts := verts2
    len_ge := by omega
    nodup := hnodup2
    edges_disjoint := by
      intro a b; dsimp only; intro hab
      have ha : a.val < P.verts.length - k + 1 := by omega
      have hb : b.val < P.verts.length - k + 1 := by omega
      let lift2 : Fin verts2.length → Fin P.verts.length :=
        fun c => if hc : c.val = 0 then i0 else ⟨k + c.val - 1, by omega⟩
      have hlift2_pos : ∀ c : Fin verts2.length, c.val ≠ 0 → lift2 c = ⟨k + c.val - 1, by omega⟩ := by
        intro c hc; simp only [lift2, dite_eq_right hc]
      have hlift2_0 : ∀ c : Fin verts2.length, c.val = 0 → lift2 c = i0 := by
        intro c hc; simp only [lift2, dite_eq_left hc]
      have hl2_inj : Function.Injective lift2 := by
        intro x y hxy
        by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
        · ext; omega
        · exfalso; rw [hlift2_0 x hx, hlift2_pos y hy] at hxy
          have := congrArg Fin.val hxy; simp [i0] at this; omega
        · exfalso; rw [hlift2_pos x hx, hlift2_0 y hy] at hxy
          have := congrArg Fin.val hxy; simp [i0] at this; omega
        · ext; rw [hlift2_pos x hx, hlift2_pos y hy] at hxy
          have := congrArg Fin.val hxy; dsimp only at this; omega
      have hseg2 : ∀ c : Fin verts2.length,
          (c.val = 0 → closedSeg (verts2.get c)
            (verts2.get ⟨(c.val + 1) % verts2.length, Nat.mod_lt _ (by omega)⟩) =
            closedSeg (P.v i0) (P.v ik)) ∧
          (1 ≤ c.val → closedSeg (verts2.get c)
            (verts2.get ⟨(c.val + 1) % verts2.length, Nat.mod_lt _ (by omega)⟩) =
            closedSeg (P.v (lift2 c)) (P.v (P.next (lift2 c)))) := by
        intro c; constructor
        · intro hc0
          rw [hget2_0 c hc0, hget2_pos _ (by simp [hlen2, hc0, Nat.mod_eq_of_lt (show 1 < P.verts.length - k + 1 by omega)])]
          congr 2; ext; simp [ik, hlen2, hc0, Nat.mod_eq_of_lt (show 1 < P.verts.length - k + 1 by omega)]
        · intro hc1
          have hc_ne : c.val ≠ 0 := by omega
          rw [hget2_pos c hc1, hlift2_pos c hc_ne]
          by_cases hclast : c.val + 1 = verts2.length
          · rw [hget2_0 _ (by simp [hclast])]
            congr 2; ext
            simp only [SimplePoly.next, i0]
            rw [show k + c.val - 1 + 1 = P.verts.length by omega, Nat.mod_self]
          · have hlt : c.val + 1 < verts2.length := by omega
            rw [hget2_pos _ (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)]
            congr 2; ext
            simp only [SimplePoly.next, Nat.mod_eq_of_lt hlt,
              Nat.mod_eq_of_lt (show k + c.val - 1 + 1 < P.verts.length by omega)]; omega
      by_cases ha0 : a.val = 0
      · have hb1 : 1 ≤ b.val := by
          have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
        have hb0' : b.val ≠ 0 := by omega
        rw [(hseg2 a).1 ha0, (hseg2 b).2 hb1]
        have hd_b := diag_vs_edge_aux P hdiag_disj (lift2 b)
        have hb_ne_0 : lift2 b ≠ i0 := by
          intro h; rw [hlift2_pos b hb0'] at h; have := congrArg Fin.val h; simp [i0] at this; omega
        have hbn_ne_k : P.next (lift2 b) ≠ ik := by
          intro h; rw [hlift2_pos b hb0'] at h; have := congrArg Fin.val h
          simp only [SimplePoly.next, ik] at this
          by_cases hbl : b.val + 1 = verts2.length
          · rw [show k + b.val - 1 + 1 = P.verts.length by omega, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (show k + b.val - 1 + 1 < P.verts.length by omega)] at this; omega
        constructor
        · rintro ⟨h1, h2⟩
          have hb_ne_k : lift2 b ≠ ik := by
            intro h; apply h1; ext; rw [hlift2_pos b hb0'] at h; have := congrArg Fin.val h
            simp only [ik] at this; dsimp only; rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          have hbn_ne_0 : P.next (lift2 b) ≠ i0 := by
            intro h; apply h2; ext; rw [hlift2_pos b hb0'] at h; have := congrArg Fin.val h
            simp only [SimplePoly.next, i0] at this
            by_cases hbl : b.val + 1 = verts2.length
            · dsimp only; rw [hbl, Nat.mod_self, ha0]
            · exfalso; rw [Nat.mod_eq_of_lt (show k + b.val - 1 + 1 < P.verts.length by omega)] at this; omega
          exact hd_b.1 ⟨hb_ne_0, hbn_ne_0, hb_ne_k, hbn_ne_k⟩
        · intro h
          have hb_eq1 : b.val = 1 := by
            have := congrArg Fin.val h; dsimp only at this
            rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)] at this; exact this.symm
          have hlb_k : lift2 b = ik := by rw [hlift2_pos b hb0']; ext; simp [ik, hb_eq1]
          have hbn_ne_0 : P.next (lift2 b) ≠ i0 := by
            intro h'; have := congrArg Fin.val h'
            simp [hlb_k, ik, i0, SimplePoly.next, Nat.mod_eq_of_lt (show k + 1 < P.verts.length by omega)] at this
          rw [hget2_pos b hb1, hd_b.2.2 ⟨Or.inl hlb_k, hb_ne_0, hbn_ne_0⟩]
          congr 2; ext; simp [ik, hb_eq1]
      · have ha1 : 1 ≤ a.val := by omega
        by_cases hb0 : b.val = 0
        · rw [(hseg2 a).2 ha1, (hseg2 b).1 hb0]
          have hd_a := diag_vs_edge_aux P hdiag_disj (lift2 a)
          have ha_ne_0 : lift2 a ≠ i0 := by
            intro h; rw [hlift2_pos a ha0] at h; have := congrArg Fin.val h; simp [i0] at this; omega
          have han_ne_k : P.next (lift2 a) ≠ ik := by
            intro h; rw [hlift2_pos a ha0] at h; have := congrArg Fin.val h
            simp only [SimplePoly.next, ik] at this
            by_cases hal : a.val + 1 = verts2.length
            · rw [show k + a.val - 1 + 1 = P.verts.length by omega, Nat.mod_self] at this; omega
            · rw [Nat.mod_eq_of_lt (show k + a.val - 1 + 1 < P.verts.length by omega)] at this; omega
          constructor
          · rintro ⟨h1, h2⟩
            have ha_ne_k : lift2 a ≠ ik := by
              intro h; apply h2; ext; rw [hlift2_pos a ha0] at h; have := congrArg Fin.val h
              simp only [ik] at this; dsimp only; rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            have han_ne_0 : P.next (lift2 a) ≠ i0 := by
              intro h; apply h1; ext; rw [hlift2_pos a ha0] at h; have := congrArg Fin.val h
              simp only [SimplePoly.next, i0] at this
              by_cases hal : a.val + 1 = verts2.length
              · dsimp only; rw [hal, Nat.mod_self, hb0]
              · exfalso; rw [Nat.mod_eq_of_lt (show k + a.val - 1 + 1 < P.verts.length by omega)] at this; omega
            exact (hd_a.1 ⟨ha_ne_0, han_ne_0, ha_ne_k, han_ne_k⟩).symm
          · intro h
            have hal : a.val + 1 = verts2.length := by
              have := congrArg Fin.val h; dsimp only at this; rw [hb0] at this
              by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            have han_0 : P.next (lift2 a) = i0 := by
              rw [hlift2_pos a ha0]; ext; simp only [SimplePoly.next, i0]
              rw [show k + a.val - 1 + 1 = P.verts.length by omega, Nat.mod_self]
            have ha_ne_k : lift2 a ≠ ik := by
              intro h'; rw [hlift2_pos a ha0] at h'; have := congrArg Fin.val h'; simp [ik] at this; omega
            rw [Set.inter_comm, hget2_0 b hb0, hd_a.2.1 ⟨Or.inr han_0, ha_ne_k, han_ne_k⟩]
        · have hb1 : 1 ≤ b.val := by omega
          rw [(hseg2 a).2 ha1, (hseg2 b).2 hb1]
          have hbase := P.edges_disjoint_v (fun h => hab (hl2_inj h))
          constructor
          · rintro ⟨h1, h2⟩
            apply hbase.1; constructor
            · intro h; apply h1; ext; rw [hlift2_pos a ha0, hlift2_pos b hb0] at h
              have hv := congrArg Fin.val h; simp only [SimplePoly.next] at hv
              by_cases hal : a.val + 1 = verts2.length
              · rw [show k + a.val - 1 + 1 = P.verts.length by omega, Nat.mod_self] at hv; omega
              · have hlt_v : a.val + 1 < verts2.length := by omega
                rw [Nat.mod_eq_of_lt (show k + a.val - 1 + 1 < P.verts.length by omega)] at hv
                dsimp only; rw [Nat.mod_eq_of_lt hlt_v]; omega
            · intro h; apply h2; ext; rw [hlift2_pos a ha0, hlift2_pos b hb0] at h
              have hv := congrArg Fin.val h; simp only [SimplePoly.next] at hv
              by_cases hbl : b.val + 1 = verts2.length
              · rw [show k + b.val - 1 + 1 = P.verts.length by omega, Nat.mod_self] at hv; omega
              · have hlt_v : b.val + 1 < verts2.length := by omega
                rw [Nat.mod_eq_of_lt (show k + b.val - 1 + 1 < P.verts.length by omega)] at hv
                dsimp only; rw [Nat.mod_eq_of_lt hlt_v]; omega
          · intro h
            have hal : a.val + 1 < verts2.length := by
              by_contra hge
              have hal_eq : a.val + 1 = verts2.length := by omega
              have hv := congrArg Fin.val h; dsimp only at hv; rw [hal_eq, Nat.mod_self] at hv; omega
            have heq : P.next (lift2 a) = lift2 b := by
              rw [hlift2_pos a ha0, hlift2_pos b hb0]; ext
              have hv := congrArg Fin.val h; dsimp only at hv; rw [Nat.mod_eq_of_lt hal] at hv
              simp only [SimplePoly.next,
                Nat.mod_eq_of_lt (show k + a.val - 1 + 1 < P.verts.length by omega)]; omega
            have hv_eq : verts2.get b = P.v (lift2 b) := by
              rw [hget2_pos b hb1, hlift2_pos b hb0]
            rw [hv_eq]; exact hbase.2 heq
  }

/-- **Diagonal Splitting Theorem:** Given a simple `m`-gon `P` (`m ≥ 4`) and an interior diagonal
`[w_0, w_k]` (`2 ≤ k ≤ m - 2`), splitting `P` along `[w_0, w_k]` produces two simple polygons
`P₁` (`k+1` vertices) and `P₂` (`m-k+1` vertices) satisfying pointwise XOR `inPoly P = xor (inPoly P₁) (inPoly P₂)`,
angle additivity `angleSum P = angleSum P₁ + angleSum P₂`, and orientation parity
`leftSideVal P = true → leftSideVal P₁ = leftSideVal P₂`. -/
lemma splitPoly_exists (P : SimplePoly) (hm4 : 4 ≤ P.verts.length)
    {k : ℕ} (hk2 : 2 ≤ k) (hkm : k + 2 ≤ P.verts.length)
    (hdiag_disj : Disjoint (openSeg (P.v ⟨0, by omega⟩) (P.v ⟨k, by omega⟩)) P.boundary)
    (hdiag_in : inPoly P ((1 / 2 : ℝ) • P.v ⟨0, by omega⟩ + (1 / 2 : ℝ) • P.v ⟨k, by omega⟩) =
      leftSideVal P) :
    ∃ (P₁ P₂ : SimplePoly) (h1 : P₁.verts.length = k + 1) (h2 : P₂.verts.length = P.verts.length - k + 1),
      (∀ i : Fin P₁.verts.length, P₁.v i = P.v ⟨i.val, by omega⟩) ∧
      (P₂.v ⟨0, by omega⟩ = P.v ⟨0, by omega⟩) ∧
      (∀ i : Fin P₂.verts.length, 1 ≤ i.val → P₂.v i = P.v ⟨k + i.val - 1, by omega⟩) ∧
      (∀ x : Plane, inPoly P x = xor (inPoly P₁ x) (inPoly P₂ x)) ∧
      P₁.polyAngle ⟨0, by omega⟩ < P.polyAngle ⟨0, by omega⟩ ∧
      (∀ i : Fin P₂.verts.length, 2 ≤ i.val → P₂.polyAngle i = P.polyAngle ⟨k + i.val - 1, by omega⟩) ∧
      (leftSideVal P = true → leftSideVal P₁ = leftSideVal P₂) ∧
      angleSum P = angleSum P₁ + angleSum P₂ := by
  set i0 : Fin P.verts.length := ⟨0, by omega⟩
  set ik : Fin P.verts.length := ⟨k, by omega⟩
  have hi0_ne_ik : i0 ≠ ik := fun h => by have := congrArg Fin.val h; simp [i0, ik] at this; omega
  let P₁ : SimplePoly := splitPolyLeft P hm4 hk2 hkm hdiag_disj
  let P₂ : SimplePoly := splitPolyRight P hm4 hk2 hkm hdiag_disj
  have hP1_verts : P₁.verts = P.verts.take (k + 1) := rfl
  have hP2_verts : P₂.verts = P.v i0 :: P.verts.drop k := rfl
  have hP1_len : P₁.verts.length = k + 1 := by rw [hP1_verts, List.length_take]; omega
  have hP2_len : P₂.verts.length = P.verts.length - k + 1 := by rw [hP2_verts]; simp
  have hP1_v : ∀ i : Fin P₁.verts.length, P₁.v i = P.v ⟨i.val, by omega⟩ := fun i => by
    simp only [SimplePoly.v, hP1_verts, List.get_eq_getElem, List.getElem_take]
  have hP2_v0 : P₂.v ⟨0, by omega⟩ = P.v i0 := by
    simp only [SimplePoly.v, hP2_verts, List.get_eq_getElem, List.getElem_cons_zero]
  have hP2_vpos : ∀ i : Fin P₂.verts.length, 1 ≤ i.val → P₂.v i = P.v ⟨k + i.val - 1, by omega⟩ := by
    intro i hi1
    obtain ⟨r, hr⟩ : ∃ r, i.val = r + 1 := ⟨i.val - 1, by omega⟩
    simp only [SimplePoly.v, hP2_verts, List.get_eq_getElem, hr, List.getElem_cons_succ, List.getElem_drop]
    congr 1
  -- Pointwise XOR: `inPoly P x = xor (inPoly P₁ x) (inPoly P₂ x)` in 8 lines via `edgesXor_split`!
  have hxor : ∀ x : Plane, inPoly P x = xor (inPoly P₁ x) (inPoly P₂ x) := by
    intro x
    rw [inPoly_eq_edgesXor, inPoly_eq_edgesXor, inPoly_eq_edgesXor, hP1_verts, hP2_verts]
    set mid1 := (P.verts.drop 1).take (k - 1)
    set mid2 := P.verts.drop (k + 1)
    have hml : mid1.length = k - 1 := by simp [mid1]; omega
    have hP_eq : P.verts = P.v i0 :: (mid1 ++ P.v ik :: mid2) := by
      apply List.ext_getElem
      · simp [mid1, mid2]; omega
      · intro idx h1 h2
        rcases idx with _ | idx'
        · simp [SimplePoly.v, i0]
        · rw [List.getElem_cons_succ]
          by_cases hlt : idx' < k - 1
          · rw [List.getElem_append_left (by omega)]
            simp only [mid1, List.getElem_take, List.getElem_drop]; congr 1; omega
          · rw [List.getElem_append_right (by omega)]
            by_cases heq : idx' - mid1.length = 0
            · simp only [heq, List.getElem_cons_zero, SimplePoly.v, ik, List.get_eq_getElem]; congr 1; omega
            · obtain ⟨r, hr⟩ : ∃ r, idx' - mid1.length = r + 1 := ⟨idx' - mid1.length - 1, by omega⟩
              simp only [hr, List.getElem_cons_succ, mid2, List.getElem_drop]; congr 1; omega
    have hP1_eq : P.verts.take (k + 1) = P.v i0 :: (mid1 ++ [P.v ik]) := by
      apply List.ext_getElem
      · simp [mid1]; omega
      · intro idx h1 h2
        rcases idx with _ | idx'
        · simp [SimplePoly.v, i0]
        · rw [List.getElem_cons_succ]
          by_cases hlt : idx' < k - 1
          · rw [List.getElem_append_left (by omega)]
            simp only [mid1, List.getElem_take, List.getElem_drop]; congr 1; omega
          · rw [List.getElem_append_right (by omega)]
            have h0 : idx' - mid1.length = 0 := by rw [List.length_take] at h1; omega
            simp only [h0, List.getElem_singleton, SimplePoly.v, ik, List.get_eq_getElem, List.getElem_take]
            congr 1; omega
    have hP2_eq : P.v i0 :: P.verts.drop k = P.v i0 :: P.v ik :: mid2 := by
      apply List.ext_getElem
      · simp [mid2]; omega
      · intro idx h1 h2
        rcases idx with _ | idx'
        · rfl
        · rcases idx' with _ | idx''
          · simp [SimplePoly.v, ik]
          · simp only [List.getElem_cons_succ, mid2, List.getElem_drop]; congr 1; omega
    rw [hP1_eq, hP2_eq, hP_eq]
    exact edgesXor_split x (P.v i0) (P.v ik) mid1 mid2
  -- Sector decomposition at w_0 and w_k
  have hsec0 := diag_dir_in_left_sector P hi0_ne_ik hdiag_disj hdiag_in
  have hdiag_disj_symm : Disjoint (openSeg (P.v ik) (P.v i0)) P.boundary := by
    rwa [openSeg_symm]
  have hdiag_in_symm : inPoly P ((1 / 2 : ℝ) • P.v ik + (1 / 2 : ℝ) • P.v i0) = leftSideVal P := by
    rwa [add_comm]
  have hseck := diag_dir_in_left_sector P hi0_ne_ik.symm hdiag_disj_symm hdiag_in_symm
  -- Angles of P₁ and P₂
  have hP1_ang0 : P₁.polyAngle ⟨0, by omega⟩ =
      ccwAngle (dirVec (P.v i0) (P.v (P.next i0))) (dirVec (P.v i0) (P.v ik)) := by
    have hn : P₁.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp [SimplePoly.next, hP1_len, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
    have hp : P₁.prev ⟨0, by omega⟩ = ⟨k, by omega⟩ := by
      ext; simp [SimplePoly.prev, hP1_len, Nat.mod_eq_of_lt (show k < k + 1 by omega)]
    have hnp : P.next i0 = ⟨1, by omega⟩ := by
      ext; simp [SimplePoly.next, i0, Nat.mod_eq_of_lt (show 1 < P.verts.length by omega)]
    simp only [SimplePoly.polyAngle, hn, hp, hP1_v, hnp]; rfl
  have hP2_ang0 : P₂.polyAngle ⟨0, by omega⟩ =
      ccwAngle (dirVec (P.v i0) (P.v ik)) (dirVec (P.v i0) (P.v (P.prev i0))) := by
    have hn : P₂.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp [SimplePoly.next, hP2_len, Nat.mod_eq_of_lt (show 1 < P.verts.length - k + 1 by omega)]
    have hp : P₂.prev ⟨0, by omega⟩ = ⟨P.verts.length - k, by omega⟩ := by
      ext; simp [SimplePoly.prev, hP2_len, Nat.mod_eq_of_lt (show P.verts.length - k < P.verts.length - k + 1 by omega)]
    have hv1 : P₂.v ⟨1, by omega⟩ = P.v ik := by rw [hP2_vpos _ (by dsimp only; omega)]; rfl
    have hvp : P₂.v ⟨P.verts.length - k, by omega⟩ = P.v (P.prev i0) := by
      rw [hP2_vpos _ (by dsimp only; omega)]; congr 1; ext
      simp [SimplePoly.prev, i0, Nat.mod_eq_of_lt (show P.verts.length - 1 < P.verts.length by omega)]; omega
    simp only [SimplePoly.polyAngle, hn, hp, hP2_v0, hv1, hvp]
  have hang0_add : P₁.polyAngle ⟨0, by omega⟩ + P₂.polyAngle ⟨0, by omega⟩ = P.polyAngle i0 := by
    rw [hP1_ang0, hP2_ang0]
    exact ccwAngle_add (dirVec_unit (P.v_ne_next i0))
      (dirVec_unit (fun h => hi0_ne_ik (P.v_inj h))) (dirVec_unit (P.v_ne_prev i0)) (le_of_lt hsec0.2)
  have hP1_angk : P₁.polyAngle ⟨k, by omega⟩ =
      ccwAngle (dirVec (P.v ik) (P.v i0)) (dirVec (P.v ik) (P.v (P.prev ik))) := by
    have hn : P₁.next ⟨k, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [SimplePoly.next, hP1_len]
    have hp : P₁.prev ⟨k, by omega⟩ = ⟨k - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev, hP1_len]
      rw [show k + (k + 1) - 1 = (k - 1) + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hpp : P.prev ik = ⟨k - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev, ik]
      rw [show k + P.verts.length - 1 = (k - 1) + P.verts.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [SimplePoly.polyAngle, hn, hp, hP1_v, hpp]; rfl
  have hP2_ang1 : P₂.polyAngle ⟨1, by omega⟩ =
      ccwAngle (dirVec (P.v ik) (P.v (P.next ik))) (dirVec (P.v ik) (P.v i0)) := by
    have hn : P₂.next ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      ext; simp [SimplePoly.next, hP2_len, Nat.mod_eq_of_lt (show 2 < P.verts.length - k + 1 by omega)]
    have hp : P₂.prev ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [SimplePoly.prev, hP2_len]
    have hv1 : P₂.v ⟨1, by omega⟩ = P.v ik := by rw [hP2_vpos _ (by dsimp only; omega)]; rfl
    have hv2 : P₂.v ⟨2, by omega⟩ = P.v (P.next ik) := by
      rw [hP2_vpos _ (by dsimp only; omega)]; congr 1; ext
      simp [SimplePoly.next, ik, Nat.mod_eq_of_lt (show k + 1 < P.verts.length by omega)]
    simp only [SimplePoly.polyAngle, hn, hp, hv1, hv2, hP2_v0]
  have hangk_add : P₂.polyAngle ⟨1, by omega⟩ + P₁.polyAngle ⟨k, by omega⟩ = P.polyAngle ik := by
    rw [hP2_ang1, hP1_angk]
    exact ccwAngle_add (dirVec_unit (P.v_ne_next ik))
      (dirVec_unit (fun h => hi0_ne_ik.symm (P.v_inj h))) (dirVec_unit (P.v_ne_prev ik)) (le_of_lt hseck.2)
  have hP1_mid : ∀ i : Fin P₁.verts.length, 1 ≤ i.val → i.val < k →
      P₁.polyAngle i = P.polyAngle ⟨i.val, by omega⟩ := by
    intro i hi1 hik
    have hn1 : P₁.next i = ⟨i.val + 1, by omega⟩ := by
      ext; simp [SimplePoly.next, hP1_len, Nat.mod_eq_of_lt (show i.val + 1 < k + 1 by omega)]
    have hp1 : P₁.prev i = ⟨i.val - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev, hP1_len]
      rw [show i.val + (k + 1) - 1 = (i.val - 1) + (k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hnp : P.next ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
      ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (show i.val + 1 < P.verts.length by omega)]
    have hpp : P.prev ⟨i.val, by omega⟩ = ⟨i.val - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev]
      rw [show i.val + P.verts.length - 1 = (i.val - 1) + P.verts.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [SimplePoly.polyAngle, hn1, hp1, hP1_v, hnp, hpp]
  have hP2_mid : ∀ i : Fin P₂.verts.length, 2 ≤ i.val →
      P₂.polyAngle i = P.polyAngle ⟨k + i.val - 1, by omega⟩ := by
    intro i hi2
    have hv_i : P₂.v i = P.v ⟨k + i.val - 1, by omega⟩ := hP2_vpos i (by omega)
    have hvp : P₂.v (P₂.prev i) = P.v (P.prev ⟨k + i.val - 1, by omega⟩) := by
      have hp2 : P₂.prev i = ⟨i.val - 1, by omega⟩ := by
        ext; simp only [SimplePoly.prev, hP2_len]
        rw [show i.val + (P.verts.length - k + 1) - 1 = (i.val - 1) + (P.verts.length - k + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp2, hP2_vpos _ (by dsimp only; omega)]
      congr 1; ext; simp only [SimplePoly.prev]
      rw [show k + i.val - 1 + P.verts.length - 1 = (k + i.val - 2) + P.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hvn : P₂.v (P₂.next i) = P.v (P.next ⟨k + i.val - 1, by omega⟩) := by
      by_cases hil : i.val + 1 = P₂.verts.length
      · have hn2 : P₂.next i = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hil]
        have hnp : P.next ⟨k + i.val - 1, by omega⟩ = i0 := by
          ext; simp [SimplePoly.next, i0, show k + i.val - 1 + 1 = P.verts.length by omega]
        rw [hn2, hP2_v0, hnp]
      · have hn2 : P₂.next i = ⟨i.val + 1, by omega⟩ := by
          ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (show i.val + 1 < P₂.verts.length by omega)]
        rw [hn2, hP2_vpos _ (by dsimp only; omega)]
        congr 1; ext
        simp [SimplePoly.next, Nat.mod_eq_of_lt (show k + i.val - 1 + 1 < P.verts.length by omega)]; omega
    simp only [SimplePoly.polyAngle, hv_i, hvn, hvp]
  -- Orientation parity: `leftSideVal P = true → leftSideVal P₁ = leftSideVal P₂`
  have hleft_eq : leftSideVal P = true → leftSideVal P₁ = leftSideVal P₂ := by
    intro hLP
    set a0 : Fin P₁.verts.length := ⟨0, by omega⟩
    set b0 : Fin P₂.verts.length := ⟨0, by omega⟩
    obtain ⟨δ0, hδ0, _, _, hclear0⟩ := vertex_clearance P i0
    obtain ⟨δ1, hδ1, _, _, hclear1⟩ := vertex_clearance P₁ a0
    obtain ⟨δ2, hδ2, _, _, hclear2⟩ := vertex_clearance P₂ b0
    set r := min (δ0 / 2) (min (δ1 / 2) (δ2 / 2))
    have hr0 : 0 < r := lt_min (half_pos hδ0) (lt_min (half_pos hδ1) (half_pos hδ2))
    set uout := dirVec (P.v i0) (P.v (P.next i0))
    set ud := dirVec (P.v i0) (P.v ik)
    have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i0)
    have hud : ud 0 ^ 2 + ud 1 ^ 2 = 1 := dirVec_unit (fun h => hi0_ne_ik (P.v_inj h))
    let α : ℝ := (P.polyAngle i0 + 2 * Real.pi) / 2
    set umid := polarVec (unitAngle uout + α)
    have hmid_u : umid 0 ^ 2 + umid 1 ^ 2 = 1 := polarVec_unit _
    have hmid_ang : ccwAngle uout umid = α :=
      ccwAngle_polarVec_of_Ioo hout (by dsimp only [α]; linarith [(P.polyAngle_mem_Ioo i0).1, Real.pi_pos])
        (by dsimp only [α]; linarith [(P.polyAngle_mem_Ioo i0).2])
    have hmid_R0 : P.polyAngle i0 < ccwAngle uout umid := by
      rw [hmid_ang]; dsimp only [α]; linarith [(P.polyAngle_mem_Ioo i0).2]
    have hmid_R1 : P₁.polyAngle a0 < ccwAngle (dirVec (P₁.v a0) (P₁.v (P₁.next a0))) umid := by
      have hv1 : P₁.v a0 = P.v i0 := hP1_v a0
      have hv2 : P₁.v (P₁.next a0) = P.v (P.next i0) := by
        have hn1 : P₁.next a0 = ⟨1, by omega⟩ := by
          ext; simp [SimplePoly.next, a0, hP1_len, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
        have hnp : P.next i0 = ⟨1, by omega⟩ := by
          ext; simp [SimplePoly.next, i0, Nat.mod_eq_of_lt (show 1 < P.verts.length by omega)]
        rw [hn1, hP1_v, hnp]
      rw [hv1, hv2]; change P₁.polyAngle a0 < ccwAngle uout umid
      rw [hP1_ang0]; linarith [hsec0.2, hmid_R0]
    have hmid_R2 : P₂.polyAngle b0 < ccwAngle (dirVec (P₂.v b0) (P₂.v (P₂.next b0))) umid := by
      have hv1 : P₂.v b0 = P.v i0 := hP2_v0
      have hv2 : P₂.v (P₂.next b0) = P.v ik := by
        have hn2 : P₂.next b0 = ⟨1, by omega⟩ := by
          ext; simp [SimplePoly.next, b0, hP2_len, Nat.mod_eq_of_lt (show 1 < P.verts.length - k + 1 by omega)]
        rw [hn2, hP2_vpos _ (by dsimp only; omega)]; rfl
      rw [hv1, hv2]; change P₂.polyAngle b0 < ccwAngle ud umid
      have hadd := ccwAngle_add hout hud hmid_u (by linarith [hsec0.2, hmid_R0])
      change ccwAngle uout ud + ccwAngle ud umid = ccwAngle uout umid at hadd
      have : P₁.polyAngle a0 = ccwAngle uout ud := hP1_ang0
      linarith [hang0_add, hmid_R0]
    have hR0 := inPoly_eq_rightValAt P i0 hδ0 hclear0 hmid_u hr0
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hmid_R0
    have hR1 := inPoly_eq_rightValAt P₁ a0 hδ1 hclear1 hmid_u hr0
      (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)) hmid_R1
    have hR2 := inPoly_eq_rightValAt P₂ b0 hδ2 hclear2 hmid_u hr0
      (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)) hmid_R2
    rw [rightValAt_eq_rightSideVal, rightSideVal_eq_not_leftSideVal, hLP] at hR0
    rw [rightValAt_eq_rightSideVal, rightSideVal_eq_not_leftSideVal, hP1_v a0] at hR1
    rw [rightValAt_eq_rightSideVal, rightSideVal_eq_not_leftSideVal, hP2_v0] at hR2
    have hpt := hxor (P.v i0 + r • umid)
    rw [hR0, hR1, hR2] at hpt
    cases h1 : leftSideVal P₁ <;> cases h2 : leftSideVal P₂ <;> rw [h1, h2] at hpt <;> simp at hpt ⊢
  -- Angle sum additivity: `angleSum P = angleSum P₁ + angleSum P₂`
  have hang_sum : angleSum P = angleSum P₁ + angleSum P₂ := by
    unfold angleSum
    have hS : ∀ (n : ℕ) (f : Fin n → ℝ), ∑ i : Fin n, f i = ∑ j ∈ Finset.range n,
        if h : j < n then f ⟨j, h⟩ else 0 := by
      intro n f
      rw [Finset.sum_fin_eq_sum_range]
    rw [hS P.verts.length P.polyAngle, hS P₁.verts.length P₁.polyAngle, hS P₂.verts.length P₂.polyAngle]
    have split_range : ∀ (a b : ℕ) (g : ℕ → ℝ), a ≤ b →
        ∑ j ∈ Finset.range b, g j = (∑ j ∈ Finset.range a, g j) + ∑ j ∈ Finset.Ico a b, g j := by
      intro a b g hab
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le a) hab]
    have hP_split : ∑ j ∈ Finset.range P.verts.length, (if h : j < P.verts.length then P.polyAngle ⟨j, h⟩ else 0) =
        P.polyAngle i0 +
        (∑ j ∈ Finset.Ico 1 k, if h : j < P.verts.length then P.polyAngle ⟨j, h⟩ else 0) +
        P.polyAngle ik +
        (∑ j ∈ Finset.Ico (k + 1) P.verts.length, if h : j < P.verts.length then P.polyAngle ⟨j, h⟩ else 0) := by
      rw [split_range (k + 1) P.verts.length _ (by omega), split_range k (k + 1) _ (by omega),
        split_range 1 k _ (by omega)]
      simp only [Finset.sum_range_one, Nat.Ico_succ_singleton, Finset.sum_singleton,
        show 0 < P.verts.length by omega, show k < P.verts.length by omega, dite_true]
      rfl
    have hP1_split : ∑ j ∈ Finset.range P₁.verts.length, (if h : j < P₁.verts.length then P₁.polyAngle ⟨j, h⟩ else 0) =
        P₁.polyAngle ⟨0, by omega⟩ +
        (∑ j ∈ Finset.Ico 1 k, if h : j < P.verts.length then P.polyAngle ⟨j, h⟩ else 0) +
        P₁.polyAngle ⟨k, by omega⟩ := by
      rw [split_range k P₁.verts.length _ (by omega), split_range 1 k _ (by omega)]
      have hIco1 : Finset.Ico k P₁.verts.length = {k} := by rw [hP1_len]; exact Nat.Ico_succ_singleton k
      rw [hIco1]
      simp only [Finset.sum_range_one, Finset.sum_singleton,
        show 0 < P₁.verts.length by omega, show k < P₁.verts.length by omega, dite_true]
      congr 1; congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact hP1_mid ⟨j, by omega⟩ hj.1 hj.2
    have hP2_split : ∑ j ∈ Finset.range P₂.verts.length, (if h : j < P₂.verts.length then P₂.polyAngle ⟨j, h⟩ else 0) =
        P₂.polyAngle ⟨0, by omega⟩ + P₂.polyAngle ⟨1, by omega⟩ +
        (∑ j ∈ Finset.Ico (k + 1) P.verts.length, if h : j < P.verts.length then P.polyAngle ⟨j, h⟩ else 0) := by
      rw [split_range 2 P₂.verts.length _ (by omega), split_range 1 2 _ (by omega)]
      simp only [Finset.sum_range_one, Nat.Ico_succ_singleton, Finset.sum_singleton,
        show 0 < P₂.verts.length by omega, show 1 < P₂.verts.length by omega, dite_true]
      congr 1
      refine Finset.sum_bij (fun j _ => k + j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Ico] at hj1 hj2; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨r - k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        exact hP2_mid ⟨j, by omega⟩ hj.1
    rw [hP_split, hP1_split, hP2_split]
    linarith [hang0_add, hangk_add]
  exact ⟨P₁, P₂, hP1_len, hP2_len, hP1_v, hP2_v0, hP2_vpos, hxor,
    by rw [hP1_ang0]; exact hsec0.2, hP2_mid, hleft_eq, hang_sum⟩

/-! ### 4.5 Barycentric Diagonal Existence & Theorem P1 (Polygon Angle-Sum Dichotomy) -/

/-- If `u, v, w` are unit vectors with `cross2 u v > 0`, `cross2 u w > 0`, `cross2 w v > 0`,
then `0 < ccwAngle u w < ccwAngle u v`. -/
lemma ccwAngle_lt_of_cross2_pos {u v w : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hw : w 0 ^ 2 + w 1 ^ 2 = 1)
    (huv : 0 < cross2 u v) (huw : 0 < cross2 u w) (hwv : 0 < cross2 w v) :
    0 < ccwAngle u w ∧ ccwAngle u w < ccwAngle u v := by
  have h1 := (ccwAngle_lt_pi_iff hu hw).mpr huw
  have h2 := (ccwAngle_lt_pi_iff hw hv).mpr hwv
  have h3 := (ccwAngle_lt_pi_iff hu hv).mpr huv
  refine ⟨h1.1, ?_⟩
  by_contra hge; push Not at hge
  have hadd := ccwAngle_add hu hv hw hge
  have hw_ne_v : w ≠ v := by intro h; subst h; rw [cross2_self] at hwv; linarith
  have hsym := ccwAngle_add_symm hw hv hw_ne_v
  linarith [h1.2, h2.2, h3.1]

/-- Base case `m = 3`: every CCW-oriented simple triangle has `angleSum P = π`. -/
lemma polygon_angle_sum_three (P : SimplePoly) (hm3 : P.verts.length = 3)
    (hL : leftSideVal P = true) : angleSum P = Real.pi := by
  obtain ⟨i0, hlex⟩ := exists_lexMin P
  set Q := rotatePoly P i0.val
  have hQ_len : Q.verts.length = 3 := by simp [Q, rotatePoly, hm3]
  have hQ_L : leftSideVal Q = true := by rw [rotatePoly_leftSideVal, hL]
  have hQ_lex : ∀ j : Fin Q.verts.length, j ≠ ⟨0, by omega⟩ → lexLt (Q.v ⟨0, by omega⟩) (Q.v j) := by
    intro j hj
    have hv0 : Q.v ⟨0, by omega⟩ = P.v i0 := by
      rw [rotatePoly_v]; congr 1; ext; simp [Nat.mod_eq_of_lt i0.isLt]
    rw [hv0, rotatePoly_v]
    apply hlex
    intro heq
    apply hj; ext
    have hval := congrArg Fin.val heq; dsimp only at hval
    have hj_lt : j.val < P.verts.length := by omega
    have hi0_lt : i0.val < P.verts.length := i0.isLt
    dsimp only
    by_cases hsum : j.val + i0.val < P.verts.length
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · rw [show j.val + i0.val = (j.val + i0.val - P.verts.length) + P.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hQ_lt_pi : Q.polyAngle ⟨0, by omega⟩ < Real.pi :=
    (lexMin_angle_ne_pi_and_leftSideVal Q hQ_lex).2.mp hQ_L
  set j0 : Fin Q.verts.length := ⟨0, by omega⟩
  set j1 : Fin Q.verts.length := ⟨1, by omega⟩
  set j2 : Fin Q.verts.length := ⟨2, by omega⟩
  have hn0 : Q.next j0 = j1 := by ext; simp [SimplePoly.next, j0, j1, hQ_len]
  have hp0 : Q.prev j0 = j2 := by ext; simp [SimplePoly.prev, j0, j2, hQ_len]
  have hn1 : Q.next j1 = j2 := by ext; simp [SimplePoly.next, j1, j2, hQ_len]
  have hp1 : Q.prev j1 = j0 := by ext; simp [SimplePoly.prev, j1, j0, hQ_len]
  have hn2 : Q.next j2 = j0 := by ext; simp [SimplePoly.next, j2, j0, hQ_len]
  have hp2 : Q.prev j2 = j1 := by ext; simp [SimplePoly.prev, j2, j1, hQ_len]
  have hpos_cross : 0 < cross2 (Q.v j1 - Q.v j0) (Q.v j2 - Q.v j0) := by
    have hdir_pos : 0 < cross2 (dirVec (Q.v j0) (Q.v j1)) (dirVec (Q.v j0) (Q.v j2)) := by
      have h1 := (ccwAngle_lt_pi_iff (dirVec_unit (Q.v_ne_next j0)) (dirVec_unit (Q.v_ne_prev j0))).mp
        ⟨(Q.polyAngle_mem_Ioo j0).1, hQ_lt_pi⟩
      simpa only [hn0, hp0] using h1
    have hd1 : 0 < dist (Q.v j0) (Q.v j1) := dist_pos.mpr (by rw [← hn0]; exact Q.v_ne_next j0)
    have hd2 : 0 < dist (Q.v j0) (Q.v j2) := dist_pos.mpr (by rw [← hp0]; exact Q.v_ne_prev j0)
    have hsc : cross2 (dirVec (Q.v j0) (Q.v j1)) (dirVec (Q.v j0) (Q.v j2)) =
        (1 / dist (Q.v j0) (Q.v j1)) * (1 / dist (Q.v j0) (Q.v j2)) *
        cross2 (Q.v j1 - Q.v j0) (Q.v j2 - Q.v j0) := by
      simp only [dirVec, cross2_smul_left, cross2_smul_right]; ring
    rw [hsc] at hdir_pos
    have hprod_pos : 0 < (1 / dist (Q.v j0) (Q.v j1)) * (1 / dist (Q.v j0) (Q.v j2)) := by positivity
    nlinarith
  have htri := triangle_angle_sum_ccw hpos_cross
  rw [← rotatePoly_angleSum P i0.val]
  change angleSum Q = Real.pi
  unfold angleSum
  let e : Fin 3 ≃ Fin Q.verts.length := finCongr hQ_len.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  have he0 : e 0 = j0 := by ext; rfl
  have he1 : e 1 = j1 := by ext; rfl
  have he2 : e 2 = j2 := by ext; rfl
  rw [he0, he1, he2]
  simp only [SimplePoly.polyAngle, hn0, hp0, hn1, hp1, hn2, hp2]
  exact htri

private lemma convex_comb_pos {x y lam : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 < (1 - lam) * x + lam * y := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · linarith
  · have h1' : 0 ≤ (1 - lam) * x := mul_nonneg (sub_nonneg.mpr h1) (le_of_lt hx)
    have h2' : 0 < lam * y := mul_pos h0' hy
    linarith

private lemma convex_comb_nonneg {x y lam : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 ≤ (1 - lam) * x + lam * y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hx) (mul_nonneg h0 hy)

private lemma convex_comb_lt {x y c lam : ℝ} (hx : x < c) (hy : y < c) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (1 - lam) * x + lam * y < c := by
  have := convex_comb_pos (sub_pos.mpr hx) (sub_pos.mpr hy) h0 h1
  linarith

private lemma convex_comb_lt_of_le_lt {x y c lam : ℝ} (hx : x ≤ c) (hy : y < c) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (1 - lam) * x + lam * y < c := by
  have h1' : 0 ≤ (1 - lam) * (c - x) := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)
  have h2' : 0 < lam * (c - y) := mul_pos h0 (sub_pos.mpr hy)
  linarith

private lemma convex_comb_snd_lt {x y c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcomb : (1 - r) * x + r * y < c) (hx : c ≤ x) : y < c := by
  by_contra hy; push Not at hy
  have h1' : 0 ≤ (1 - r) * (x - c) := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hx)
  have h2' : 0 ≤ r * (y - c) := mul_nonneg hr0 (sub_nonneg.mpr hy)
  linarith

private lemma convex_comb_eq_one_both {x y r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcomb : (1 - r) * x + r * y = 1) : x = 1 ∧ y = 1 := by
  have h1' : 0 ≤ (1 - r) * (x - 1) := mul_nonneg (by linarith) (by linarith)
  have h2' : 0 ≤ r * (y - 1) := mul_nonneg (le_of_lt hr0) (by linarith)
  have hsum : (1 - r) * (x - 1) + r * (y - 1) = 0 := by linarith
  have h10 : (1 - r) * (x - 1) = 0 := by linarith
  have h20 : r * (y - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h10 with h | h; · linarith
  rcases mul_eq_zero.mp h20 with h' | h'; · linarith
  exact ⟨by linarith, by linarith⟩

private lemma convex_comb_subseg_bounds {r lam : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ (1 - lam) * r ∧ (1 - lam) * r ≤ 1 ∧ 0 ≤ (1 - lam) * r + lam ∧ (1 - lam) * r + lam ≤ 1 := by
  have h1 : 0 ≤ (1 - lam) * r := mul_nonneg (sub_nonneg.mpr hl1) hr0
  have h2 : (1 - lam) * r ≤ 1 - lam := by
    have := mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hl1); linarith
  exact ⟨h1, by linarith, by linarith, by linarith⟩

private lemma convex_comb_le_zero_contra {x y r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hz : 0 < z) (hx : x ≤ 0) (hy : y ≤ 0) (hcomb : (1 - r) * x + r * y = z) : False := by
  have h1 : (1 - r) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
  have h2 : r * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr0) hy
  linarith

private lemma convex_comb_ge_one_contra {x y r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hz : z < 1) (hx : 1 ≤ x) (hy : 1 ≤ y) (hcomb : (1 - r) * x + r * y = z) : False := by
  have h1 : 0 ≤ (1 - r) * (x - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ r * (y - 1) := mul_nonneg (le_of_lt hr0) (by linarith)
  linarith

set_option maxHeartbeats 400000 in
/-- **Inductive Step (Barycentric Single-Diagonal Cut):** Every `SimplePoly` with `m ≥ 4` and
`leftSideVal P = true` admits a rotation `Q` and an interior diagonal splitting `Q` into two
strictly smaller CCW-oriented simple polygons `P₁, P₂` with `|P₁| + |P₂| = m + 2` and
`angleSum P = angleSum P₁ + angleSum P₂`. -/
lemma exists_ccw_diagonal_split (P : SimplePoly) (hm4 : 4 ≤ P.verts.length)
    (hL : leftSideVal P = true) :
    ∃ (P₁ P₂ : SimplePoly),
      P₁.verts.length < P.verts.length ∧
      P₂.verts.length < P.verts.length ∧
      P₁.verts.length + P₂.verts.length = P.verts.length + 2 ∧
      leftSideVal P₁ = true ∧
      leftSideVal P₂ = true ∧
      angleSum P = angleSum P₁ + angleSum P₂ := by
  -- Step 1: Rotate lex-min vertex to index 0
  obtain ⟨ilexm, hlexm⟩ := exists_lexMin P
  set R := rotatePoly P ilexm.val
  have hR_len : R.verts.length = P.verts.length := List.length_rotate P.verts ilexm.val
  have hR_L : leftSideVal R = true := by rw [rotatePoly_leftSideVal, hL]
  have hR_sum : angleSum R = angleSum P := rotatePoly_angleSum P ilexm.val
  have hR_lex : ∀ j : Fin R.verts.length, j ≠ ⟨0, by omega⟩ → lexLt (R.v ⟨0, by omega⟩) (R.v j) := by
    intro j hj
    have hv0 : R.v ⟨0, by omega⟩ = P.v ilexm := by
      rw [rotatePoly_v]; congr 1; ext; simp [Nat.mod_eq_of_lt ilexm.isLt]
    rw [hv0, rotatePoly_v]
    apply hlexm
    intro heq
    apply hj; ext
    have hval := congrArg Fin.val heq; dsimp only at hval
    have hj_lt : j.val < P.verts.length := by omega
    have hil_lt : ilexm.val < P.verts.length := ilexm.isLt
    dsimp only
    by_cases hsum : j.val + ilexm.val < P.verts.length
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · rw [show j.val + ilexm.val = (j.val + ilexm.val - P.verts.length) + P.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  set i0 : Fin R.verts.length := ⟨0, by omega⟩
  set i1 : Fin R.verts.length := ⟨1, by omega⟩
  set im : Fin R.verts.length := ⟨R.verts.length - 1, by omega⟩
  have hn0 : R.next i0 = i1 := by
    ext; simp [SimplePoly.next, i0, i1, Nat.mod_eq_of_lt (show 1 < R.verts.length by omega)]
  have hp0 : R.prev i0 = im := by
    ext; simp [SimplePoly.prev, i0, im, Nat.mod_eq_of_lt (show R.verts.length - 1 < R.verts.length by omega)]
  have hnm : R.next im = i0 := by
    ext; simp [SimplePoly.next, im, i0, show R.verts.length - 1 + 1 = R.verts.length by omega]
  have hR_ang0_lt_pi : R.polyAngle i0 < Real.pi :=
    (lexMin_angle_ne_pi_and_leftSideVal R hR_lex).2.mp hR_L
  -- Step 2: Barycentric coordinates relative to Δ = (a, b, c) = (R.v 0, R.v 1, R.v (m-1))
  set a := R.v i0
  set b := R.v i1
  set c := R.v im
  have hab_ne : a ≠ b := by change R.v i0 ≠ R.v i1; rw [← hn0]; exact R.v_ne_next i0
  have hac_ne : a ≠ c := by change R.v i0 ≠ R.v im; rw [← hp0]; exact R.v_ne_prev i0
  set e1 := b - a
  set e2 := c - a
  set D := cross2 e1 e2
  have hD_pos : 0 < D := by
    have hdir_pos : 0 < cross2 (dirVec a b) (dirVec a c) := by
      have h1 := (ccwAngle_lt_pi_iff (dirVec_unit (R.v_ne_next i0)) (dirVec_unit (R.v_ne_prev i0))).mp
        ⟨(R.polyAngle_mem_Ioo i0).1, hR_ang0_lt_pi⟩
      simpa only [a, b, c, hn0, hp0] using h1
    have hd1 : 0 < dist a b := dist_pos.mpr hab_ne
    have hd2 : 0 < dist a c := dist_pos.mpr hac_ne
    have hsc : cross2 (dirVec a b) (dirVec a c) = (1 / dist a b) * (1 / dist a c) * D := by
      simp only [D, e1, e2, dirVec, cross2_smul_left, cross2_smul_right]; ring
    rw [hsc] at hdir_pos
    have hprod_pos : 0 < (1 / dist a b) * (1 / dist a c) := by positivity
    nlinarith
  let sb : Plane → ℝ := fun p => cross2 (p - a) e2 / D
  let tb : Plane → ℝ := fun p => cross2 e1 (p - a) / D
  let fb : Plane → ℝ := fun p => sb p + tb p
  have hrecon : ∀ p : Plane, p = (1 - sb p - tb p) • a + sb p • b + tb p • c := by
    intro p
    have hD0 : D ≠ 0 := ne_of_gt hD_pos
    ext coord; fin_cases coord
    · change p 0 = (1 - sb p - tb p) * a 0 + sb p * b 0 + tb p * c 0
      simp only [sb, tb]; field_simp [hD0]
      simp only [D, e1, e2, cross2, PiLp.sub_apply]; ring
    · change p 1 = (1 - sb p - tb p) * a 1 + sb p * b 1 + tb p * c 1
      simp only [sb, tb]; field_simp [hD0]
      simp only [D, e1, e2, cross2, PiLp.sub_apply]; ring
  have hsb_aff : ∀ (p q : Plane) (r : ℝ), sb ((1 - r) • p + r • q) = (1 - r) * sb p + r * sb q := by
    intro p q r; simp only [sb, cross2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hD0 : D ≠ 0 := ne_of_gt hD_pos; field_simp [hD0]; ring
  have htb_aff : ∀ (p q : Plane) (r : ℝ), tb ((1 - r) • p + r • q) = (1 - r) * tb p + r * tb q := by
    intro p q r; simp only [tb, cross2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hD0 : D ≠ 0 := ne_of_gt hD_pos; field_simp [hD0]; ring
  have hfb_aff : ∀ (p q : Plane) (r : ℝ), fb ((1 - r) • p + r • q) = (1 - r) * fb p + r * fb q := by
    intro p q r; simp only [fb, hsb_aff, htb_aff]; ring
  have hsb_a : sb a = 0 := by simp [sb, cross2]
  have htb_a : tb a = 0 := by simp [tb, cross2]
  have hsb_b : sb b = 1 := by simp [sb, D, e1, div_self (ne_of_gt hD_pos)]
  have htb_b : tb b = 0 := by simp [tb, e1, cross2_self]
  have hsb_c : sb c = 0 := by simp [sb, e2, cross2_self]
  have htb_c : tb c = 1 := by simp [tb, D, e2, div_self (ne_of_gt hD_pos)]
  have hmem_ab : ∀ z : Plane, 0 ≤ sb z → sb z ≤ 1 → tb z = 0 → z ∈ closedSeg a b := by
    intro z hs0 hs1 ht0
    refine ⟨sb z, hs0, hs1, ?_⟩
    have := hrecon z; rw [ht0] at this; simpa using this
  have hmem_ac : ∀ z : Plane, 0 ≤ tb z → tb z ≤ 1 → sb z = 0 → z ∈ closedSeg c a := by
    intro z ht0 ht1 hs0
    rw [closedSeg_symm]
    refine ⟨tb z, ht0, ht1, ?_⟩
    have := hrecon z; rw [hs0] at this; simpa using this
  -- Helper: NO edge `e_j` (`1 ≤ j ≤ m - 2`) can contain a point with `s ≥ 0, t ≥ 0, s + t < 1, (s = 0 ∨ t = 0)`!
  have hno_hit_legs : ∀ (j : Fin R.verts.length), 1 ≤ j.val → j.val + 1 < R.verts.length →
      ∀ y ∈ closedSeg (R.v j) (R.v (R.next j)),
        0 ≤ sb y → 0 ≤ tb y → fb y < 1 → sb y = 0 ∨ tb y = 0 → False := by
    intro j hj1 hjl y hy hsy hty hfy hzero
    have hj_ne_0 : j ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
    have hj_ne_m : j ≠ im := fun h => by have := congrArg Fin.val h; simp [im] at this; omega
    have hnj_ne_0 : R.next j ≠ i0 := by
      intro h; have := congrArg Fin.val h
      simp [SimplePoly.next, i0, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)] at this
    rcases hzero with hs0 | ht0
    · have hy_ac : y ∈ closedSeg (R.v im) (R.v (R.next im)) := by
        rw [hnm]; exact hmem_ac y hty (by unfold fb at hfy; linarith) hs0
      have hbase := R.edges_disjoint_v hj_ne_m
      by_cases hnj : R.next j = im
      · have hinter := hbase.2 hnj
        have : y ∈ closedSeg (R.v j) (R.v (R.next j)) ∩ closedSeg (R.v im) (R.v (R.next im)) := ⟨hy, hy_ac⟩
        rw [hinter, Set.mem_singleton_iff] at this
        rw [this] at hfy; change sb c + tb c < 1 at hfy; rw [hsb_c, htb_c] at hfy; linarith
      · exact Set.disjoint_left.mp (hbase.1 ⟨hnj, by rw [hnm]; exact hj_ne_0.symm⟩) hy hy_ac
    · have hy_ab : y ∈ closedSeg (R.v i0) (R.v (R.next i0)) := by
        rw [hn0]; exact hmem_ab y hsy (by unfold fb at hfy; linarith) ht0
      have hbase := R.edges_disjoint_v hj_ne_0
      by_cases hj1' : j = i1
      · have hbase' := R.edges_disjoint_v hj_ne_0.symm
        have hinter := hbase'.2 (by rw [hn0, hj1'])
        have : y ∈ closedSeg (R.v i0) (R.v (R.next i0)) ∩ closedSeg (R.v j) (R.v (R.next j)) := ⟨hy_ab, hy⟩
        rw [hinter, Set.mem_singleton_iff] at this
        rw [this, hj1'] at hfy; change sb b + tb b < 1 at hfy; rw [hsb_b, htb_b] at hfy; linarith
      · exact Set.disjoint_left.mp (hbase.1 ⟨hnj_ne_0, by rw [hn0]; exact fun h => hj1' h.symm⟩) hy hy_ab
  -- Set S of non-adjacent vertices `2 ≤ j ≤ m - 2` inside closed triangle Δ
  let S : Finset (Fin R.verts.length) := Finset.univ.filter fun j =>
    2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length ∧ 0 ≤ sb (R.v j) ∧ 0 ≤ tb (R.v j) ∧ fb (R.v j) ≤ 1
  -- Every vertex `j ∈ S` has strictly positive `sb > 0` and `tb > 0`!
  have hS_pos : ∀ j ∈ S, 0 < sb (R.v j) ∧ 0 < tb (R.v j) := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hj2, hjm, hsb0, htb0, hfb1⟩
    constructor
    · refine lt_of_le_of_ne hsb0 ?_
      intro hs0
      have hmem : R.v j ∈ closedSeg (R.v im) (R.v (R.next im)) := by
        rw [hnm]; exact hmem_ac (R.v j) htb0 (by unfold fb at hfb1; linarith) hs0.symm
      rcases (R.v_mem_edge_iff j im).mp hmem with h | h
      · have := congrArg Fin.val h; simp [im] at this; omega
      · rw [hnm] at h; have := congrArg Fin.val h; simp [i0] at this; omega
    · refine lt_of_le_of_ne htb0 ?_
      intro ht0
      have hmem : R.v j ∈ closedSeg (R.v i0) (R.v (R.next i0)) := by
        rw [hn0]; exact hmem_ab (R.v j) hsb0 (by unfold fb at hfb1; linarith) ht0.symm
      rcases (R.v_mem_edge_iff j i0).mp hmem with h | h
      · have := congrArg Fin.val h; simp [i0] at this; omega
      · rw [hn0] at h; have := congrArg Fin.val h; simp [i1] at this; omega
  -- Shared walk-to-legs contradiction helper (eliminates duplicate code across B1 & B2!):
  have hwalk_to_legs : ∀ (j : Fin R.verts.length), 1 ≤ j.val → j.val + 1 < R.verts.length →
      ∀ (z u : Plane), 0 < sb z → 0 < tb z → fb z ≤ 1 →
      fb u < 1 → (sb u < 0 ∨ tb u < 0) →
      closedSeg z u ⊆ closedSeg (R.v j) (R.v (R.next j)) → False := by
    intro j hj1 hjl z u hsz htz hfz hfu hout hseg_sub
    let lamS : ℝ := if sb u < 0 then sb z / (sb z - sb u) else 2
    let lamT : ℝ := if tb u < 0 then tb z / (tb z - tb u) else 2
    let lam : ℝ := min lamS lamT
    have hlam_pos : 0 < lam := by
      apply lt_min
      · dsimp only [lamS]; split_ifs with hs
        · exact div_pos hsz (by linarith)
        · norm_num
      · dsimp only [lamT]; split_ifs with ht
        · exact div_pos htz (by linarith)
        · norm_num
    have hlam_lt1 : lam < 1 := by
      rcases hout with hs | ht
      · exact lt_of_le_of_lt (min_le_left _ _) (by dsimp only [lamS]; rw [ite_eq_left hs, div_lt_one (by linarith)]; linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by dsimp only [lamT]; rw [ite_eq_left ht, div_lt_one (by linarith)]; linarith)
    let y : Plane := (1 - lam) • z + lam • u
    have hy_ej : y ∈ closedSeg (R.v j) (R.v (R.next j)) :=
      hseg_sub ⟨lam, le_of_lt hlam_pos, le_of_lt hlam_lt1, rfl⟩
    have hsy_nn : 0 ≤ sb y := by
      dsimp only [y]; rw [hsb_aff]
      by_cases hs : sb u < 0
      · have hle : lam ≤ sb z / (sb z - sb u) := by
          calc lam ≤ lamS := min_le_left _ _
            _ = sb z / (sb z - sb u) := by simp only [lamS, ite_eq_left hs]
        have hmul : lam * (sb z - sb u) ≤ sb z := (le_div_iff₀ (by linarith)).mp hle
        linarith
      · push Not at hs; exact convex_comb_nonneg (le_of_lt hsz) hs (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
    have hty_nn : 0 ≤ tb y := by
      dsimp only [y]; rw [htb_aff]
      by_cases ht : tb u < 0
      · have hle : lam ≤ tb z / (tb z - tb u) := by
          calc lam ≤ lamT := min_le_right _ _
            _ = tb z / (tb z - tb u) := by simp only [lamT, ite_eq_left ht]
        have hmul : lam * (tb z - tb u) ≤ tb z := (le_div_iff₀ (by linarith)).mp hle
        linarith
      · push Not at ht; exact convex_comb_nonneg (le_of_lt htz) ht (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
    have hfy_lt1 : fb y < 1 := by
      dsimp only [y]; rw [hfb_aff]
      exact convex_comb_lt_of_le_lt hfz hfu hlam_pos (le_of_lt hlam_lt1)
    have hy_zero : sb y = 0 ∨ tb y = 0 := by
      rcases min_cases lamS lamT with ⟨hlam_eq, _⟩ | ⟨hlam_eq, _⟩
      · left; dsimp only [y]; rw [hsb_aff]
        have hle' : lam = lamS := hlam_eq
        have hs : sb u < 0 := by
          by_contra h; dsimp only [lamS] at hle'; rw [ite_eq_right h] at hle'; linarith
        rw [hle']; dsimp only [lamS]; rw [ite_eq_left hs]
        field_simp [show sb z - sb u ≠ 0 by linarith]; ring
      · right; dsimp only [y]; rw [htb_aff]
        have hle' : lam = lamT := hlam_eq
        have ht : tb u < 0 := by
          by_contra h; dsimp only [lamT] at hle'; rw [ite_eq_right h] at hle'; linarith
        rw [hle']; dsimp only [lamT]; rw [ite_eq_left ht]
        field_simp [show tb z - tb u ≠ 0 by linarith]; ring
    exact hno_hit_legs j hj1 hjl y hy_ej hsy_nn hty_nn hfy_lt1 hy_zero
  -- Unified open sub-triangle lemma: for ANY `c* ∈ (0, 1]` with `∀ j ∈ S, c* ≤ fb (R.v j)`,
  -- `T(c*) = { z | 0 < sb z ∧ 0 < tb z ∧ fb z < c* }` is disjoint from `R.boundary`
  -- AND satisfies `∀ z ∈ T(c*), inPoly R z = true`!
  have hopenTri : ∀ (cstar : ℝ), 0 < cstar → cstar ≤ 1 → (∀ j ∈ S, cstar ≤ fb (R.v j)) →
      (∀ z : Plane, 0 < sb z → 0 < tb z → fb z < cstar → z ∉ R.boundary) ∧
      (∀ z : Plane, 0 < sb z → 0 < tb z → fb z < cstar → inPoly R z = true) := by
    intro cstar hc0 hc1 hcmin
    have hdisj_T : ∀ z : Plane, 0 < sb z → 0 < tb z → fb z < cstar → z ∉ R.boundary := by
      intro z hsz htz hfz hbd
      obtain ⟨j, hz_ej⟩ := Set.mem_iUnion.mp hbd
      have hj_ne_0 : j ≠ i0 := by
        intro hj0; subst hj0; rw [hn0] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [htb_aff, htb_a, htb_b] at htz; linarith
      have hj_ne_m : j ≠ im := by
        intro hjm; subst hjm; rw [hnm] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [hsb_aff, hsb_c, hsb_a] at hsz; linarith
      have hj1 : 1 ≤ j.val := by
        by_contra h; push Not at h; exact hj_ne_0 (Fin.ext (by simp [i0]; omega))
      have hjl : j.val + 1 < R.verts.length := by
        by_contra h; push Not at h; exact hj_ne_m (Fin.ext (by simp [im]; omega))
      rcases hz_ej with ⟨r, hr0, hr1, hr_eq⟩
      have hfz_eq : fb z = (1 - r) * fb (R.v j) + r * fb (R.v (R.next j)) := by
        rw [hr_eq, hfb_aff]
      have hex_u : ∃ (ju : Fin R.verts.length), fb (R.v ju) < cstar ∧
          closedSeg z (R.v ju) ⊆ closedSeg (R.v j) (R.v (R.next j)) := by
        by_cases h1 : fb (R.v j) < cstar
        · refine ⟨j, h1, ?_⟩
          intro y ⟨lam, hlam0, hlam1, hy⟩
          have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
          refine ⟨(1 - lam) * r, hb.1, hb.2.1, ?_⟩
          rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · push Not at h1
          have h2 : fb (R.v (R.next j)) < cstar := convex_comb_snd_lt hr0 hr1 (by linarith) h1
          refine ⟨R.next j, h2, ?_⟩
          intro y ⟨lam, hlam0, hlam1, hy⟩
          have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
          refine ⟨(1 - lam) * r + lam, hb.2.2.1, hb.2.2.2, ?_⟩
          rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨ju, hfu_lt, hseg_sub⟩ := hex_u
      have hju_ne_0 : ju ≠ i0 := by
        intro h0
        have hmem_ju : R.v ju ∈ closedSeg (R.v j) (R.v (R.next j)) := hseg_sub (right_mem_closedSeg _ _)
        rcases (R.v_mem_edge_iff ju j).mp hmem_ju with h | h
        · rw [h0] at h; exact hj_ne_0 h.symm
        · rw [h0] at h; have := congrArg Fin.val h
          simp [i0, SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)] at this
      have hju_ne_1 : ju ≠ i1 := by
        intro h1; rw [h1] at hfu_lt; change sb b + tb b < cstar at hfu_lt; rw [hsb_b, htb_b] at hfu_lt; linarith
      have hju_ne_m : ju ≠ im := by
        intro hm'; rw [hm'] at hfu_lt; change sb c + tb c < cstar at hfu_lt; rw [hsb_c, htb_c] at hfu_lt; linarith
      have hju_range : 2 ≤ ju.val ∧ ju.val + 2 ≤ R.verts.length := by
        have h0 : ju.val ≠ 0 := fun h => hju_ne_0 (Fin.ext h)
        have h1 : ju.val ≠ 1 := fun h => hju_ne_1 (Fin.ext h)
        have hm' : ju.val ≠ R.verts.length - 1 := fun h => hju_ne_m (Fin.ext h)
        omega
      have hju_out : sb (R.v ju) < 0 ∨ tb (R.v ju) < 0 := by
        by_contra h; push Not at h
        have hmemS : ju ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hju_range.1, hju_range.2, h.1, h.2, le_of_lt (lt_of_lt_of_le hfu_lt hc1)⟩
        linarith [hcmin ju hmemS]
      exact hwalk_to_legs j hj1 hjl z (R.v ju) hsz htz (le_of_lt (lt_of_lt_of_le hfz hc1))
        (lt_of_lt_of_le hfu_lt hc1) hju_out hseg_sub
    refine ⟨hdisj_T, ?_⟩
    obtain ⟨δ, hδ, _, _, hclear⟩ := vertex_clearance R i0
    set m_mid := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c
    have hm_aff : m_mid = (1 - (1 / 2 : ℝ)) • b + (1 / 2 : ℝ) • c := by
      ext coord; simp only [m_mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hm_ne : a ≠ m_mid := by
      intro h
      have hsb_m : sb m_mid = 1 / 2 := by rw [hm_aff, hsb_aff, hsb_b, hsb_c]; ring
      rw [← h, hsb_a] at hsb_m; norm_num at hsb_m
    set um := dirVec a m_mid
    have hum_u : um 0 ^ 2 + um 1 ^ 2 = 1 := dirVec_unit hm_ne
    have hdm : 0 < dist a m_mid := dist_pos.mpr hm_ne
    have hum_left : 0 < ccwAngle (dirVec a b) um ∧ ccwAngle (dirVec a b) um < R.polyAngle i0 := by
      have hd1 : 0 < dist a b := dist_pos.mpr hab_ne
      have hd2 : 0 < dist a c := dist_pos.mpr hac_ne
      have hm_sub : m_mid - a = (1 / 2 : ℝ) • e1 + (1 / 2 : ℝ) • e2 := by
        ext coord; simp only [m_mid, e1, e2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hc12 : 0 < cross2 (dirVec a b) (dirVec a c) := by
        have h1 : cross2 (dirVec a b) (dirVec a c) = (1 / dist a b) * (1 / dist a c) * D := by
          simp only [D, e1, e2, dirVec, cross2_smul_left, cross2_smul_right]; ring
        rw [h1]; exact mul_pos (mul_pos (one_div_pos.mpr hd1) (one_div_pos.mpr hd2)) hD_pos
      have hc1m : 0 < cross2 (dirVec a b) um := by
        have h1 : cross2 (dirVec a b) um = (1 / dist a b) * (1 / dist a m_mid) * ((1 / 2) * D) := by
          have : cross2 e1 (m_mid - a) = (1 / 2) * D := by
            rw [hm_sub, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self]; simp [D]
          simp only [um, dirVec, cross2_smul_left, cross2_smul_right]; change _ * (_ * cross2 e1 (m_mid - a)) = _
          rw [this]; ring
        rw [h1]; exact mul_pos (mul_pos (one_div_pos.mpr hd1) (one_div_pos.mpr hdm)) (mul_pos (by norm_num) hD_pos)
      have hcm2 : 0 < cross2 um (dirVec a c) := by
        have h1 : cross2 um (dirVec a c) = (1 / dist a m_mid) * (1 / dist a c) * ((1 / 2) * D) := by
          have : cross2 (m_mid - a) e2 = (1 / 2) * D := by
            rw [hm_sub, cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self]; simp [D]
          simp only [um, dirVec, cross2_smul_left, cross2_smul_right]; change _ * (_ * cross2 (m_mid - a) e2) = _
          rw [this]; ring
        rw [h1]; exact mul_pos (mul_pos (one_div_pos.mpr hdm) (one_div_pos.mpr hd2)) (mul_pos (by norm_num) hD_pos)
      have hlt := ccwAngle_lt_of_cross2_pos (dirVec_unit hab_ne) (dirVec_unit hac_ne) hum_u hc12 hc1m hcm2
      simpa only [SimplePoly.polyAngle, a, b, c, hn0, hp0] using hlt
    set r0 := min (δ / 2) (cstar * dist a m_mid / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hδ) (half_pos (mul_pos hc0 hdm))
    set z0 := a + r0 • um
    have hz0_in : inPoly R z0 = true := by
      have h1 := inPoly_eq_leftValAt R i0 hδ hclear hum_u hr0_pos
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by simpa only [a, b, hn0] using hum_left)
      rw [leftValAt_eq_leftSideVal, hR_L] at h1; exact h1
    have hz0_s : sb z0 = r0 / (2 * dist a m_mid) := by
      have hz0_eq : z0 = (1 - r0 / dist a m_mid) • a + (r0 / dist a m_mid) • m_mid := by
        ext coord; simp only [z0, um, dirVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hdm]; ring
      rw [hz0_eq, hsb_aff, hsb_a, hm_aff, hsb_aff, hsb_b, hsb_c]; field_simp [ne_of_gt hdm]; ring
    have hz0_t : tb z0 = r0 / (2 * dist a m_mid) := by
      have hz0_eq : z0 = (1 - r0 / dist a m_mid) • a + (r0 / dist a m_mid) • m_mid := by
        ext coord; simp only [z0, um, dirVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hdm]; ring
      rw [hz0_eq, htb_aff, htb_a, hm_aff, htb_aff, htb_b, htb_c]; field_simp [ne_of_gt hdm]; ring
    have hz0_s_pos : 0 < sb z0 := by rw [hz0_s]; exact div_pos hr0_pos (mul_pos two_pos hdm)
    have hz0_t_pos : 0 < tb z0 := by rw [hz0_t]; exact div_pos hr0_pos (mul_pos two_pos hdm)
    have hz0_f_lt : fb z0 < cstar := by
      change sb z0 + tb z0 < cstar
      rw [hz0_s, hz0_t]
      have hr0_le : r0 ≤ cstar * dist a m_mid / 2 := min_le_right _ _
      have : r0 / (2 * dist a m_mid) + r0 / (2 * dist a m_mid) = r0 / dist a m_mid := by ring
      rw [this, div_lt_iff₀ hdm]; linarith
    intro z hsz htz hfz
    rw [← hz0_in]
    apply inPoly_segment_inv R
    rw [Set.disjoint_left]
    intro y ⟨lam, hlam0, hlam1, hy⟩
    rw [hy]
    apply hdisj_T
    · rw [hsb_aff]; exact convex_comb_pos hsz hz0_s_pos hlam0 hlam1
    · rw [htb_aff]; exact convex_comb_pos htz hz0_t_pos hlam0 hlam1
    · rw [hfb_aff]; exact convex_comb_lt hfz hz0_f_lt hlam0 hlam1
  -- Step 3: Case split on whether S is nonempty (Subcase B2) or empty (Subcase B1)!
  by_cases hSne : S.Nonempty
  · -- Subcase B2: pick k ∈ S minimizing fb (R.v k)
    obtain ⟨jk, hjk_mem, hjk_min⟩ := Finset.exists_min_image S (fun j => fb (R.v j)) hSne
    have hjk_f := Finset.mem_filter.mp hjk_mem
    have hjk_pos := hS_pos jk hjk_mem
    have hfk_pos : 0 < fb (R.v jk) := by unfold fb; linarith [hjk_pos.1, hjk_pos.2]
    have hT := hopenTri (fb (R.v jk)) hfk_pos hjk_f.2.2.2.2.2 hjk_min
    have hdiag_disj : Disjoint (openSeg (R.v i0) (R.v jk)) R.boundary := by
      rw [Set.disjoint_left]
      rintro z ⟨r, hr0, hr1, rfl⟩
      apply hT.1
      · rw [hsb_aff, hsb_a]; linarith [mul_pos hr0 hjk_pos.1]
      · rw [htb_aff, htb_a]; linarith [mul_pos hr0 hjk_pos.2]
      · rw [hfb_aff]; change (1 - r) * (sb a + tb a) + r * fb (R.v jk) < fb (R.v jk)
        rw [hsb_a, htb_a]
        have := mul_lt_mul_of_pos_right hr1 hfk_pos; linarith
    have hdiag_in : inPoly R ((1 / 2 : ℝ) • R.v i0 + (1 / 2 : ℝ) • R.v jk) = leftSideVal R := by
      rw [hR_L]
      have hmid_eq : (1 / 2 : ℝ) • R.v i0 + (1 / 2 : ℝ) • R.v jk = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • R.v jk := by
        ext coord; simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hmid_eq]
      apply hT.2
      · rw [hsb_aff, hsb_a]; linarith [hjk_pos.1]
      · rw [htb_aff, htb_a]; linarith [hjk_pos.2]
      · rw [hfb_aff]; change (1 - 1 / 2) * (sb a + tb a) + 1 / 2 * fb (R.v jk) < fb (R.v jk)
        rw [hsb_a, htb_a]; linarith
    obtain ⟨P₁, P₂, hlen1, hlen2, hP1_v, _, _, _, hP1_ang0, _, hleft_eq, hsum_eq⟩ :=
      splitPoly_exists R (by omega) (k := jk.val) hjk_f.2.1 hjk_f.2.2.1 hdiag_disj hdiag_in
    have hP1_lex : ∀ j : Fin P₁.verts.length, j ≠ ⟨0, by omega⟩ → lexLt (P₁.v ⟨0, by omega⟩) (P₁.v j) := by
      intro j hj
      rw [hP1_v ⟨0, by omega⟩, hP1_v j]
      apply hR_lex; intro heq; apply hj; ext
      have := congrArg Fin.val heq; exact this
    have hP1_L : leftSideVal P₁ = true :=
      (lexMin_angle_ne_pi_and_leftSideVal P₁ hP1_lex).2.mpr (lt_trans hP1_ang0 hR_ang0_lt_pi)
    have hP2_L : leftSideVal P₂ = true := (hleft_eq hR_L).symm.trans hP1_L
    exact ⟨P₁, P₂, by omega, by omega, by omega, hP1_L, hP2_L, by rw [← hR_sum, hsum_eq]⟩
  · -- Subcase B1: S = ∅! Cut ear diagonal [b, c] = [R.v 1, R.v (m-1)]!
    rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hT := hopenTri 1 zero_lt_one (le_refl 1) (by intro j hj; rw [hSne] at hj; simp at hj)
    have hbc_disj : Disjoint (openSeg b c) R.boundary := by
      rw [Set.disjoint_left]
      intro z ⟨rz, hrz0, hrz1, hrz_eq⟩ hbd
      have hsz : sb z = 1 - rz := by rw [hrz_eq, hsb_aff, hsb_b, hsb_c]; ring
      have htz : tb z = rz := by rw [hrz_eq, htb_aff, htb_b, htb_c]; ring
      have hfz : fb z = 1 := by change sb z + tb z = 1; linarith
      obtain ⟨j, hz_ej⟩ := Set.mem_iUnion.mp hbd
      have hj_ne_0 : j ≠ i0 := by
        intro hj0; subst hj0; rw [hn0] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [htb_aff, htb_a, htb_b] at htz; linarith
      have hj_ne_m : j ≠ im := by
        intro hjm; subst hjm; rw [hnm] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [hsb_aff, hsb_c, hsb_a] at hsz; linarith
      have hj1 : 1 ≤ j.val := by
        by_contra h; push Not at h; exact hj_ne_0 (Fin.ext (by simp [i0]; omega))
      have hjl : j.val + 1 < R.verts.length := by
        by_contra h; push Not at h; exact hj_ne_m (Fin.ext (by simp [im]; omega))
      rcases hz_ej with ⟨r, hr0, hr1, hr_eq⟩
      have hfz_comb : (1 - r) * fb (R.v j) + r * fb (R.v (R.next j)) = 1 := by
        rw [← hfb_aff, ← hr_eq, hfz]
      by_cases hlt1 : fb (R.v j) < 1 ∨ fb (R.v (R.next j)) < 1
      · have hex_u : ∃ (ju : Fin R.verts.length), fb (R.v ju) < 1 ∧
            closedSeg z (R.v ju) ⊆ closedSeg (R.v j) (R.v (R.next j)) := by
          rcases hlt1 with h1 | h2
          · refine ⟨j, h1, ?_⟩
            intro y ⟨lam, hlam0, hlam1, hy⟩
            have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
            refine ⟨(1 - lam) * r, hb.1, hb.2.1, ?_⟩
            rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · refine ⟨R.next j, h2, ?_⟩
            intro y ⟨lam, hlam0, hlam1, hy⟩
            have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
            refine ⟨(1 - lam) * r + lam, hb.2.2.1, hb.2.2.2, ?_⟩
            rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨ju, hfu_lt, hseg_sub⟩ := hex_u
        have hju_ne_0 : ju ≠ i0 := by
          intro h0
          have hmem_ju : R.v ju ∈ closedSeg (R.v j) (R.v (R.next j)) := hseg_sub (right_mem_closedSeg _ _)
          rcases (R.v_mem_edge_iff ju j).mp hmem_ju with h | h
          · rw [h0] at h; exact hj_ne_0 h.symm
          · rw [h0] at h; have := congrArg Fin.val h
            simp [i0, SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)] at this
        have hju_ne_1 : ju ≠ i1 := by
          intro h1; rw [h1] at hfu_lt; change sb b + tb b < 1 at hfu_lt; rw [hsb_b, htb_b] at hfu_lt; linarith
        have hju_ne_m : ju ≠ im := by
          intro hm'; rw [hm'] at hfu_lt; change sb c + tb c < 1 at hfu_lt; rw [hsb_c, htb_c] at hfu_lt; linarith
        have hju_range : 2 ≤ ju.val ∧ ju.val + 2 ≤ R.verts.length := by
          have h0 : ju.val ≠ 0 := fun h => hju_ne_0 (Fin.ext h)
          have h1 : ju.val ≠ 1 := fun h => hju_ne_1 (Fin.ext h)
          have hm' : ju.val ≠ R.verts.length - 1 := fun h => hju_ne_m (Fin.ext h)
          omega
        have hju_out : sb (R.v ju) < 0 ∨ tb (R.v ju) < 0 := by
          by_contra h; push Not at h
          have hmemS : ju ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hju_range.1, hju_range.2, h.1, h.2, le_of_lt hfu_lt⟩
          rw [hSne] at hmemS; simp at hmemS
        exact hwalk_to_legs j hj1 hjl z (R.v ju) (by linarith) (by linarith) (le_of_eq hfz)
          hfu_lt hju_out hseg_sub
      · push Not at hlt1
        have hnot_in_open : ∀ ju : Fin R.verts.length, 2 ≤ ju.val → ju.val + 2 ≤ R.verts.length →
            fb (R.v ju) = 1 → tb (R.v ju) < 0 ∨ 1 < tb (R.v ju) := by
          intro ju h2 hm' hfu1
          by_contra h; push Not at h
          have hmemS : ju ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h2, hm', by unfold fb at hfu1; linarith, h.1, le_of_eq hfu1⟩
          rw [hSne] at hmemS; simp at hmemS
        rcases eq_or_lt_of_le hr0 with rfl | hr0'
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hr_eq
          have hj_ne_1 : j ≠ i1 := by intro h; subst h; rw [hr_eq, htb_b] at htz; linarith
          have hj_range : 2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length := by
            have h1 : j.val ≠ 1 := fun h => hj_ne_1 (Fin.ext h); omega
          have hmemS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj_range.1, hj_range.2, by rw [← hr_eq]; linarith, by rw [← hr_eq]; linarith,
              by rw [← hr_eq, hfz]⟩
          rw [hSne] at hmemS; simp at hmemS
        · rcases eq_or_lt_of_le hr1 with rfl | hr1'
          · simp only [sub_self, zero_smul, one_smul, zero_add] at hr_eq
            have hnj_ne_m : R.next j ≠ im := by intro h; rw [h] at hr_eq; rw [hr_eq, hsb_c] at hsz; linarith
            have hnj_range : 2 ≤ (R.next j).val ∧ (R.next j).val + 2 ≤ R.verts.length := by
              have hval : (R.next j).val = j.val + 1 := by
                simp [SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)]
              have hm' : (R.next j).val ≠ R.verts.length - 1 := fun h => hnj_ne_m (Fin.ext h)
              omega
            have hmemS : R.next j ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hnj_range.1, hnj_range.2, by rw [← hr_eq]; linarith, by rw [← hr_eq]; linarith,
                by rw [← hr_eq, hfz]⟩
            rw [hSne] at hmemS; simp at hmemS
          · have hboth := convex_comb_eq_one_both hr0' hr1' hlt1.1 hlt1.2 hfz_comb
            have hfp1 : fb (R.v j) = 1 := hboth.1
            have hfq1 : fb (R.v (R.next j)) = 1 := hboth.2
            have htz_comb : (1 - r) * tb (R.v j) + r * tb (R.v (R.next j)) = rz := by
              rw [← htb_aff, ← hr_eq, htz]
            have hline_pt : ∀ (p q : Plane), fb p = 1 → fb q = 1 →
                (tb p ≤ 0 → 0 ≤ tb q → tb p < tb q → b ∈ closedSeg p q) ∧
                (tb q ≤ 0 → 0 ≤ tb p → tb q < tb p → b ∈ closedSeg p q) ∧
                (tb p ≤ 1 → 1 ≤ tb q → tb p < tb q → c ∈ closedSeg p q) ∧
                (tb q ≤ 1 → 1 ≤ tb p → tb q < tb p → c ∈ closedSeg p q) := by
              intro p q hfp hfq
              have hpt : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
                  ∀ (val : ℝ), (1 - lam) * tb p + lam * tb q = val →
                  (val = 0 → b ∈ closedSeg p q) ∧ (val = 1 → c ∈ closedSeg p q) := by
                intro lam hl0 hl1 val hval
                set w := (1 - lam) • p + lam • q
                have hfw : fb w = 1 := by rw [hfb_aff, hfp, hfq]; ring
                have htw : tb w = val := by rw [htb_aff, hval]
                have hsw : sb w = 1 - val := by unfold fb at hfw; linarith
                constructor
                · intro hv0
                  have hw_eq : w = b := by
                    have := hrecon w; rw [hsw, htw, hv0] at this; simpa using this
                  exact ⟨lam, hl0, hl1, hw_eq.symm⟩
                · intro hv1
                  have hw_eq : w = c := by
                    have := hrecon w; rw [hsw, htw, hv1] at this; simpa using this
                  exact ⟨lam, hl0, hl1, hw_eq.symm⟩
              refine ⟨fun h1 h2 hlt => ?_, fun h1 h2 hlt => ?_, fun h1 h2 hlt => ?_, fun h1 h2 hlt => ?_⟩
              · exact (hpt ((-tb p) / (tb q - tb p)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 0
                  (by field_simp [show tb q - tb p ≠ 0 by linarith]; ring)).1 rfl
              · exact (hpt (tb p / (tb p - tb q)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 0
                  (by field_simp [show tb p - tb q ≠ 0 by linarith]; ring)).1 rfl
              · exact (hpt ((1 - tb p) / (tb q - tb p)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 1
                  (by field_simp [show tb q - tb p ≠ 0 by linarith]; ring)).2 rfl
              · exact (hpt ((tb p - 1) / (tb p - tb q)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 1
                  (by field_simp [show tb p - tb q ≠ 0 by linarith]; ring)).2 rfl
            have hlp := hline_pt (R.v j) (R.v (R.next j)) hfp1 hfq1
            by_cases hj_is1 : j = i1
            · have hq_range : 2 ≤ (R.next j).val ∧ (R.next j).val + 2 ≤ R.verts.length := by
                have : (R.next j).val = 2 := by
                  simp [hj_is1, i1, SimplePoly.next, Nat.mod_eq_of_lt (show 2 < R.verts.length by omega)]
                omega
              have htb_p : tb (R.v j) = 0 := by rw [hj_is1]; exact htb_b
              rcases hnot_in_open (R.next j) hq_range.1 hq_range.2 hfq1 with hqlt | hqgt
              · exact convex_comb_le_zero_contra hr0' hr1' hrz0 (le_of_eq htb_p) (le_of_lt hqlt) htz_comb
              · have hc_mem : c ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.2.2.1 (by linarith) (le_of_lt hqgt) (by linarith)
                rcases (R.v_mem_edge_iff im j).mp hc_mem with h | h
                · have := congrArg Fin.val h; simp [im, hj_is1, i1] at this; omega
                · have := congrArg Fin.val h; simp [im] at this; omega
            · by_cases hnj_ism : R.next j = im
              · have hp_range : 2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length := by
                  have h1 : j.val ≠ 1 := fun h => hj_is1 (Fin.ext h); omega
                have htb_q : tb (R.v (R.next j)) = 1 := by rw [hnj_ism]; exact htb_c
                rcases hnot_in_open j hp_range.1 hp_range.2 hfp1 with hplt | hpgt
                · have hb_mem : b ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.1 (le_of_lt hplt) (by linarith) (by linarith)
                  rcases (R.v_mem_edge_iff i1 j).mp hb_mem with h | h
                  · exact hj_is1 h.symm
                  · rw [hnj_ism] at h; have := congrArg Fin.val h; simp [i1, im] at this; omega
                · exact convex_comb_ge_one_contra hr0' hr1' hrz1 (le_of_lt hpgt) (le_of_eq htb_q.symm) htz_comb
              · have hp_range : 2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length := by
                  have h1 : j.val ≠ 1 := fun h => hj_is1 (Fin.ext h); omega
                have hq_range : 2 ≤ (R.next j).val ∧ (R.next j).val + 2 ≤ R.verts.length := by
                  have hval : (R.next j).val = j.val + 1 := by
                    simp [SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)]
                  have hm' : (R.next j).val ≠ R.verts.length - 1 := fun h => hnj_ism (Fin.ext h)
                  omega
                rcases hnot_in_open j hp_range.1 hp_range.2 hfp1 with hplt | hpgt <;>
                rcases hnot_in_open (R.next j) hq_range.1 hq_range.2 hfq1 with hqlt | hqgt
                · exact convex_comb_le_zero_contra hr0' hr1' hrz0 (le_of_lt hplt) (le_of_lt hqlt) htz_comb
                · have hb_mem : b ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.1 (le_of_lt hplt) (by linarith) (by linarith)
                  rcases (R.v_mem_edge_iff i1 j).mp hb_mem with h | h
                  · exact hj_is1 h.symm
                  · have := congrArg Fin.val h; simp [i1] at this; omega
                · have hb_mem : b ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.2.1 (le_of_lt hqlt) (by linarith) (by linarith)
                  rcases (R.v_mem_edge_iff i1 j).mp hb_mem with h | h
                  · exact hj_is1 h.symm
                  · have := congrArg Fin.val h; simp [i1] at this; omega
                · exact convex_comb_ge_one_contra hr0' hr1' hrz1 (le_of_lt hpgt) (le_of_lt hqgt) htz_comb
    -- Midpoint of [b, c] has `inPoly R mid_bc = true` via closed segment from z_in ∈ T(1) to mid_bc!
    have hbc_in : inPoly R ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) = true := by
      set mid_bc := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c
      have hm_aff : mid_bc = (1 - (1 / 2 : ℝ)) • b + (1 / 2 : ℝ) • c := by
        ext coord; simp only [mid_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      set z_in := (1 / 2 : ℝ) • a + (1 / 4 : ℝ) • b + (1 / 4 : ℝ) • c
      have hz_in_s : sb z_in = 1 / 4 := by
        have : z_in = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • mid_bc := by
          ext coord; simp only [z_in, mid_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, hsb_aff, hsb_a, hm_aff, hsb_aff, hsb_b, hsb_c]; ring
      have hz_in_t : tb z_in = 1 / 4 := by
        have : z_in = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • mid_bc := by
          ext coord; simp only [z_in, mid_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, htb_aff, htb_a, hm_aff, htb_aff, htb_b, htb_c]; ring
      have hz_in_val : inPoly R z_in = true :=
        hT.2 z_in (by linarith) (by linarith) (by change sb z_in + tb z_in < 1; linarith)
      rw [← hz_in_val]
      apply inPoly_segment_inv R
      rw [Set.disjoint_left]
      intro y ⟨lam, hl0, hl1, hy⟩
      rcases eq_or_lt_of_le hl0 with rfl | hl0'
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hy
        rw [hy]
        exact Set.disjoint_left.mp hbc_disj ⟨1 / 2, by norm_num, by norm_num, hm_aff⟩
      · rw [hy]
        have hsb_m : sb mid_bc = 1 / 2 := by rw [hm_aff, hsb_aff, hsb_b, hsb_c]; ring
        have htb_m : tb mid_bc = 1 / 2 := by rw [hm_aff, htb_aff, htb_b, htb_c]; ring
        apply hT.1
        · rw [hsb_aff, hz_in_s, hsb_m]; linarith
        · rw [htb_aff, hz_in_t, htb_m]; linarith
        · rw [hfb_aff]; change (1 - lam) * (sb mid_bc + tb mid_bc) + lam * (sb z_in + tb z_in) < 1
          rw [hz_in_s, hz_in_t, hsb_m, htb_m]; linarith
    -- Rotate R by 1 to Q so [Q.v 0, Q.v (m-2)] = [b, c] and Q.v (m-1) = a!
    set Q := rotatePoly R 1
    have hQ_len : Q.verts.length = R.verts.length := List.length_rotate R.verts 1
    have hQ_L : leftSideVal Q = true := by rw [rotatePoly_leftSideVal, hR_L]
    have hQ_sum : angleSum Q = angleSum P := by rw [rotatePoly_angleSum, hR_sum]
    have hQ_v0 : Q.v ⟨0, by omega⟩ = b := by
      rw [rotatePoly_v]; simp [b, i1, Nat.mod_eq_of_lt (show 1 < R.verts.length by omega)]
    have hQ_vm2 : Q.v ⟨Q.verts.length - 2, by omega⟩ = c := by
      rw [rotatePoly_v]; congr 1; ext
      simp [im, hQ_len, Nat.mod_eq_of_lt (show R.verts.length - 2 + 1 < R.verts.length by omega)]; omega
    have hQ_vm1 : Q.v ⟨Q.verts.length - 1, by omega⟩ = a := by
      rw [rotatePoly_v]; congr 1; ext
      simp [i0, hQ_len, show R.verts.length - 1 + 1 = R.verts.length by omega]
    have hQ_bd : Q.boundary = R.boundary := by
      have hqv : ∀ k : Fin Q.verts.length,
          Q.v k = R.v ⟨(k.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ :=
        fun k => rotatePoly_v R 1 k
      ext z; simp only [SimplePoly.boundary, Set.mem_iUnion]
      constructor
      · rintro ⟨idx, hz⟩
        refine ⟨⟨(idx.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [hqv idx, hqv (Q.next idx)] at hz
        have hstep : R.next ⟨(idx.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ =
            ⟨((Q.next idx).val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [SimplePoly.next, hQ_len]
        rwa [hstep]
      · rintro ⟨idx, hz⟩
        set idx' : Fin Q.verts.length := ⟨(idx.val + R.verts.length - 1) % Q.verts.length, Nat.mod_lt _ (by omega)⟩
        refine ⟨idx', ?_⟩
        rw [hqv idx', hqv (Q.next idx')]
        have hidx1 : (idx'.val + 1) % R.verts.length = idx.val := by
          dsimp only [idx']; rw [hQ_len, Nat.add_mod ((idx.val + R.verts.length - 1) % R.verts.length),
            Nat.mod_mod, ← Nat.add_mod,
            show idx.val + R.verts.length - 1 + 1 = idx.val + R.verts.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        have hidx2 : ((Q.next idx').val + 1) % R.verts.length = (idx.val + 1) % R.verts.length := by
          simp only [SimplePoly.next, hQ_len]
          rw [hidx1]
        have h1 : (⟨(idx'.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ : Fin R.verts.length) = idx :=
          Fin.ext hidx1
        have h2 : (⟨((Q.next idx').val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ : Fin R.verts.length) =
            R.next idx := Fin.ext hidx2
        rwa [h1, h2]
    have hQ_diag_disj : Disjoint (openSeg (Q.v ⟨0, by omega⟩) (Q.v ⟨Q.verts.length - 2, by omega⟩)) Q.boundary := by
      rw [hQ_v0, hQ_vm2, hQ_bd]; exact hbc_disj
    have hQ_diag_in : inPoly Q ((1 / 2 : ℝ) • Q.v ⟨0, by omega⟩ + (1 / 2 : ℝ) • Q.v ⟨Q.verts.length - 2, by omega⟩) =
        leftSideVal Q := by
      rw [hQ_v0, hQ_vm2, rotatePoly_inPoly, hQ_L]; exact hbc_in
    obtain ⟨Q₁, Q₂, hlen1, hlen2, _, hQ2_v0, hQ2_vpos, _, _, hQ2_ang_ge2, hleft_eq, hsum_eq⟩ :=
      splitPoly_exists Q (by omega) (k := Q.verts.length - 2) (by omega) (by omega) hQ_diag_disj hQ_diag_in
    have hQ2_len3 : Q₂.verts.length = 3 := by omega
    have hQ2_v2 : Q₂.v ⟨2, by omega⟩ = a := by
      rw [hQ2_vpos ⟨2, by omega⟩ (by dsimp only; omega)]
      have hidx : (⟨Q.verts.length - 2 + 2 - 1, by omega⟩ : Fin Q.verts.length) = ⟨Q.verts.length - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx, hQ_vm1]
    have hQ2_lex : ∀ j : Fin Q₂.verts.length, j ≠ ⟨2, by omega⟩ → lexLt (Q₂.v ⟨2, by omega⟩) (Q₂.v j) := by
      intro j hj
      have hj_lt3 : j.val < 3 := by omega
      have hj_ne2 : j.val ≠ 2 := fun h => hj (Fin.ext h)
      rw [hQ2_v2]
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this, hQ2_v0, hQ_v0]
        exact hR_lex i1 (fun h => by have := congrArg Fin.val h; simp [i1] at this)
      · have hj1 : j.val = 1 := by omega
        have : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [this, hQ2_vpos _ (by dsimp only; omega)]
        have hidx : (⟨Q.verts.length - 2 + 1 - 1, by omega⟩ : Fin Q.verts.length) = ⟨Q.verts.length - 2, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx, hQ_vm2]
        exact hR_lex im (fun h => by have hv := congrArg Fin.val h; simp only [im, i0] at hv; omega)
    have hQ2_ang2 : Q₂.polyAngle ⟨2, by omega⟩ = R.polyAngle i0 := by
      rw [hQ2_ang_ge2 ⟨2, by omega⟩ (by dsimp only; omega)]
      have hidx : (⟨Q.verts.length - 2 + 2 - 1, by omega⟩ : Fin Q.verts.length) = ⟨Q.verts.length - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx, rotatePoly_polyAngle]
      congr 1; ext; simp [i0, hQ_len, show R.verts.length - 1 + 1 = R.verts.length by omega]
    have hQ2_L : leftSideVal Q₂ = true :=
      (lexMin_angle_ne_pi_and_leftSideVal Q₂ hQ2_lex).2.mpr (by rw [hQ2_ang2]; exact hR_ang0_lt_pi)
    have hQ1_L : leftSideVal Q₁ = true := (hleft_eq hQ_L).trans hQ2_L
    exact ⟨Q₁, Q₂, by omega, by omega, by omega, hQ1_L, hQ2_L, by rw [← hQ_sum, hsum_eq]⟩

/-- **Theorem P1a (CCW Polygon Angle Sum):** Every simple `m`-gon with `leftSideVal P = true`
(bounded interior on the left) satisfies `∑_{i} polyAngle P i = (m - 2) * π`. -/
theorem polygon_angle_sum_of_leftSideVal_true (P : SimplePoly) (hL : leftSideVal P = true) :
    angleSum P = ((P.verts.length : ℝ) - 2) * Real.pi := by
  suffices h : ∀ (n : ℕ) (Q : SimplePoly), Q.verts.length = n → leftSideVal Q = true →
      angleSum Q = ((n : ℝ) - 2) * Real.pi from h P.verts.length P rfl hL
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hlen hQL
    have hn3 : 3 ≤ n := by rw [← hlen]; exact Q.len_ge
    by_cases hn_eq : n = 3
    · subst hn_eq
      rw [polygon_angle_sum_three Q hlen hQL]
      norm_num
    · have hm4 : 4 ≤ Q.verts.length := by omega
      obtain ⟨P₁, P₂, hl1, hl2, hsum_len, hL1, hL2, hang⟩ := exists_ccw_diagonal_split Q hm4 hQL
      have h1 := ih P₁.verts.length (by omega) P₁ rfl hL1
      have h2 := ih P₂.verts.length (by omega) P₂ rfl hL2
      have hcast : (P₁.verts.length : ℝ) + (P₂.verts.length : ℝ) = (n : ℝ) + 2 := by
        exact_mod_cast (by omega : P₁.verts.length + P₂.verts.length = n + 2)
      rw [hang, h1, h2]
      linear_combination hcast * Real.pi

/-- **Theorem P1b (CW Polygon Angle Sum):** Every simple `m`-gon with `leftSideVal P = false`
(unbounded exterior on the left) satisfies `∑_{i} polyAngle P i = (m + 2) * π`. -/
theorem polygon_angle_sum_of_leftSideVal_false (P : SimplePoly) (hL : leftSideVal P = false) :
    angleSum P = ((P.verts.length : ℝ) + 2) * Real.pi := by
  have hrev_L : leftSideVal (reversePoly P) = true := by
    rw [reversePoly_leftSideVal, hL]; rfl
  have hrev_sum := polygon_angle_sum_of_leftSideVal_true (reversePoly P) hrev_L
  rw [reversePoly_angleSum] at hrev_sum
  have hlen : (reversePoly P).verts.length = P.verts.length := List.length_reverse
  rw [hlen] at hrev_sum
  linarith

/-- **Theorem P1 (Simple Polygon Angle-Sum Dichotomy):**
For EVERY simple polygon `P` with `m ≥ 3` vertices:
- `leftSideVal P = true  → angleSum P = (m - 2) * π`
- `leftSideVal P = false → angleSum P = (m + 2) * π` -/
theorem polygon_angle_sum_dichotomy (P : SimplePoly) :
    (leftSideVal P = true ∧ angleSum P = ((P.verts.length : ℝ) - 2) * Real.pi) ∨
    (leftSideVal P = false ∧ angleSum P = ((P.verts.length : ℝ) + 2) * Real.pi) := by
  cases h : leftSideVal P
  · exact Or.inr ⟨rfl, polygon_angle_sum_of_leftSideVal_false P h⟩
  · exact Or.inl ⟨rfl, polygon_angle_sum_of_leftSideVal_true P h⟩

end Erdos1066.Lower5_19.PolygonalJordan
