module

public import Erdos1066.Lower5_19_Preservation

@[expose] public section

/-!
# Pillar III (Part 3b): Soundness of `initState`, `commitLatticeStep`, `applyD2Step`, & Trace Replay

This module establishes the step-level geometric preservation theorems on `ExistsPostMergeInv`:
1. **Section 1 (`BasicInv` & Atomic Mutator Calculus):** Combinatorial invariants (`Nodup`,
   subset, irreflexivity, `ext`/`v2c` keys) preserved across every atomic `StripState` mutator.
2. **Section 2 (`initState_sound`):** Proves that for any valid `(b, z, fr)` matching `BucketHyp B b`
   and `hrigid`, `StripState.initState b z fr = some st0` satisfies `ExistsPostMergeInv B b st0`
   (building `GeoInv` on the pre-refresh state and invoking `refreshAll_sound`).
3. **Section 3 (`commitLatticeStep_sound`):** Combines `tight_six_forces_eisenstein_sites`
   (`Lower5_19_Soundness.lean`) with single-site `geoInv_addLatSite` and `refreshAll_sound` to prove
   Phase-A + Phase-B soundness for arbitrary batches of `lattice_force` steps.
4. **Section 4 (`applyD2Step_sound`):** Proves existential preservation `∃ d2', PostMergeInv B b d2' st'`
   for all four Lemma D2 steps (`.d2Y1`, `.d2Wstar`, `.d2X1`, `.d2Z`), including automatic
   fresh-flag proofs (`hasY1 = false`, `hasWstar = false`), angle enclosures, and `d2StepGuard`.
5. **Section 5 (`checkRoundWF`, `verifyLeafWF`, & `leaf_wf_contradiction`):** Connects
   `verifyLeafWF b leaf = true ∧ verifyLeaf b leaf = true` via round-by-round induction to `False`
   using `DetailedSoundModel.detailed_final_contradiction` and `M.hmin_openNb`.
-/

namespace Erdos1066.Lower5_19.Steps

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.ClassII
open Erdos1066.Lower5_19.LatticeFlank
open Erdos1066.Lower5_19.Invariant
open Erdos1066.Lower5_19.Preservation

/-! ## Section 1: `BasicInv` & Atomic Mutator Calculus -/

/-- Core combinatorial invariants of `StripState` (10 of the 19 fields of `StructInv`). -/
structure BasicInv (st : StripState) : Prop where
  verts_nodup : st.verts.Nodup
  sel_nodup : st.sel.Nodup
  sel_sub : ∀ u, st.isSel u = true → st.hasVert u = true
  edges_sub : ∀ e ∈ st.edges, st.hasVert e.1 = true ∧ st.hasVert e.2 = true
  edges_irrefl : ∀ e ∈ st.edges, e.1 ≠ e.2
  ext_nodup : (st.ext.map Prod.fst).Nodup
  ext_keys : ∀ u, (∃ p ∈ st.ext, p.1 = u) ↔ st.hasVert u = true
  v2c_nodup_fst : (st.v2c.map Prod.fst).Nodup
  v2c_nodup_snd : (st.v2c.map Prod.snd).Nodup
  v2c_sub : ∀ w c, (w, c) ∈ st.v2c → st.hasVert w = true

lemma StructInv.toBasic {st : StripState} (h : StructInv st) : BasicInv st :=
  ⟨h.verts_nodup, h.sel_nodup, h.sel_sub, h.edges_sub, h.edges_irrefl,
   h.ext_nodup, h.ext_keys, h.v2c_nodup_fst, h.v2c_nodup_snd, h.v2c_sub⟩

lemma basicInv_empty (h : Option Nat) (z : Nat) (fr : Option (Nat × Nat))
    (srAdj eL eR : Option Bool) (rigidSub : RigidSub) :
    BasicInv { h, z, flatRun := fr, srAdj, eL, eR, rigidSub,
               verts := [], sel := [], edges := [], ext := [], v2c := [] } := by
  refine ⟨List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, List.nodup_nil, ?_, List.nodup_nil, List.nodup_nil, ?_⟩
  · intro u hu; simp [StripState.isSel] at hu
  · intro e he; cases he
  · intro e he; cases he
  · intro u; simp [StripState.hasVert]
  · intro w c hwc; cases hwc

lemma basicInv_setExt {st : StripState} (B : BasicInv st) (v : VId) (cap : Nat) :
    BasicInv (st.setExt v cap) := by
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, B.edges_sub, B.edges_irrefl,
    by rw [map_fst_setExt]; exact B.ext_nodup, ?_, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
  intro u
  have h1 : (∃ p ∈ (st.setExt v cap).ext, p.1 = u) ↔ u ∈ (st.setExt v cap).ext.map Prod.fst := by
    simp [List.mem_map]
  have h2 : (∃ p ∈ st.ext, p.1 = u) ↔ u ∈ st.ext.map Prod.fst := by simp [List.mem_map]
  rw [h1, map_fst_setExt, ← h2]; exact B.ext_keys u

lemma basicInv_minExt {st : StripState} (B : BasicInv st) (v : VId) (cap : Nat) :
    BasicInv (st.minExt v cap) := by
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, B.edges_sub, B.edges_irrefl,
    by rw [map_fst_minExt]; exact B.ext_nodup, ?_, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
  intro u
  have h1 : (∃ p ∈ (st.minExt v cap).ext, p.1 = u) ↔ u ∈ (st.minExt v cap).ext.map Prod.fst := by
    simp [List.mem_map]
  have h2 : (∃ p ∈ st.ext, p.1 = u) ↔ u ∈ st.ext.map Prod.fst := by simp [List.mem_map]
  rw [h1, map_fst_minExt, ← h2]; exact B.ext_keys u

lemma basicInv_addVert {st : StripState} (B : BasicInv st) (v : VId) (cap : Nat) :
    BasicInv (st.addVert v cap) := by
  dsimp only [StripState.addVert]
  by_cases hv : st.hasVert v = true
  · rw [ite_eq_left hv]; exact basicInv_minExt B v cap
  · rw [ite_eq_right hv]
    have hv_not : v ∉ st.verts := fun hm => hv ((hasVert_iff st v).mpr hm)
    have hhv_mono : ∀ u, st.hasVert u = true →
        ({ st with verts := v :: st.verts, ext := (v, cap) :: st.ext } : StripState).hasVert u = true := by
      intro u hu; rw [hasVert_iff] at hu ⊢; exact List.mem_cons_of_mem v hu
    refine ⟨List.nodup_cons.mpr ⟨hv_not, B.verts_nodup⟩, B.sel_nodup,
      fun u hu => hhv_mono u (B.sel_sub u hu),
      fun e he => ⟨hhv_mono _ (B.edges_sub e he).1, hhv_mono _ (B.edges_sub e he).2⟩,
      B.edges_irrefl, ?_, ?_, B.v2c_nodup_fst, B.v2c_nodup_snd,
      fun w c hwc => hhv_mono w (B.v2c_sub w c hwc)⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, B.ext_nodup⟩
      intro hm; obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
      exact hv ((B.ext_keys v).mp ⟨p, hp, hpf⟩)
    · intro u
      rw [hasVert_iff]; simp only [List.mem_cons]
      constructor
      · rintro ⟨p, rfl | hp, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ((hasVert_iff st p.1).mp ((B.ext_keys p.1).mp ⟨p, hp, rfl⟩))
      · rintro (rfl | hu)
        · exact ⟨(u, cap), Or.inl rfl, rfl⟩
        · obtain ⟨p, hp, hpf⟩ := (B.ext_keys u).mpr ((hasVert_iff st u).mpr hu)
          exact ⟨p, Or.inr hp, hpf⟩

lemma basicInv_addSel {st : StripState} (B : BasicInv st) {v : VId} (hv : st.hasVert v = true) :
    BasicInv (st.addSel v) := by
  dsimp only [StripState.addSel]
  by_cases hs : st.isSel v = true
  · rw [ite_eq_left hs]; exact B
  · rw [ite_eq_right hs]
    have hnot : v ∉ st.sel := fun hm => hs ((isSel_iff st v).mpr hm)
    refine ⟨B.verts_nodup, List.nodup_cons.mpr ⟨hnot, B.sel_nodup⟩, ?_,
      B.edges_sub, B.edges_irrefl, B.ext_nodup, B.ext_keys,
      B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
    intro u hu
    rw [isSel_iff] at hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hv
    · exact B.sel_sub u ((isSel_iff st u).mpr hu')

lemma basicInv_addEdge {st : StripState} (B : BasicInv st) {u v : VId}
    (hu : st.hasVert u = true) (hv : st.hasVert v = true) :
    BasicInv (st.addEdge u v) := by
  dsimp only [StripState.addEdge]
  by_cases hc : (u == v || st.hasEdge u v) = true
  · rw [ite_eq_left hc]; exact B
  · rw [ite_eq_right hc]
    have hne : u ≠ v := fun h => hc (by simp [h, (vid_beq_iff v v).mpr rfl])
    refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, ?_, ?_,
      B.ext_nodup, B.ext_keys, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hu, hv⟩
      · exact B.edges_sub e he'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hne
      · exact B.edges_irrefl e he'

lemma basicInv_removeEdge {st : StripState} (B : BasicInv st) (u v : VId) :
    BasicInv (st.removeEdge u v) := by
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, ?_, ?_,
    B.ext_nodup, B.ext_keys, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
  · intro e he; exact B.edges_sub e (List.mem_filter.mp he).1
  · intro e he; exact B.edges_irrefl e (List.mem_filter.mp he).1

lemma basicInv_regCoord {st : StripState} (B : BasicInv st) {v : VId} (c : Int × Int)
    (hv : st.hasVert v = true) : BasicInv (st.regCoord v c) := by
  have hnd := v2c_regCoord_nodup B.v2c_nodup_fst B.v2c_nodup_snd v c
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, B.edges_sub, B.edges_irrefl,
    B.ext_nodup, B.ext_keys, hnd.1, hnd.2, ?_⟩
  intro w cw hmem
  rcases (mem_v2c_regCoord st v c w cw).mp hmem with ⟨rfl, rfl⟩ | ⟨hm, _, _⟩
  · exact hv
  · exact B.v2c_sub w cw hm

/-- Helper: `addVert` preserves `h, z, flatRun, srAdj, eL, eR, rigidSub, hasY1, hasWstar, hasX1, hasY1nt, sel, edges, v2c`. -/
lemma addVert_fields (st : StripState) (v : VId) (cap : Nat) :
    let s := st.addVert v cap
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.sel = st.sel ∧ s.edges = st.edges ∧ s.v2c = st.v2c := by
  dsimp only [StripState.addVert]
  split_ifs <;> simp [StripState.minExt]

/-- Helper: `addSel` preserves all fields except `sel`. -/
lemma addSel_fields (st : StripState) (v : VId) :
    let s := st.addSel v
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.edges = st.edges ∧ s.ext = st.ext ∧ s.v2c = st.v2c := by
  dsimp only [StripState.addSel]
  split_ifs <;> simp

/-- Helper: `regCoord` preserves all fields except `v2c`. -/
lemma regCoord_fields (st : StripState) (v : VId) (c : Int × Int) :
    let s := st.regCoord v c
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.sel = st.sel ∧ s.edges = st.edges ∧ s.ext = st.ext := by
  simp [StripState.regCoord]

/-- Helper: `removeEdge` preserves all fields except `edges`. -/
lemma removeEdge_fields (st : StripState) (u v : VId) :
    let s := st.removeEdge u v
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.sel = st.sel ∧ s.ext = st.ext ∧ s.v2c = st.v2c := by
  simp [StripState.removeEdge]

/-- Default placeholder `ActiveD2Pts` used at Round 0 (when all D2 flags are `false`). -/
def defaultD2 {M : MinimalCounterexample} (B : StripBreakData M) : ActiveD2Pts :=
  ⟨B.pPt 0, B.pPt 0, B.pPt 0⟩

/-! ## Section 2: `initState_sound` -/

/-- Exact pre-refresh stages of `StripState.initState` (mirroring `Lower5_19_Cert.lean:525–612`). -/
private def initSt0 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  let (h, srAdj, eL, eR, rigidSub) := bucketSpec b
  { h, z, flatRun := fr, srAdj, eL, eR, rigidSub,
    verts := [], sel := [], edges := [], ext := [], v2c := [] }

private def initSt1Step (h : Option Nat) (z : Nat) (st0 : StripState) : StripState :=
  let st := st0.addVert (VId.p (-1)) 2
  let st := (List.range 8).foldl (fun s i => s.addVert (VId.p (Int.ofNat i)) 0) st
  let st := st.addVert (VId.p 8) 4
  let st := (List.range 8).foldl (fun s i =>
    let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
    s.addVert (VId.q i) cap) st
  let st := (st.addEdge (VId.p (-1)) (VId.p 0)).addEdge (VId.p (-1)) (VId.q 0)
  let st := (List.range 8).foldl (fun s i =>
    let pi := VId.p (Int.ofNat i)
    let pip1 := VId.p (Int.ofNat (i + 1))
    let qi := VId.q i
    ((s.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) st
  let st := (List.range 7).foldl (fun s k =>
    let i := k + 1
    if z0 z i then s.addEdge (VId.q (i - 1)) (VId.q i) else s) st
  (List.range 5).foldl (fun s k =>
    let i := k + 1
    let rn := rName h i
    let sn := sName h i
    (((s.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) st

private def initSt1 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt1Step (bucketSpec b).1 z (initSt0 b z fr)

private def initSt2Step (h : Option Nat) (z : Nat) (st1 : StripState) : StripState :=
  (List.range 4).foldl (fun s k =>
    let i := k + 1
    if !isTDef h i then s
    else
      let ti := VId.t i
      let s :=
        if isTDef h (i - 1) then
          if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) ti else s
        else s.addEdge (rName h i) ti
      let s :=
        if isTDef h (i + 1) then
          if z0 z (i + 1) && z0 z (i + 2) then s.addEdge ti (VId.t (i + 1)) else s
        else s.addEdge ti (sName h (i + 1))
      s.setExt ti 2) st1

private def initSt2 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt2Step (bucketSpec b).1 z (initSt1 b z fr)

private def initSt3Step (st2 : StripState) : StripState :=
  st2.verts.foldl (fun s v =>
    if isRS v || v == VId.p 8 || v == VId.q 7 then s else s.addSel v) st2

private def initSt3 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt3Step (initSt2 b z fr)

private def initSt4Step (h : Option Nat) (fr : Option (Nat × Nat)) (st3 : StripState) : StripState :=
  match fr with
  | none => st3
  | some (L, R) =>
    let Li : Int := Int.ofNat L
    let s : StripState := (List.range (R + 2 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let pk := VId.p (Int.ofNat k)
      if a.hasVert pk then a.regCoord pk (Int.ofNat k - Li, 0) else a) st3
    let s : StripState := (List.range (R + 1 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let qk := VId.q k
      if a.hasVert qk then a.regCoord qk (Int.ofNat k - Li, 1) else a) s
    (List.range (R - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      if isTDef h k then a.regCoord (VId.t k) (Int.ofNat k - Li, 2) else a) s

private def initSt4 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt4Step (bucketSpec b).1 fr (initSt3 b z fr)

private def initSt5Step (h : Option Nat) (srAdj eL eR : Option Bool)
    (fr : Option (Nat × Nat)) (st4 : StripState) : StripState :=
  match h, srAdj with
  | some h0, some sr =>
    if h0 == 2 || h0 == 3 then
      let sh := VId.s h0
      let rhp1 := VId.r (h0 + 1)
      let tL := VId.t (h0 - 1)
      let tR := VId.t (h0 + 1)
      let s := (((st4.minExt sh 2).minExt rhp1 2).addSel sh).addSel rhp1
      let s := if eL == some false then s.removeEdge sh tL else s.addEdge sh tL
      let s := if eR == some false then s.removeEdge rhp1 tR else s.addEdge rhp1 tR
      let s := if sr then s.addEdge sh rhp1 else s
      match fr with
      | none => s
      | some (L, _) =>
        let cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
        let s :=
          if eL == some true && (s.getCoord (VId.q h0)).isSome && (s.getCoord tL).isSome &&
             (s.getAtCoord cPin).isNone then s.regCoord sh cPin
          else s
        if eR == some true && (s.getCoord (VId.q (h0 + 1))).isSome && (s.getCoord tR).isSome &&
           (s.getAtCoord cPin).isNone then s.regCoord rhp1 cPin
        else s
    else st4
  | _, _ => st4

private def initSt5 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  let (h, srAdj, eL, eR, _) := bucketSpec b
  initSt5Step h srAdj eL eR fr (initSt4 b z fr)

private lemma initState_decomp {b : BucketId} {z : Nat} {fr : Option (Nat × Nat)} {st0 : StripState}
    (hinit : StripState.initState b z fr = some st0) :
    isValidHZ (bucketSpec b).1 z = true ∧
    (∀ L R, fr = some (L, R) → L < R ∧ R ≤ 7 ∧ ∀ d, d < R - L → z0 z (L + 1 + d) = true) ∧
    st0 = (initSt5 b z fr).refreshAll := by
  have hbody : ∀ (h : Option Nat) (srAdj eL eR : Option Bool) (rigidSub : RigidSub)
      (fr' : Option (Nat × Nat)),
      (let st0 : StripState := { h, z, flatRun := fr', srAdj, eL, eR, rigidSub, verts := [], sel := [], edges := [], ext := [], v2c := [] }
       let st := st0.addVert (VId.p (-1)) 2
       let st := (List.range 8).foldl (fun s i => s.addVert (VId.p (Int.ofNat i)) 0) st
       let st := st.addVert (VId.p 8) 4
       let st := (List.range 8).foldl (fun s i =>
         let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
         s.addVert (VId.q i) cap) st
       let st := (st.addEdge (VId.p (-1)) (VId.p 0)).addEdge (VId.p (-1)) (VId.q 0)
       let st := (List.range 8).foldl (fun s i =>
         let pi := VId.p (Int.ofNat i); let pip1 := VId.p (Int.ofNat (i + 1)); let qi := VId.q i
         ((s.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) st
       let st := (List.range 7).foldl (fun s k =>
         let i := k + 1; if z0 z i then s.addEdge (VId.q (i - 1)) (VId.q i) else s) st
       let st := (List.range 5).foldl (fun s k =>
         let i := k + 1; let rn := rName h i; let sn := sName h i
         (((s.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) st
       let st := (List.range 4).foldl (fun s k =>
         let i := k + 1
         if !isTDef h i then s
         else
           let ti := VId.t i
           let s := if isTDef h (i - 1) then if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) ti else s else s.addEdge (rName h i) ti
           let s := if isTDef h (i + 1) then if z0 z (i + 1) && z0 z (i + 2) then s.addEdge ti (VId.t (i + 1)) else s else s.addEdge ti (sName h (i + 1))
           s.setExt ti 2) st
       let st := st.verts.foldl (fun s v => if isRS v || v == VId.p 8 || v == VId.q 7 then s else s.addSel v) st
       let st := match fr' with
         | none => st
         | some (L, R) =>
           let Li : Int := Int.ofNat L
           let s : StripState := (List.range (R + 2 - L)).foldl (fun (a : StripState) d =>
             let k := L + d; let pk := VId.p (Int.ofNat k)
             if a.hasVert pk then a.regCoord pk (Int.ofNat k - Li, 0) else a) st
           let s : StripState := (List.range (R + 1 - L)).foldl (fun (a : StripState) d =>
             let k := L + d; let qk := VId.q k
             if a.hasVert qk then a.regCoord qk (Int.ofNat k - Li, 1) else a) s
           (List.range (R - L)).foldl (fun (a : StripState) d =>
             let k := L + d; if isTDef h k then a.regCoord (VId.t k) (Int.ofNat k - Li, 2) else a) s
       match h, srAdj with
       | some h0, some sr =>
         if h0 == 2 || h0 == 3 then
           let sh := VId.s h0; let rhp1 := VId.r (h0 + 1); let tL := VId.t (h0 - 1); let tR := VId.t (h0 + 1)
           let s := (((st.minExt sh 2).minExt rhp1 2).addSel sh).addSel rhp1
           let s := if eL == some false then s.removeEdge sh tL else s.addEdge sh tL
           let s := if eR == some false then s.removeEdge rhp1 tR else s.addEdge rhp1 tR
           let s := if sr then s.addEdge sh rhp1 else s
           match fr' with
           | none => s
           | some (L, _) =>
             let cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
             let s := if eL == some true && (s.getCoord (VId.q h0)).isSome && (s.getCoord tL).isSome && (s.getAtCoord cPin).isNone then s.regCoord sh cPin else s
             if eR == some true && (s.getCoord (VId.q (h0 + 1))).isSome && (s.getCoord tR).isSome && (s.getAtCoord cPin).isNone then s.regCoord rhp1 cPin else s
         else st
       | _, _ => st) =
      initSt5Step h srAdj eL eR fr' (initSt4Step h fr' (initSt3Step (initSt2Step h z (initSt1Step h z
        { h, z, flatRun := fr', srAdj, eL, eR, rigidSub, verts := [], sel := [], edges := [], ext := [], v2c := [] })))) := by
    intro h srAdj eL eR rigidSub fr'
    extract_lets s0 s1a s1b s1c s1d s1e s1f s1g s1 s2 s3 s4
    have hs0 : s0 = { h, z, flatRun := fr', srAdj, eL, eR, rigidSub, verts := [], sel := [], edges := [], ext := [], v2c := [] } := rfl
    clear_value s0
    have hs1 : s1 = initSt1Step h z s0 := rfl
    clear_value s1a s1b s1c s1d s1e s1f s1g s1
    have hs2 : s2 = initSt2Step h z s1 := rfl
    clear_value s2
    have hs3 : s3 = initSt3Step s2 := rfl
    clear_value s3
    have hs4 : s4 = initSt4Step h fr' s3 := by cases fr' with | none => rfl | some p => rcases p with ⟨L, R⟩; rfl
    clear_value s4
    rw [← hs0, ← hs1, ← hs2, ← hs3, ← hs4]
    cases h with
    | none => rfl
    | some h0 =>
      cases srAdj with
      | none => rfl
      | some sr =>
        cases fr' with
        | none => rfl
        | some p => rcases p with ⟨L, R⟩; rfl
  unfold StripState.initState at hinit
  cases hval : isValidHZ (bucketSpec b).1 z
  · simp [hval] at hinit
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinit
    cases fr with
    | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinit
      refine ⟨rfl, fun _ _ h => (by cases h), ?_⟩
      rw [← hinit]; apply congrArg StripState.refreshAll
      exact hbody (bucketSpec b).1 (bucketSpec b).2.1 (bucketSpec b).2.2.1 (bucketSpec b).2.2.2.1 (bucketSpec b).2.2.2.2 none
    | some p =>
      rcases p with ⟨L, R⟩
      cases hfr_c : (decide (L < R) && decide (R ≤ 7) && (List.range (R - L)).all (fun d => z0 z (L + 1 + d)))
      · simp [hfr_c] at hinit
      · simp only [hfr_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinit
        refine ⟨rfl, ?_, ?_⟩
        · intro L' R' heq
          injection heq with hp; injection hp with hL hR; subst hL; subst hR
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hfr_c
          exact ⟨hfr_c.1.1, hfr_c.1.2, hfr_c.2⟩
        · rw [← hinit]; apply congrArg StripState.refreshAll
          exact hbody (bucketSpec b).1 (bucketSpec b).2.1 (bucketSpec b).2.2.1 (bucketSpec b).2.2.2.1 (bucketSpec b).2.2.2.2 (some (L, R))

/-- Exact characterization of `rName` and `sName` embeddings in `canonicalEmb`. -/
private lemma canonicalEmb_rName {M : MinimalCounterexample} (B : StripBreakData M)
    (fr : Option (Nat × Nat)) (d2 : ActiveD2Pts) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    canonicalEmb B fr d2 (rName B.hOpt i) = some (B.rPt i) := by
  unfold rName
  by_cases hi1 : i = 1
  · subst hi1; simp [canonicalEmb]
  · rw [ite_eq_right (by simp [hi1])]
    by_cases hbrk : B.hOpt = some (i - 1)
    · rw [ite_eq_left (by simp [hbrk])]; simp [canonicalEmb, h1, h5]
    · rw [ite_eq_right (by simp [hbrk])]
      have htd : isTDef B.hOpt (i - 1) = true := by
        simp [isTDef]; refine ⟨⟨by omega, by omega⟩, hbrk⟩
      simp only [canonicalEmb, ite_eq_left htd]
      have hnb := (B.nonbreak_eq_tPt (i := i - 1) (by omega) (by omega) hbrk).2
      rw [show i - 1 + 1 = i by omega] at hnb
      rw [hnb]

private lemma canonicalEmb_sName {M : MinimalCounterexample} (B : StripBreakData M)
    (fr : Option (Nat × Nat)) (d2 : ActiveD2Pts) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    canonicalEmb B fr d2 (sName B.hOpt i) = some (B.sPt i) := by
  unfold sName
  by_cases hi5 : i = 5
  · subst hi5; simp [canonicalEmb]
  · rw [ite_eq_right (by simp [hi5])]
    by_cases hbrk : B.hOpt = some i
    · rw [ite_eq_left (by simp [hbrk])]; simp [canonicalEmb, h1, h5]
    · rw [ite_eq_right (by simp [hbrk])]
      have htd : isTDef B.hOpt i = true := by
        simp [isTDef]; refine ⟨⟨by omega, by omega⟩, hbrk⟩
      simp only [canonicalEmb, ite_eq_left htd]
      rw [(B.nonbreak_eq_tPt h1 (by omega) hbrk).1]

private lemma isTDef_iff (h : Option Nat) (i : Nat) :
    isTDef h i = true ↔ 1 ≤ i ∧ i ≤ 4 ∧ h ≠ some i := by
  simp [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]

/-- Exact `ValidVId` predicate for the Round-0 base state (no `.lat`, no `.d2`). -/
private def BaseValidVId (h : Option Nat) : VId → Prop
  | .p k => -1 ≤ k ∧ k ≤ 8
  | .q j => j ≤ 7
  | .t i => isTDef h i = true
  | .r i => 1 ≤ i ∧ i ≤ 5 ∧ (i = 1 ∨ h = some (i - 1))
  | .s i => 1 ≤ i ∧ i ≤ 5 ∧ (i = 5 ∨ h = some i)
  | _    => False

private lemma rName_valid (h : Option Nat) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    BaseValidVId h (rName h i) := by
  unfold rName
  by_cases hi1 : i = 1
  · subst hi1; simp [BaseValidVId]
  · rw [ite_eq_right (by simp [hi1])]
    by_cases hbrk : h = some (i - 1)
    · rw [ite_eq_left (by simp [hbrk])]; exact ⟨h1, h5, Or.inr hbrk⟩
    · rw [ite_eq_right (by simp [hbrk])]; exact (isTDef_iff h (i - 1)).mpr ⟨by omega, by omega, hbrk⟩

private lemma sName_valid (h : Option Nat) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    BaseValidVId h (sName h i) := by
  unfold sName
  by_cases hi5 : i = 5
  · subst hi5; simp [BaseValidVId]
  · rw [ite_eq_right (by simp [hi5])]
    by_cases hbrk : h = some i
    · rw [ite_eq_left (by simp [hbrk])]; exact ⟨h1, h5, Or.inr hbrk⟩
    · rw [ite_eq_right (by simp [hbrk])]; exact (isTDef_iff h i).mpr ⟨by omega, by omega, hbrk⟩

/-- Structural + metadata + vertex/edge/ext characterization of `initSt1`. -/
private lemma initSt1_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask) :
    let s1 := initSt1 b z fr
    let h := (bucketSpec b).1
    BasicInv s1 ∧
    (s1.h = h ∧ s1.z = z ∧ s1.flatRun = fr ∧ s1.srAdj = (bucketSpec b).2.1 ∧
     s1.eL = (bucketSpec b).2.2.1 ∧ s1.eR = (bucketSpec b).2.2.2.1 ∧
     s1.rigidSub = (bucketSpec b).2.2.2.2 ∧
     s1.hasY1 = false ∧ s1.hasWstar = false ∧ s1.hasX1 = false ∧ s1.hasY1nt = false ∧
     s1.sel = [] ∧ s1.v2c = []) ∧
    (∀ u, s1.hasVert u = true ↔ BaseValidVId h u) ∧
    (s1.getExt (.p (-1)) = 2 ∧ (∀ i : Nat, i ≤ 7 → s1.getExt (.p (Int.ofNat i)) = 0) ∧
     s1.getExt (.q 0) = 4 ∧ (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.getExt (.q i) = 0) ∧
     s1.getExt (.q 6) = 2 ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.hasVert (.r i) = true → s1.getExt (.r i) = 5) ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.hasVert (.s i) = true → s1.getExt (.s i) = 5)) ∧
    (s1.hasEdge (.p (-1)) (.p 0) = true ∧ s1.hasEdge (.p (-1)) (.q 0) = true ∧
     (∀ i : Nat, i ≤ 7 → s1.hasEdge (.p (Int.ofNat i)) (.p (Int.ofNat (i + 1))) = true ∧
       s1.hasEdge (.p (Int.ofNat i)) (.q i) = true ∧ s1.hasEdge (.p (Int.ofNat (i + 1))) (.q i) = true) ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 7 → z0 z i = true → s1.hasEdge (.q (i - 1)) (.q i) = true) ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.hasEdge (.q i) (rName h i) = true ∧ s1.hasEdge (.q i) (sName h i) = true)) ∧
    (∀ u v, s1.hasEdge u v = true →
      (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
        canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
      ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) ∧
    (∀ u i, s1.hasEdge u (.t i) = true → isRS u = false) := by
  -- Build step-by-step across the 7 folds in `initSt1`!
  dsimp only [initSt1, initSt1Step]
  set h := (bucketSpec b).1
  have hh_eq : h = B.hOpt := hb.hh.symm
  -- Step A: `sA` = after adding `p (-1)..p 8` and `q 0..q 7`
  set sA0 := (initSt0 b z fr).addVert (VId.p (-1)) 2
  set sA1 := (List.range 8).foldl (fun s i => s.addVert (VId.p (Int.ofNat i)) 0) sA0
  set sA2 := sA1.addVert (VId.p 8) 4
  set sA := (List.range 8).foldl (fun s i =>
    let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
    s.addVert (VId.q i) cap) sA2
  -- Helper: `addVert` preserves `BasicInv`, fields, and tracks `hasVert`/`getExt`
  have hB0 : BasicInv (initSt0 b z fr) := basicInv_empty _ _ _ _ _ _ _
  have hBA0 : BasicInv sA0 := basicInv_addVert hB0 _ _
  have hA0_meta : sA0.h = h ∧ sA0.z = z ∧ sA0.flatRun = fr ∧ sA0.srAdj = (bucketSpec b).2.1 ∧
      sA0.eL = (bucketSpec b).2.2.1 ∧ sA0.eR = (bucketSpec b).2.2.2.1 ∧
      sA0.rigidSub = (bucketSpec b).2.2.2.2 ∧
      sA0.hasY1 = false ∧ sA0.hasWstar = false ∧ sA0.hasX1 = false ∧ sA0.hasY1nt = false ∧
      sA0.sel = [] ∧ sA0.edges = [] ∧ sA0.v2c = [] := by
    have hf := addVert_fields (initSt0 b z fr) (VId.p (-1)) 2
    simp only [initSt0] at hf; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  -- Fold over `List.range 8` for `p 0..7`
  have hfold_p : ∀ (l : List Nat) (s : StripState),
      BasicInv s → (∀ i ∈ l, s.hasVert (.p (Int.ofNat i)) = false) → l.Nodup →
      let r := l.foldl (fun a i => a.addVert (VId.p (Int.ofNat i)) 0) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.sel = s.sel ∧ r.edges = s.edges ∧ r.v2c = s.v2c) ∧
      (∀ u, r.hasVert u = true ↔ s.hasVert u = true ∨ ∃ i ∈ l, u = .p (Int.ofNat i)) ∧
      (∀ i ∈ l, r.getExt (.p (Int.ofNat i)) = 0) ∧
      (∀ u, s.hasVert u = true → (∀ i ∈ l, u ≠ .p (Int.ofNat i)) → r.getExt u = s.getExt u) := by
    intro l; induction l with
    | nil =>
      intro s hB _ _
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp, by simp, fun _ _ _ => rfl⟩
    | cons a rest ih =>
      intro s hB hfresh hnd
      rw [List.nodup_cons] at hnd
      have ha_fresh : s.hasVert (.p (Int.ofNat a)) = false := hfresh a (List.mem_cons_self ..)
      have hB' := basicInv_addVert hB (.p (Int.ofNat a)) 0
      have hf' := addVert_fields s (.p (Int.ofNat a)) 0
      have hrest_fresh : ∀ i ∈ rest, (s.addVert (.p (Int.ofNat a)) 0).hasVert (.p (Int.ofNat i)) = false := by
        intro i hi
        cases hv : (s.addVert (.p (Int.ofNat a)) 0).hasVert (.p (Int.ofNat i))
        · rfl
        · exfalso
          rcases (hasVert_addVert s _ 0 _).mp hv with heq | hold
          · injection heq with hki
            have : i = a := Int.ofNat.inj hki
            exact hnd.1 (this ▸ hi)
          · rw [hfresh i (List.mem_cons_of_mem a hi)] at hold; cases hold
      have hih := ih (s.addVert (.p (Int.ofNat a)) 0) hB' hrest_fresh hnd.2
      simp only [List.foldl_cons]
      refine ⟨hih.1, ?_, ?_, ?_, ?_⟩
      · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
          hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro u; rw [hih.2.2.1, hasVert_addVert]; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hu) | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨i, Or.inr hi, rfl⟩
        · rintro (hu | ⟨i, rfl | hi, rfl⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨i, hi, rfl⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · rw [hih.2.2.2.2 (.p (Int.ofNat i)) ((hasVert_addVert ..).mpr (Or.inl rfl))
              (fun j hj hja => by injection hja with h'; exact hnd.1 (Int.ofNat.inj h'.symm ▸ hj))]
          exact (getExt_addVert hB.ext_nodup hB.ext_keys (.p (Int.ofNat i)) 0 (.p (Int.ofNat i)) ((hasVert_addVert ..).mpr (Or.inl rfl))).trans
            (by rw [ite_eq_left rfl, ite_eq_right (by rw [ha_fresh]; simp)])
        · exact hih.2.2.2.1 i hi'
      · intro u hus hu
        have hu' : (s.addVert (.p (Int.ofNat a)) 0).hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hus)
        rw [hih.2.2.2.2 u hu' (fun i hi => hu i (List.mem_cons_of_mem a hi))]
        exact (getExt_addVert hB.ext_nodup hB.ext_keys (.p (Int.ofNat a)) 0 u hu').trans
          (by rw [ite_eq_right (hu a (List.mem_cons_self ..))])
  -- Fold over `List.range 8` for `q 0..7`
  have hfold_q : ∀ (l : List Nat) (s : StripState),
      BasicInv s → (∀ i ∈ l, s.hasVert (.q i) = false) → l.Nodup →
      let r := l.foldl (fun a i =>
        let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
        a.addVert (VId.q i) cap) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.sel = s.sel ∧ r.edges = s.edges ∧ r.v2c = s.v2c) ∧
      (∀ u, r.hasVert u = true ↔ s.hasVert u = true ∨ ∃ i ∈ l, u = .q i) ∧
      (∀ i ∈ l, r.getExt (.q i) = if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4) ∧
      (∀ u, s.hasVert u = true → (∀ i ∈ l, u ≠ .q i) → r.getExt u = s.getExt u) := by
    intro l; induction l with
    | nil =>
      intro s hB _ _
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp, by simp, fun _ _ _ => rfl⟩
    | cons a rest ih =>
      intro s hB hfresh hnd
      rw [List.nodup_cons] at hnd
      set ca := if 1 ≤ a && a ≤ 5 then 0 else if a == 6 then 2 else 4
      have ha_fresh : s.hasVert (.q a) = false := hfresh a (List.mem_cons_self ..)
      have hB' := basicInv_addVert hB (.q a) ca
      have hf' := addVert_fields s (.q a) ca
      have hrest_fresh : ∀ i ∈ rest, (s.addVert (.q a) ca).hasVert (.q i) = false := by
        intro i hi
        cases hv : (s.addVert (.q a) ca).hasVert (.q i)
        · rfl
        · exfalso
          rcases (hasVert_addVert s _ ca _).mp hv with heq | hold
          · injection heq with hia; exact hnd.1 (hia ▸ hi)
          · rw [hfresh i (List.mem_cons_of_mem a hi)] at hold; cases hold
      have hih := ih (s.addVert (.q a) ca) hB' hrest_fresh hnd.2
      simp only [List.foldl_cons]
      refine ⟨hih.1, ?_, ?_, ?_, ?_⟩
      · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
          hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro u; rw [hih.2.2.1, hasVert_addVert]; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hu) | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨i, Or.inr hi, rfl⟩
        · rintro (hu | ⟨i, rfl | hi, rfl⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨i, hi, rfl⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · rw [hih.2.2.2.2 (.q i) ((hasVert_addVert ..).mpr (Or.inl rfl))
              (fun j hj hja => by injection hja with h'; exact hnd.1 (h' ▸ hj))]
          exact (getExt_addVert hB.ext_nodup hB.ext_keys (.q i) ca (.q i) ((hasVert_addVert ..).mpr (Or.inl rfl))).trans
            (by rw [ite_eq_left rfl, ite_eq_right (by rw [ha_fresh]; simp)])
        · exact hih.2.2.2.1 i hi'
      · intro u hus hu
        have hu' : (s.addVert (.q a) ca).hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hus)
        rw [hih.2.2.2.2 u hu' (fun i hi => hu i (List.mem_cons_of_mem a hi))]
        exact (getExt_addVert hB.ext_nodup hB.ext_keys (.q a) ca u hu').trans
          (by rw [ite_eq_right (hu a (List.mem_cons_self ..))])
  -- Instantiate `sA1`, `sA2`, `sA`:
  have hA1 := hfold_p (List.range 8) sA0 hBA0
    (fun i hi => by
      have hi8 := List.mem_range.mp hi
      cases hv : sA0.hasVert (.p (Int.ofNat i))
      · rfl
      · exfalso; rcases (hasVert_addVert _ _ _ _).mp hv with heq | hold
        · injection heq with hk; change (i : Int) = -1 at hk; omega
        · simp [initSt0, StripState.hasVert] at hold) List.nodup_range
  have hBA2 : BasicInv sA2 := basicInv_addVert hA1.1 (.p 8) 4
  have hA2_hv : ∀ u, sA2.hasVert u = true ↔ ∃ k : Int, -1 ≤ k ∧ k ≤ 8 ∧ u = .p k := by
    intro u; rw [hasVert_addVert, hA1.2.2.1, hasVert_addVert]
    simp only [initSt0, StripState.hasVert, List.elem_nil, Bool.false_eq_true, or_false, List.mem_range]
    constructor
    · rintro (hu8 | hum1 | ⟨i, hi, hui⟩)
      · exact ⟨8, by omega, by omega, hu8⟩
      · exact ⟨-1, by omega, by omega, hum1⟩
      · exact ⟨(i : Int), by omega, by omega, hui⟩
    · rintro ⟨k, hk1, hk2, rfl⟩
      by_cases h8 : k = 8
      · exact Or.inl (by subst h8; rfl)
      · by_cases hm1 : k = -1
        · exact Or.inr (Or.inl (by subst hm1; rfl))
        · refine Or.inr (Or.inr ⟨k.toNat, by omega, ?_⟩)
          congr 1; change k = (k.toNat : Int); omega
  have hA := hfold_q (List.range 8) sA2 hBA2
    (fun i _ => by
      cases hv : sA2.hasVert (.q i)
      · rfl
      · exfalso; obtain ⟨k, _, _, heq⟩ := (hA2_hv (.q i)).mp hv; cases heq) List.nodup_range
  have hA_hv : ∀ u, sA.hasVert u = true ↔
      (∃ k : Int, -1 ≤ k ∧ k ≤ 8 ∧ u = .p k) ∨ (∃ j : Nat, j ≤ 7 ∧ u = .q j) := by
    intro u; rw [hA.2.2.1, hA2_hv]; simp only [List.mem_range]; constructor
    · rintro (hp | ⟨i, hi, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (hp | ⟨j, hj, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨j, by omega, rfl⟩
  have hA_meta : sA.h = h ∧ sA.z = z ∧ sA.flatRun = fr ∧ sA.srAdj = (bucketSpec b).2.1 ∧
      sA.eL = (bucketSpec b).2.2.1 ∧ sA.eR = (bucketSpec b).2.2.2.1 ∧
      sA.rigidSub = (bucketSpec b).2.2.2.2 ∧
      sA.hasY1 = false ∧ sA.hasWstar = false ∧ sA.hasX1 = false ∧ sA.hasY1nt = false ∧
      sA.sel = [] ∧ sA.edges = [] ∧ sA.v2c = [] := by
    have hf2 := addVert_fields sA1 (.p 8) 4
    exact ⟨hA.2.1.1.trans (hf2.1.trans (hA1.2.1.1.trans hA0_meta.1)),
      hA.2.1.2.1.trans (hf2.2.1.trans (hA1.2.1.2.1.trans hA0_meta.2.1)),
      hA.2.1.2.2.1.trans (hf2.2.2.1.trans (hA1.2.1.2.2.1.trans hA0_meta.2.2.1)),
      hA.2.1.2.2.2.1.trans (hf2.2.2.2.1.trans (hA1.2.1.2.2.2.1.trans hA0_meta.2.2.2.1)),
      hA.2.1.2.2.2.2.1.trans (hf2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.1.trans hA0_meta.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.2.2.2))⟩
  have hA_ext : sA.getExt (.p (-1)) = 2 ∧ (∀ i : Nat, i ≤ 7 → sA.getExt (.p (Int.ofNat i)) = 0) ∧
      sA.getExt (.q 0) = 4 ∧ (∀ i : Nat, 1 ≤ i → i ≤ 5 → sA.getExt (.q i) = 0) ∧ sA.getExt (.q 6) = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hA.2.2.2.2 (.p (-1)) ((hA2_hv _).mpr ⟨-1, by omega, by omega, rfl⟩) (fun _ _ h => nomatch h),
          getExt_addVert hA1.1.ext_nodup hA1.1.ext_keys (.p 8) 4 (.p (-1)) ((hA2_hv _).mpr ⟨-1, by omega, by omega, rfl⟩),
          ite_eq_right (by decide),
          hA1.2.2.2.2 (.p (-1)) ((hasVert_addVert ..).mpr (Or.inl rfl)) (fun i _ h => by injection h with h'; change (-1 : Int) = (i : Int) at h'; omega)]
      simp [sA0, initSt0, StripState.addVert, StripState.hasVert, StripState.getExt, vid_beq_self]
    · intro i hi
      rw [hA.2.2.2.2 (.p (Int.ofNat i)) ((hA2_hv _).mpr ⟨(i : Int), by omega, by omega, rfl⟩) (fun _ _ h => nomatch h),
          getExt_addVert hA1.1.ext_nodup hA1.1.ext_keys (.p 8) 4 (.p (Int.ofNat i)) ((hA2_hv _).mpr ⟨(i : Int), by omega, by omega, rfl⟩),
          ite_eq_right (by intro h; injection h with h'; change (i : Int) = 8 at h'; omega),
          hA1.2.2.2.1 i (List.mem_range.mpr (by omega))]
    · rw [hA.2.2.2.1 0 (List.mem_range.mpr (by omega))]; rfl
    · intro i h1 h5; rw [hA.2.2.2.1 i (List.mem_range.mpr (by omega))]; simp [h1, h5]
    · rw [hA.2.2.2.1 6 (List.mem_range.mpr (by omega))]; rfl
  have hA_B : BasicInv sA := hA.1
  clear hA hA2_hv hBA2 hA1 hA0_meta hBA0 hB0
  clear_value sA0 sA1 sA2 sA
  -- Step B: `sB` = after base `p-p`, `p-q`, `q-q` edges (does NOT touch `verts`, `ext`, `sel`, `v2c`!)
  set sB0 := (sA.addEdge (VId.p (-1)) (VId.p 0)).addEdge (VId.p (-1)) (VId.q 0)
  set sB1 := (List.range 8).foldl (fun s i =>
    let pi := VId.p (Int.ofNat i)
    let pip1 := VId.p (Int.ofNat (i + 1))
    let qi := VId.q i
    ((s.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) sB0
  set sB := (List.range 7).foldl (fun s k =>
    let i := k + 1
    if z0 z i then s.addEdge (VId.q (i - 1)) (VId.q i) else s) sB1
  -- Edge predicate for `sB`:
  let EdgeOkB (u v : VId) : Prop :=
    ((∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
      canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
     ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) ∧
    (∀ i, u = .t i → False) ∧ (∀ i, v = .t i → False)
  have hEdgeOkB_symm : ∀ u v, EdgeOkB u v → EdgeOkB v u := fun u v ⟨h1, h2, h3⟩ =>
    ⟨h1.elim (fun ⟨x, y, hx, hy, hd⟩ => Or.inl ⟨y, x, hy, hx, by rw [dist_comm]; exact hd⟩)
      (fun h => Or.inr h.symm), h3, h2⟩
  have hB0_inv : BasicInv sB0 ∧
      (sB0.h = sA.h ∧ sB0.z = sA.z ∧ sB0.flatRun = sA.flatRun ∧ sB0.srAdj = sA.srAdj ∧
       sB0.eL = sA.eL ∧ sB0.eR = sA.eR ∧ sB0.rigidSub = sA.rigidSub ∧
       sB0.hasY1 = sA.hasY1 ∧ sB0.hasWstar = sA.hasWstar ∧ sB0.hasX1 = sA.hasX1 ∧ sB0.hasY1nt = sA.hasY1nt ∧
       sB0.verts = sA.verts ∧ sB0.sel = sA.sel ∧ sB0.ext = sA.ext ∧ sB0.v2c = sA.v2c) ∧
      (sB0.hasEdge (.p (-1)) (.p 0) = true ∧ sB0.hasEdge (.p (-1)) (.q 0) = true) ∧
      (∀ u v, sB0.hasEdge u v = true → EdgeOkB u v) := by
    have hp_m1 : sA.hasVert (.p (-1)) = true := (hA_hv _).mpr (Or.inl ⟨-1, by omega, by omega, rfl⟩)
    have hp_0  : sA.hasVert (.p 0) = true := (hA_hv _).mpr (Or.inl ⟨0, by omega, by omega, rfl⟩)
    have hq_0  : sA.hasVert (.q 0) = true := (hA_hv _).mpr (Or.inr ⟨0, by omega, rfl⟩)
    have h1 := addEdge_fields sA (.p (-1)) (.p 0)
    have h2 := addEdge_fields (sA.addEdge (.p (-1)) (.p 0)) (.p (-1)) (.q 0)
    have hBi1 := basicInv_addEdge hA_B hp_m1 hp_0
    have hBi2 := basicInv_addEdge hBi1 (by simp [StripState.hasVert, h1.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp_m1)
      (by simp [StripState.hasVert, h1.2.2.2.2.2.2.2.2.2.2.2.1]; exact hq_0)
    refine ⟨hBi2, ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
    · constructor
      · rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left; exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hasEdge_addEdge]; left; exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    · intro u v huv
      rw [hasEdge_addEdge] at huv
      rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv1
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
      · rw [hasEdge_addEdge] at huv1
        rcases huv1 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv0
        · exact ⟨Or.inl ⟨B.pPt (-1), B.pPt 0, by simp [canonicalEmb], by simp [canonicalEmb], pPt_neg1_p0_dist B.A⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · exact ⟨Or.inl ⟨B.pPt 0, B.pPt (-1), by simp [canonicalEmb], by simp [canonicalEmb], by rw [dist_comm]; exact pPt_neg1_p0_dist B.A⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · simp [StripState.hasEdge, hA_meta.2.2.2.2.2.2.2.2.2.2.2.2.1] at huv0
  -- Fold over `List.range 8` for triangle edges `(p_i, p_{i+1}, q_i)`
  have hfold_tri : ∀ (l : List Nat) (s : StripState),
      (∀ i ∈ l, i ≤ 7) → BasicInv s →
      (∀ u, s.hasVert u = true ↔ sA.hasVert u = true) →
      (∀ u v, s.hasEdge u v = true → EdgeOkB u v) →
      let r := l.foldl (fun a i =>
        let pi := VId.p (Int.ofNat i); let pip1 := VId.p (Int.ofNat (i + 1)); let qi := VId.q i
        ((a.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.sel = s.sel ∧ r.ext = s.ext ∧ r.v2c = s.v2c) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ i ∈ l, r.hasEdge (.p (i : Int)) (.p ((i + 1 : Nat) : Int)) = true ∧
        r.hasEdge (.p (i : Int)) (.q i) = true ∧ r.hasEdge (.p ((i + 1 : Nat) : Int)) (.q i) = true) ∧
      (∀ u v, r.hasEdge u v = true → EdgeOkB u v) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ hE
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ h => h, by simp, hE⟩
    | cons a rest ih =>
      intro s hl hB hvs hE
      have ha7 : a ≤ 7 := hl a (List.mem_cons_self ..)
      have hpa : s.hasVert (.p (a : Int)) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inl ⟨a, by omega, by omega, rfl⟩))
      have hpap1 : s.hasVert (.p ((a + 1 : Nat) : Int)) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inl ⟨((a + 1 : Nat) : Int), by omega, by omega, rfl⟩))
      have hqa : s.hasVert (.q a) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inr ⟨a, ha7, rfl⟩))
      set s' := ((s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).addEdge (.p (a : Int)) (.q a)).addEdge (.p ((a + 1 : Nat) : Int)) (.q a)
      have hf1 := addEdge_fields s (.p (a : Int)) (.p ((a + 1 : Nat) : Int))
      have hf2 := addEdge_fields (s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))) (.p (a : Int)) (.q a)
      have hf3 := addEdge_fields ((s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).addEdge (.p (a : Int)) (.q a)) (.p ((a + 1 : Nat) : Int)) (.q a)
      have hvs1 : ∀ u, (s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).hasVert u = true ↔ s.hasVert u = true :=
        fun u => by simp only [StripState.hasVert, hf1.2.2.2.2.2.2.2.2.2.2.2.1]
      have hvs2 : ∀ u, ((s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).addEdge (.p (a : Int)) (.q a)).hasVert u = true ↔ s.hasVert u = true :=
        fun u => by simp only [StripState.hasVert, hf2.2.2.2.2.2.2.2.2.2.2.2.1, hf1.2.2.2.2.2.2.2.2.2.2.2.1]
      have hB' : BasicInv s' :=
        basicInv_addEdge (basicInv_addEdge (basicInv_addEdge hB hpa hpap1) ((hvs1 _).mpr hpa) ((hvs1 _).mpr hqa))
          ((hvs2 _).mpr hpap1) ((hvs2 _).mpr hqa)
      have hvs' : ∀ u, s'.hasVert u = true ↔ sA.hasVert u = true := fun u => by
        rw [← hvs u]; simp only [StripState.hasVert, s', hf3.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.2.1, hf1.2.2.2.2.2.2.2.2.2.2.2.1]
      have hE' : ∀ u v, s'.hasEdge u v = true → EdgeOkB u v := by
        intro u v huv
        dsimp only [s'] at huv
        rw [hasEdge_addEdge] at huv
        rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv2
        · exact ⟨Or.inl ⟨B.pPt ((a + 1 : Nat) : Int), B.qPt a,
            by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).2⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.pPt ((a + 1 : Nat) : Int), B.qPt a,
            by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).2⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · rw [hasEdge_addEdge] at huv2
          rcases huv2 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv1
          · exact ⟨Or.inl ⟨B.pPt (a : Int), B.qPt a,
              by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.pPt (a : Int), B.qPt a,
              by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · rw [hasEdge_addEdge] at huv1
            rcases huv1 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv0
            · exact ⟨Or.inl ⟨B.pPt (a : Int), B.pPt ((a + 1 : Nat) : Int),
                by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, pPt_edge_dist B.A ha7⟩,
                fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
            · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.pPt (a : Int), B.pPt ((a + 1 : Nat) : Int),
                by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, pPt_edge_dist B.A ha7⟩,
                fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
            · exact hE u v huv0
      have hih := ih s' (fun i hi => hl i (List.mem_cons_of_mem a hi)) hB' hvs' hE'
      simp only [List.foldl_cons]
      have hmono : ∀ u v, s.hasEdge u v = true → s'.hasEdge u v = true := fun u v h => by
        dsimp only [s']; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right; exact h
      refine ⟨hih.1, ?_, fun u v h => hih.2.2.1 u v (hmono u v h), ?_, hih.2.2.2.2⟩
      · exact ⟨hih.2.1.1.trans (hf3.1.trans (hf2.1.trans hf1.1)),
          hih.2.1.2.1.trans (hf3.2.1.trans (hf2.2.1.trans hf1.2.1)),
          hih.2.1.2.2.1.trans (hf3.2.2.1.trans (hf2.2.2.1.trans hf1.2.2.1)),
          hih.2.1.2.2.2.1.trans (hf3.2.2.2.1.trans (hf2.2.2.2.1.trans hf1.2.2.2.1)),
          hih.2.1.2.2.2.2.1.trans (hf3.2.2.2.2.1.trans (hf2.2.2.2.2.1.trans hf1.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2))⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · refine ⟨hih.2.2.1 _ _ ?_, hih.2.2.1 _ _ ?_, hih.2.2.1 _ _ ?_⟩
          · dsimp only [s']; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left
            exact ⟨fun he => (by injection he with h'; omega), Or.inl ⟨rfl, rfl⟩⟩
          · dsimp only [s']; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left
            exact ⟨fun he => VId.noConfusion he, Or.inl ⟨rfl, rfl⟩⟩
          · dsimp only [s']; rw [hasEdge_addEdge]; left
            exact ⟨fun he => VId.noConfusion he, Or.inl ⟨rfl, rfl⟩⟩
        · exact hih.2.2.2.1 i hi'
  -- Fold over `List.range 7` for `q_{i-1} - q_i` edges
  have hfold_qq : ∀ (l : List Nat) (s : StripState),
      (∀ k ∈ l, k ≤ 6) → BasicInv s →
      (∀ u, s.hasVert u = true ↔ sA.hasVert u = true) →
      (∀ u v, s.hasEdge u v = true → EdgeOkB u v) →
      let r := l.foldl (fun a k => let i := k + 1; if z0 z i then a.addEdge (VId.q (i - 1)) (VId.q i) else a) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.sel = s.sel ∧ r.ext = s.ext ∧ r.v2c = s.v2c) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ k ∈ l, z0 z (k + 1) = true → r.hasEdge (.q k) (.q (k + 1)) = true) ∧
      (∀ u v, r.hasEdge u v = true → EdgeOkB u v) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ hE
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ h => h, by simp, hE⟩
    | cons a rest ih =>
      intro s hl hB hvs hE
      have ha6 : a ≤ 6 := hl a (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      by_cases hza : z0 z (a + 1) = true
      · rw [ite_eq_left hza]
        have hq1 : s.hasVert (.q a) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inr ⟨a, by omega, rfl⟩))
        have hq2 : s.hasVert (.q (a + 1)) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inr ⟨a + 1, by omega, rfl⟩))
        have hf := addEdge_fields s (.q a) (.q (a + 1))
        have hB' := basicInv_addEdge hB hq1 hq2
        have hvs' : ∀ u, (s.addEdge (.q a) (.q (a + 1))).hasVert u = true ↔ sA.hasVert u = true :=
          fun u => by rw [← hvs u]; simp only [StripState.hasVert, hf.2.2.2.2.2.2.2.2.2.2.2.1]
        have hτ0 : B.tau1 (a + 1) = 0 := (B.z0_iff (a + 1) (by omega) (by omega)).mp (hz ▸ hza)
        have hd1 : dist (B.qPt a) (B.qPt (a + 1)) = 1 := by
          have := (dist_q_prev_eq_one_iff B.A (i := a + 1) (by omega) (by omega)).mpr hτ0
          simpa using this
        have hE' : ∀ u v, (s.addEdge (.q a) (.q (a + 1))).hasEdge u v = true → EdgeOkB u v := by
          intro u v huv; rw [hasEdge_addEdge] at huv
          rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
          · exact ⟨Or.inl ⟨B.qPt a, B.qPt (a + 1), by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, hd1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.qPt a, B.qPt (a + 1), by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, hd1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · exact hE u v h0
        have hih := ih _ (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB' hvs' hE'
        refine ⟨hih.1, ?_, fun u v h => hih.2.2.1 u v ((hasEdge_addEdge ..).mpr (Or.inr h)), ?_, hih.2.2.2.2⟩
        · exact ⟨hih.2.1.1.trans hf.1, hih.2.1.2.1.trans hf.2.1, hih.2.1.2.2.1.trans hf.2.2.1,
            hih.2.1.2.2.2.1.trans hf.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.1.trans hf.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · intro k hk hzk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact hih.2.2.1 _ _ ((hasEdge_addEdge ..).mpr (Or.inl ⟨by intro he; injection he with h'; omega, Or.inl ⟨rfl, rfl⟩⟩))
          · exact hih.2.2.2.1 k hk' hzk
      · rw [ite_eq_right hza]
        have hih := ih s (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB hvs hE
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, hih.2.2.2.2⟩
        intro k hk hzk; rcases List.mem_cons.mp hk with rfl | hk'
        · exact (hza hzk).elim
        · exact hih.2.2.2.1 k hk' hzk
  have hB1 := hfold_tri (List.range 8) sB0 (fun i hi => by have := List.mem_range.mp hi; omega)
    hB0_inv.1 (fun u => by simp only [StripState.hasVert, hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.1]) hB0_inv.2.2.2
  have hB := hfold_qq (List.range 7) sB1 (fun k hk => by have := List.mem_range.mp hk; omega)
    hB1.1 (fun u => by dsimp only [sB1]; simp only [StripState.hasVert, hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.1, hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.1]) hB1.2.2.2.2
  -- Step C: fold over `List.range 5` for `rName h (k+1), sName h (k+1)`
  have hfold_rs : ∀ (l : List Nat) (s : StripState),
      (∀ k ∈ l, k ≤ 4) → BasicInv s →
      (∀ i, 1 ≤ i → i ≤ 5 → s.hasVert (.q i) = true) →
      (∀ u, s.hasVert u = true → BaseValidVId h u) →
      (∀ i, 1 ≤ i → i ≤ 5 → s.hasVert (.r i) = true → s.getExt (.r i) = 5) →
      (∀ i, 1 ≤ i → i ≤ 5 → s.hasVert (.s i) = true → s.getExt (.s i) = 5) →
      (∀ u v, s.hasEdge u v = true →
        (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
          canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
        ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) →
      (∀ u i, s.hasEdge u (.t i) = true → isRS u = false) →
      let r := l.foldl (fun a k =>
        let i := k + 1; let rn := rName h i; let sn := sName h i
        (((a.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.sel = s.sel ∧ r.v2c = s.v2c) ∧
      (∀ u, r.hasVert u = true ↔ s.hasVert u = true ∨ ∃ k ∈ l, u = rName h (k + 1) ∨ u = sName h (k + 1)) ∧
      (∀ u, s.hasVert u = true → isPQ u = true → r.getExt u = s.getExt u) ∧
      (∀ i, 1 ≤ i → i ≤ 5 → r.hasVert (.r i) = true → r.getExt (.r i) = 5) ∧
      (∀ i, 1 ≤ i → i ≤ 5 → r.hasVert (.s i) = true → r.getExt (.s i) = 5) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ k ∈ l, r.hasEdge (.q (k + 1)) (rName h (k + 1)) = true ∧ r.hasEdge (.q (k + 1)) (sName h (k + 1)) = true) ∧
      (∀ u v, r.hasEdge u v = true →
        (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
          canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
        ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) ∧
      (∀ u i, r.hasEdge u (.t i) = true → isRS u = false) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ _ hr5 hs5 hE hnt
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp, fun _ _ _ => rfl, hr5, hs5, fun _ _ h => h, by simp, hE, hnt⟩
    | cons a rest ih =>
      intro s hl hB hq hv hr5 hs5 hE hnt
      have ha4 : a ≤ 4 := hl a (List.mem_cons_self ..)
      set i := a + 1
      set rn := rName h i
      set sn := sName h i
      have hrn_notPQ : isPQ rn = false := by
        dsimp only [rn, rName]; split_ifs <;> rfl
      have hsn_notPQ : isPQ sn = false := by
        dsimp only [sn, sName]; split_ifs <;> rfl
      have hrn_ne_q : VId.q i ≠ rn := by intro heq; rw [← heq] at hrn_notPQ; cases hrn_notPQ
      have hsn_ne_q : VId.q i ≠ sn := by intro heq; rw [← heq] at hsn_notPQ; cases hsn_notPQ
      set s1 := s.addVert rn 5
      set s2 := s1.addVert sn 5
      set s3 := s2.addEdge (.q i) rn
      set s4 := s3.addEdge (.q i) sn
      have hB1 := basicInv_addVert hB rn 5
      have hB2 := basicInv_addVert hB1 sn 5
      have hf1 := addVert_fields s rn 5
      have hf2 := addVert_fields s1 sn 5
      have hf3 := addEdge_fields s2 (.q i) rn
      have hf4 := addEdge_fields s3 (.q i) sn
      have hq2 : s2.hasVert (.q i) = true := (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inr (hq i (by omega) (by omega)))))
      have hrn2 : s2.hasVert rn = true := (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inl rfl)))
      have hsn2 : s2.hasVert sn = true := (hasVert_addVert ..).mpr (Or.inl rfl)
      have hB3 : BasicInv s3 := basicInv_addEdge hB2 hq2 hrn2
      have hB4 : BasicInv s4 := basicInv_addEdge hB3
        (by dsimp only [s3]; simp only [StripState.hasVert, hf3.2.2.2.2.2.2.2.2.2.2.2.1]; exact hq2)
        (by dsimp only [s3]; simp only [StripState.hasVert, hf3.2.2.2.2.2.2.2.2.2.2.2.1]; exact hsn2)
      have hv4 : ∀ u, s4.hasVert u = true ↔ s.hasVert u = true ∨ u = rn ∨ u = sn := by
        intro u
        have hveq : s4.verts = s2.verts := hf4.2.2.2.2.2.2.2.2.2.2.2.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.1
        have h1' : s4.hasVert u = s2.hasVert u := by simp only [StripState.hasVert, hveq]
        rw [h1']; dsimp only [s2, s1]
        rw [hasVert_addVert, hasVert_addVert]
        constructor
        · rintro (rfl | rfl | hs); exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hs
        · rintro (hs | rfl | rfl); exact Or.inr (Or.inr hs); exact Or.inr (Or.inl rfl); exact Or.inl rfl
      have hext4 : ∀ u, s4.getExt u = s2.getExt u := fun u => by
        have hex : s4.ext = s2.ext := hf4.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [StripState.getExt, hex]
      have hext_r1 : ∀ j, 1 ≤ j → j ≤ 5 → s1.hasVert (.r j) = true → s1.getExt (.r j) = 5 := by
        intro j h1 j5 hj; rw [getExt_addVert hB.ext_nodup hB.ext_keys rn 5 (.r j) hj]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hr5 j h1 j5 hhv]; rfl
        · rfl
        · exact hr5 j h1 j5 (by rcases (hasVert_addVert ..).mp hj with h' | h'; exact (heq h').elim; exact h')
      have hext_s1 : ∀ j, 1 ≤ j → j ≤ 5 → s1.hasVert (.s j) = true → s1.getExt (.s j) = 5 := by
        intro j h1 j5 hj; rw [getExt_addVert hB.ext_nodup hB.ext_keys rn 5 (.s j) hj]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hs5 j h1 j5 hhv]; rfl
        · rfl
        · exact hs5 j h1 j5 (by rcases (hasVert_addVert ..).mp hj with h' | h'; exact (heq h').elim; exact h')
      have hext_r4 : ∀ j, 1 ≤ j → j ≤ 5 → s4.hasVert (.r j) = true → s4.getExt (.r j) = 5 := by
        intro j h1 j5 hj
        have hj2 : s2.hasVert (.r j) = true := by
          rcases (hv4 (.r j)).mp hj with hs | hr | hs'
          · exact (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inr hs)))
          · rw [hr]; exact hrn2
          · rw [hs']; exact hsn2
        rw [hext4, getExt_addVert hB1.ext_nodup hB1.ext_keys sn 5 (.r j) hj2]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hext_r1 j h1 j5 hhv]; rfl
        · rfl
        · exact hext_r1 j h1 j5 (by rcases (hasVert_addVert ..).mp hj2 with h' | h'; exact (heq h').elim; exact h')
      have hext_s4 : ∀ j, 1 ≤ j → j ≤ 5 → s4.hasVert (.s j) = true → s4.getExt (.s j) = 5 := by
        intro j h1 j5 hj
        have hj2 : s2.hasVert (.s j) = true := by
          rcases (hv4 (.s j)).mp hj with hs | hr | hs'
          · exact (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inr hs)))
          · rw [hr]; exact hrn2
          · rw [hs']; exact hsn2
        rw [hext4, getExt_addVert hB1.ext_nodup hB1.ext_keys sn 5 (.s j) hj2]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hext_s1 j h1 j5 hhv]; rfl
        · rfl
        · exact hext_s1 j h1 j5 (by rcases (hasVert_addVert ..).mp hj2 with h' | h'; exact (heq h').elim; exact h')
      have hs2_edges : s2.edges = s.edges := hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hE4 : ∀ u v, s4.hasEdge u v = true →
          (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
            canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
          ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0)) := by
        intro u v huv; dsimp only [s4, s3] at huv
        rw [hasEdge_addEdge, hasEdge_addEdge] at huv
        rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
        · exact Or.inl ⟨B.qPt i, B.sPt i, by simp [canonicalEmb]; omega,
            by rw [show sn = sName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_sName B fr _ (by omega) (by omega),
            B.sPt_dist (by omega) (by omega)⟩
        · exact Or.inl ⟨B.sPt i, B.qPt i,
            by rw [show sn = sName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_sName B fr _ (by omega) (by omega),
            by simp [canonicalEmb]; omega, by rw [dist_comm]; exact B.sPt_dist (by omega) (by omega)⟩
        · exact Or.inl ⟨B.qPt i, B.rPt i, by simp [canonicalEmb]; omega,
            by rw [show rn = rName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_rName B fr _ (by omega) (by omega),
            B.rPt_dist (by omega) (by omega)⟩
        · exact Or.inl ⟨B.rPt i, B.qPt i,
            by rw [show rn = rName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_rName B fr _ (by omega) (by omega),
            by simp [canonicalEmb]; omega, by rw [dist_comm]; exact B.rPt_dist (by omega) (by omega)⟩
        · have h0' : s.hasEdge u v = true := by simpa only [StripState.hasEdge, hs2_edges] using h0
          exact hE u v h0'
      have hnt4 : ∀ u j, s4.hasEdge u (.t j) = true → isRS u = false := by
        intro u j huv; dsimp only [s4, s3] at huv
        rw [hasEdge_addEdge, hasEdge_addEdge] at huv
        rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨_, hqt⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, hqt⟩⟩ | h0
        · rfl
        · cases hqt
        · rfl
        · cases hqt
        · have h0' : s.hasEdge u (.t j) = true := by simpa only [StripState.hasEdge, hs2_edges] using h0
          exact hnt u j h0'
      have hih := ih s4 (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB4
        (fun j h1 j5 => (hv4 (.q j)).mpr (Or.inl (hq j h1 j5)))
        (fun u hu => by
          rcases (hv4 u).mp hu with hs | rfl | rfl
          · exact hv u hs
          · exact rName_valid h (by omega) (by omega)
          · exact sName_valid h (by omega) (by omega))
        hext_r4 hext_s4 hE4 hnt4
      simp only [List.foldl_cons]
      have hmono : ∀ u v, s.hasEdge u v = true → s4.hasEdge u v = true := fun u v he => by
        dsimp only [s4, s3]; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right
        simpa only [StripState.hasEdge, hs2_edges] using he
      refine ⟨hih.1, ?_, ?_, ?_, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
        fun u v he => hih.2.2.2.2.2.2.1 u v (hmono u v he), ?_, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
      · exact ⟨hih.2.1.1.trans (hf4.1.trans (hf3.1.trans (hf2.1.trans hf1.1))),
          hih.2.1.2.1.trans (hf4.2.1.trans (hf3.2.1.trans (hf2.2.1.trans hf1.2.1))),
          hih.2.1.2.2.1.trans (hf4.2.2.1.trans (hf3.2.2.1.trans (hf2.2.2.1.trans hf1.2.2.1))),
          hih.2.1.2.2.2.1.trans (hf4.2.2.2.1.trans (hf3.2.2.2.1.trans (hf2.2.2.2.1.trans hf1.2.2.2.1))),
          hih.2.1.2.2.2.2.1.trans (hf4.2.2.2.2.1.trans (hf3.2.2.2.2.1.trans (hf2.2.2.2.2.1.trans hf1.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2)))⟩
      · intro u; rw [hih.2.2.1, hv4]; simp only [List.mem_cons]
        constructor
        · rintro ((hs | rfl | rfl) | ⟨k, hk, hku⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨a, Or.inl rfl, Or.inl rfl⟩
          · exact Or.inr ⟨a, Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr ⟨k, Or.inr hk, hku⟩
        · rintro (hs | ⟨k, rfl | hk, hku⟩)
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr hku)
          · exact Or.inr ⟨k, hk, hku⟩
      · intro u hus huPQ
        have hu1 : s1.hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hus)
        have hu2 : s2.hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hu1)
        have hu4 : s4.hasVert u = true := (hv4 u).mpr (Or.inl hus)
        rw [hih.2.2.2.1 u hu4 huPQ, hext4, getExt_addVert hB1.ext_nodup hB1.ext_keys sn 5 u hu2,
            ite_eq_right (fun heq => by rw [heq, hsn_notPQ] at huPQ; cases huPQ),
            getExt_addVert hB.ext_nodup hB.ext_keys rn 5 u hu1,
            ite_eq_right (fun heq => by rw [heq, hrn_notPQ] at huPQ; cases huPQ)]
      · intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
        · refine ⟨hih.2.2.2.2.2.2.1 _ _ ?_, hih.2.2.2.2.2.2.1 _ _ ?_⟩
          · dsimp only [s4, s3]; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left; exact ⟨hrn_ne_q, Or.inl ⟨rfl, rfl⟩⟩
          · dsimp only [s4, s3]; rw [hasEdge_addEdge]; left; exact ⟨hsn_ne_q, Or.inl ⟨rfl, rfl⟩⟩
        · exact hih.2.2.2.2.2.2.2.1 k hk'
  have hB_verts : sB.verts = sA.verts :=
    hB.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.1)
  have hB_ext : sB.ext = sA.ext :=
    hB.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hB_hv : ∀ u, sB.hasVert u = true ↔ sA.hasVert u = true := fun u => by simp only [StripState.hasVert, hB_verts]
  have hB_B : BasicInv sB := hB.1
  have hB_E : ∀ u v, sB.hasEdge u v = true → EdgeOkB u v := hB.2.2.2.2
  have hB_meta : sB.h = sA.h ∧ sB.z = sA.z ∧ sB.flatRun = sA.flatRun ∧ sB.srAdj = sA.srAdj ∧
      sB.eL = sA.eL ∧ sB.eR = sA.eR ∧ sB.rigidSub = sA.rigidSub ∧
      sB.hasY1 = sA.hasY1 ∧ sB.hasWstar = sA.hasWstar ∧ sB.hasX1 = sA.hasX1 ∧ sB.hasY1nt = sA.hasY1nt ∧
      sB.sel = sA.sel ∧ sB.v2c = sA.v2c :=
    ⟨hB.2.1.1.trans (hB1.2.1.1.trans hB0_inv.2.1.1),
     hB.2.1.2.1.trans (hB1.2.1.2.1.trans hB0_inv.2.1.2.1),
     hB.2.1.2.2.1.trans (hB1.2.1.2.2.1.trans hB0_inv.2.1.2.2.1),
     hB.2.1.2.2.2.1.trans (hB1.2.1.2.2.2.1.trans hB0_inv.2.1.2.2.2.1),
     hB.2.1.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
  have hB_edges : sB.hasEdge (.p (-1)) (.p 0) = true ∧ sB.hasEdge (.p (-1)) (.q 0) = true ∧
      (∀ i : Nat, i ≤ 7 → sB.hasEdge (.p (Int.ofNat i)) (.p (Int.ofNat (i + 1))) = true ∧
        sB.hasEdge (.p (Int.ofNat i)) (.q i) = true ∧ sB.hasEdge (.p (Int.ofNat (i + 1))) (.q i) = true) ∧
      (∀ i : Nat, 1 ≤ i → i ≤ 7 → z0 z i = true → sB.hasEdge (.q (i - 1)) (.q i) = true) :=
    ⟨hB.2.2.1 _ _ (hB1.2.2.1 _ _ hB0_inv.2.2.1.1),
     hB.2.2.1 _ _ (hB1.2.2.1 _ _ hB0_inv.2.2.1.2),
     fun i hi => let ht := hB1.2.2.2.1 i (List.mem_range.mpr (by omega))
       ⟨hB.2.2.1 _ _ ht.1, hB.2.2.1 _ _ ht.2.1, hB.2.2.1 _ _ ht.2.2⟩,
     fun i h1 h7 hzi => by
       have hq := hB.2.2.2.1 (i - 1) (List.mem_range.mpr (by omega)) (by rw [show i - 1 + 1 = i by omega]; exact hzi)
       rwa [show i - 1 + 1 = i by omega] at hq⟩
  clear hB hB1 hB0_inv
  clear_value sB0 sB1 sB
  have hC := hfold_rs (List.range 5) sB (fun k hk => by have := List.mem_range.mp hk; omega) hB_B
    (fun i h1 h5 => (hB_hv _).mpr ((hA_hv _).mpr (Or.inr ⟨i, by omega, rfl⟩)))
    (fun u hu => by
      rcases (hA_hv u).mp ((hB_hv u).mp hu) with ⟨k, h1, h2, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨h1, h2⟩
      · exact hj)
    (fun i _ _ hi => by rcases (hA_hv _).mp ((hB_hv _).mp hi) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h')
    (fun i _ _ hi => by rcases (hA_hv _).mp ((hB_hv _).mp hi) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h')
    (fun u v huv => (hB_E u v huv).1)
    (fun u i huv => False.elim ((hB_E u (.t i) huv).2.2 i rfl))
  -- Combine all assertions for `initSt1`!
  refine ⟨hC.1, ?_, ?_, ?_, ?_, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨hC.2.1.1.trans (hB_meta.1.trans hA_meta.1),
      hC.2.1.2.1.trans (hB_meta.2.1.trans hA_meta.2.1),
      hC.2.1.2.2.1.trans (hB_meta.2.2.1.trans hA_meta.2.2.1),
      hC.2.1.2.2.2.1.trans (hB_meta.2.2.2.1.trans hA_meta.2.2.2.1),
      hC.2.1.2.2.2.2.1.trans (hB_meta.2.2.2.2.1.trans hA_meta.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.2.2.2.trans (hB_meta.2.2.2.2.2.2.2.2.2.2.2.2.trans hA_meta.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
  · intro u; rw [hC.2.2.1, hB_hv, hA_hv]; simp only [List.mem_range]
    constructor
    · rintro ((⟨k, h1, h2, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl | rfl⟩)
      · exact ⟨h1, h2⟩
      · exact hj
      · exact rName_valid h (by omega) (by omega)
      · exact sName_valid h (by omega) (by omega)
    · intro hvalid
      cases u with
      | p k => exact Or.inl (Or.inl ⟨k, hvalid.1, hvalid.2, rfl⟩)
      | q j => exact Or.inl (Or.inr ⟨j, hvalid, rfl⟩)
      | t i =>
        rcases (isTDef_iff h i).mp hvalid with ⟨h1, h4, hnb⟩
        refine Or.inr ⟨i - 1, by omega, Or.inr ?_⟩
        rw [show i - 1 + 1 = i by omega]; simp [sName, show i ≠ 5 by omega, hnb]
      | r i =>
        rcases hvalid with ⟨h1, h5, rfl | hbrk⟩
        · exact Or.inr ⟨0, by omega, Or.inl (by simp [rName])⟩
        · refine Or.inr ⟨i - 1, by omega, Or.inl ?_⟩
          rw [show i - 1 + 1 = i by omega]
          by_cases hi1 : i = 1
          · subst hi1; simp [rName]
          · simp [rName, hi1, hbrk]
      | s i =>
        rcases hvalid with ⟨h1, h5, rfl | hbrk⟩
        · exact Or.inr ⟨4, by omega, Or.inr (by simp [sName])⟩
        · refine Or.inr ⟨i - 1, by omega, Or.inr ?_⟩
          rw [show i - 1 + 1 = i by omega]
          by_cases hi5 : i = 5
          · subst hi5; simp [sName]
          · simp [sName, hi5, hbrk]
      | lat _ _ => cases hvalid
      | d2 _ => cases hvalid
  · have hget_PQ : ∀ u, sA.hasVert u = true → isPQ u = true →
        ((List.range 5).foldl (fun a k =>
          let i := k + 1; let rn := rName h i; let sn := sName h i
          (((a.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) sB).getExt u = sA.getExt u := by
      intro u hus hu; rw [hC.2.2.2.1 u ((hB_hv u).mpr hus) hu]; simp [StripState.getExt, hB_ext]
    refine ⟨?_, ?_, ?_, ?_, ?_, hC.2.2.2.2.1, hC.2.2.2.2.2.1⟩
    · rw [hget_PQ (.p (-1)) ((hA_hv _).mpr (Or.inl ⟨-1, by omega, by omega, rfl⟩)) rfl, hA_ext.1]
    · intro i hi; rw [hget_PQ (.p (Int.ofNat i)) ((hA_hv _).mpr (Or.inl ⟨(i : Int), by omega, by omega, rfl⟩)) rfl, hA_ext.2.1 i hi]
    · rw [hget_PQ (.q 0) ((hA_hv _).mpr (Or.inr ⟨0, by omega, rfl⟩)) rfl, hA_ext.2.2.1]
    · intro i h1 h5; rw [hget_PQ (.q i) ((hA_hv _).mpr (Or.inr ⟨i, by omega, rfl⟩)) rfl, hA_ext.2.2.2.1 i h1 h5]
    · rw [hget_PQ (.q 6) ((hA_hv _).mpr (Or.inr ⟨6, by omega, rfl⟩)) rfl, hA_ext.2.2.2.2]
  · refine ⟨hC.2.2.2.2.2.2.1 _ _ hB_edges.1,
      hC.2.2.2.2.2.2.1 _ _ hB_edges.2.1,
      fun i hi =>
        let ht := hB_edges.2.2.1 i hi
        ⟨hC.2.2.2.2.2.2.1 _ _ ht.1, hC.2.2.2.2.2.2.1 _ _ ht.2.1, hC.2.2.2.2.2.2.1 _ _ ht.2.2⟩,
      fun i h1 h7 hzi => hC.2.2.2.2.2.2.1 _ _ (hB_edges.2.2.2 i h1 h7 hzi),
      fun i h1 h5 => by
        have hrs := hC.2.2.2.2.2.2.2.1 (i - 1) (List.mem_range.mpr (by omega))
        rw [show i - 1 + 1 = i by omega] at hrs; exact hrs⟩

/-- Helper: `initSt2` preserves `BasicInv`, `verts`, `sel`, `v2c`, adds the `t_i` edges & sets `ext(t_i) = 2`. -/
private lemma initSt2_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask) :
    let s2 := initSt2 b z fr
    let s1 := initSt1 b z fr
    let h := (bucketSpec b).1
    BasicInv s2 ∧
    (s2.h = h ∧ s2.z = z ∧ s2.flatRun = fr ∧ s2.srAdj = (bucketSpec b).2.1 ∧
     s2.eL = (bucketSpec b).2.2.1 ∧ s2.eR = (bucketSpec b).2.2.2.1 ∧
     s2.rigidSub = (bucketSpec b).2.2.2.2 ∧
     s2.hasY1 = false ∧ s2.hasWstar = false ∧ s2.hasX1 = false ∧ s2.hasY1nt = false ∧
     s2.verts = s1.verts ∧ s2.sel = [] ∧ s2.v2c = []) ∧
    (∀ u, isT u = false → s2.getExt u = s1.getExt u) ∧
    (∀ i, isTDef h i = true → s2.getExt (.t i) = 2) ∧
    (∀ u v, s1.hasEdge u v = true → s2.hasEdge u v = true) ∧
    (∀ i, isTDef h i = true →
      (isTDef h (i - 1) = true → z0 z i = true → z0 z (i + 1) = true → s2.hasEdge (.t (i - 1)) (.t i) = true) ∧
      (isTDef h (i - 1) = false → s2.hasEdge (rName h i) (.t i) = true) ∧
      (isTDef h (i + 1) = true → z0 z (i + 1) = true → z0 z (i + 2) = true → s2.hasEdge (.t i) (.t (i + 1)) = true) ∧
      (isTDef h (i + 1) = false → s2.hasEdge (.t i) (sName h (i + 1)) = true)) ∧
    (∀ u v, s2.hasEdge u v = true →
      (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
        canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
      SpeculativeEdge B s2 (defaultD2 B) u v) ∧
    (∀ u i, s2.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) := by
  have h1 := initSt1_props fr hb hz
  dsimp only [initSt2, initSt2Step]
  set s1 := initSt1 b z fr
  clear_value s1
  set h := (bucketSpec b).1
  have hh_eq : h = B.hOpt := hb.hh.symm
  let EdgeOk2 (u v : VId) : Prop :=
    (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
      canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
    ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0)) ∨
    (∃ i, v = .t i ∧ isTDef h i = true ∧
      (canonicalEmb B fr (defaultD2 B) u = some (B.rPt i) ∨ canonicalEmb B fr (defaultD2 B) u = some (B.sPt (i + 1)))) ∨
    (∃ i, u = .t i ∧ isTDef h i = true ∧
      (canonicalEmb B fr (defaultD2 B) v = some (B.rPt i) ∨ canonicalEmb B fr (defaultD2 B) v = some (B.sPt (i + 1))))
  have hfold : ∀ (l : List Nat) (s : StripState),
      (∀ k ∈ l, k ≤ 3) → BasicInv s →
      (∀ u, s.hasVert u = true ↔ BaseValidVId h u) →
      (∀ u v, s.hasEdge u v = true → EdgeOk2 u v) →
      (∀ u i, s.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) →
      let r := l.foldl (fun s k =>
        let i := k + 1
        if !isTDef h i then s
        else
          let ti := VId.t i
          let s :=
            if isTDef h (i - 1) then
              if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) ti else s
            else s.addEdge (rName h i) ti
          let s :=
            if isTDef h (i + 1) then
              if z0 z (i + 1) && z0 z (i + 2) then s.addEdge ti (VId.t (i + 1)) else s
            else s.addEdge ti (sName h (i + 1))
          s.setExt ti 2) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.sel = s.sel ∧ r.v2c = s.v2c) ∧
      (∀ u, isT u = false → r.getExt u = s.getExt u) ∧
      (∀ j, s.getExt (.t j) = 2 → r.getExt (.t j) = 2) ∧
      (∀ k ∈ l, isTDef h (k + 1) = true → r.getExt (.t (k + 1)) = 2) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ k ∈ l, isTDef h (k + 1) = true →
        let i := k + 1
        (isTDef h (i - 1) = true → z0 z i = true → z0 z (i + 1) = true → r.hasEdge (.t (i - 1)) (.t i) = true) ∧
        (isTDef h (i - 1) = false → r.hasEdge (rName h i) (.t i) = true) ∧
        (isTDef h (i + 1) = true → z0 z (i + 1) = true → z0 z (i + 2) = true → r.hasEdge (.t i) (.t (i + 1)) = true) ∧
        (isTDef h (i + 1) = false → r.hasEdge (.t i) (sName h (i + 1)) = true)) ∧
      (∀ u v, r.hasEdge u v = true → EdgeOk2 u v) ∧
      (∀ u i, r.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ hE hrs
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ => rfl, fun _ h => h, by simp, fun _ _ h => h, by simp, hE, hrs⟩
    | cons a rest ih =>
      intro s hl hB hvs hE hrs
      have ha3 : a ≤ 3 := hl a (List.mem_cons_self ..)
      set i := a + 1
      simp only [List.foldl_cons]
      by_cases htd : isTDef h i = true
      · rw [ite_eq_right (by dsimp only [i] at htd; simp [htd])]
        have hti_v : s.hasVert (.t i) = true := (hvs _).mpr htd
        -- Step 1 (`sa`): left edge to `.t i`
        set sa := if isTDef h (i - 1) then
            if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) (VId.t i) else s
          else s.addEdge (rName h i) (VId.t i)
        have hsa_B : BasicInv sa ∧
            (sa.h = s.h ∧ sa.z = s.z ∧ sa.flatRun = s.flatRun ∧ sa.srAdj = s.srAdj ∧
             sa.eL = s.eL ∧ sa.eR = s.eR ∧ sa.rigidSub = s.rigidSub ∧
             sa.hasY1 = s.hasY1 ∧ sa.hasWstar = s.hasWstar ∧ sa.hasX1 = s.hasX1 ∧ sa.hasY1nt = s.hasY1nt ∧
             sa.verts = s.verts ∧ sa.sel = s.sel ∧ sa.ext = s.ext ∧ sa.v2c = s.v2c) ∧
            (∀ u v, s.hasEdge u v = true → sa.hasEdge u v = true) ∧
            (isTDef h (i - 1) = true → z0 z i = true → z0 z (i + 1) = true → sa.hasEdge (.t (i - 1)) (.t i) = true) ∧
            (isTDef h (i - 1) = false → sa.hasEdge (rName h i) (.t i) = true) ∧
            (∀ u v, sa.hasEdge u v = true → EdgeOk2 u v) ∧
            (∀ u j, sa.hasEdge u (.t j) = true → isRS u = true → u = .r j ∨ u = .s (j + 1)) := by
          dsimp only [sa]
          by_cases htm : isTDef h (i - 1) = true
          · rw [ite_eq_left htm]
            by_cases hzz : (z0 z i && z0 z (i + 1)) = true
            · rw [ite_eq_left hzz]
              have hzz' := Bool.and_eq_true _ _ |>.mp hzz
              have htm_v : s.hasVert (.t (i - 1)) = true := (hvs _).mpr htm
              have hτi : B.tau1 i = 0 := (B.z0_iff i (by omega) (by omega)).mp (hz ▸ hzz'.1)
              have hτip1 : B.tau1 (i + 1) = 0 := (B.z0_iff (i + 1) (by omega) (by omega)).mp (hz ▸ hzz'.2)
              have hd1 : dist (B.tPt (i - 1)) (B.tPt i) = 1 := by
                have := (dist_t_succ_eq_one_iff B.A (i := i - 1) (by omega)).mpr ⟨by rw [show i - 1 + 1 = i by omega]; exact hτi, by rw [show i - 1 + 2 = i + 1 by omega]; exact hτip1⟩
                rw [show i - 1 + 1 = i by omega] at this; exact this
              refine ⟨basicInv_addEdge hB htm_v hti_v, addEdge_fields s _ _,
                fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
                fun _ _ _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨by intro he; injection he with h'; omega, Or.inl ⟨rfl, rfl⟩⟩),
                fun hf => (by cases htm.symm.trans hf), ?_, ?_⟩
              · intro u v huv; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
                · exact Or.inl ⟨B.tPt (i - 1), B.tPt i, by simp [canonicalEmb, ← hh_eq, htm], by simp [canonicalEmb, ← hh_eq, htd], hd1⟩
                · exact Or.inl ⟨B.tPt i, B.tPt (i - 1), by simp [canonicalEmb, ← hh_eq, htd], by simp [canonicalEmb, ← hh_eq, htm], by rw [dist_comm]; exact hd1⟩
                · exact hE u v h0
              · intro u j huv huRS; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | h0
                · simp [isRS] at huRS
                · simp [isRS] at huRS
                · exact hrs u j h0 huRS
            · rw [ite_eq_right hzz]
              refine ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                fun _ _ he => he, fun _ h1 h2 => (hzz (by simp [h1, h2])).elim,
                fun hf => (by cases htm.symm.trans hf), hE, hrs⟩
          · rw [ite_eq_right htm]
            have htm_f : isTDef h (i - 1) = false := by cases hc : isTDef h (i - 1); rfl; exact (htm hc).elim
            have hrn_eq : rName h i = .r i := by
              unfold rName; by_cases hi1 : i = 1
              · rw [hi1]; simp
              · rw [ite_eq_right (by simp [hi1])]
                have hbrk : h = some (i - 1) := by
                  by_contra hnb; exact htm ((isTDef_iff h (i - 1)).mpr ⟨by omega, by omega, hnb⟩)
                simp [hbrk]
            have hrn_v : s.hasVert (rName h i) = true := (hvs _).mpr (rName_valid h (by omega) (by omega))
            refine ⟨basicInv_addEdge hB hrn_v hti_v, addEdge_fields s _ _,
              fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
              fun ht => (htm ht).elim,
              fun _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨fun he => VId.noConfusion (hrn_eq ▸ he), Or.inl ⟨rfl, rfl⟩⟩), ?_, ?_⟩
            · intro u v huv; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
              · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, htd, Or.inl (by rw [hh_eq]; exact canonicalEmb_rName B fr _ (by omega) (by omega))⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨i, rfl, htd, Or.inl (by rw [hh_eq]; exact canonicalEmb_rName B fr _ (by omega) (by omega))⟩))
              · exact hE u v h0
            · intro u j huv huRS; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | h0
              · injection heq with hj; subst hj; exact Or.inl hrn_eq
              · simp [isRS] at huRS
              · exact hrs u j h0 huRS
        -- Step 2 (`sb`): right edge from `.t i`
        set sb := if isTDef h (i + 1) then
            if z0 z (i + 1) && z0 z (i + 2) then sa.addEdge (VId.t i) (VId.t (i + 1)) else sa
          else sa.addEdge (VId.t i) (sName h (i + 1))
        have hsa_vs : ∀ u, sa.hasVert u = true ↔ BaseValidVId h u := fun u => by
          rw [← hvs u]; simp [StripState.hasVert, hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
        have hsb_B : BasicInv sb ∧
            (sb.h = sa.h ∧ sb.z = sa.z ∧ sb.flatRun = sa.flatRun ∧ sb.srAdj = sa.srAdj ∧
             sb.eL = sa.eL ∧ sb.eR = sa.eR ∧ sb.rigidSub = sa.rigidSub ∧
             sb.hasY1 = sa.hasY1 ∧ sb.hasWstar = sa.hasWstar ∧ sb.hasX1 = sa.hasX1 ∧ sb.hasY1nt = sa.hasY1nt ∧
             sb.verts = sa.verts ∧ sb.sel = sa.sel ∧ sb.ext = sa.ext ∧ sb.v2c = sa.v2c) ∧
            (∀ u v, sa.hasEdge u v = true → sb.hasEdge u v = true) ∧
            (isTDef h (i + 1) = true → z0 z (i + 1) = true → z0 z (i + 2) = true → sb.hasEdge (.t i) (.t (i + 1)) = true) ∧
            (isTDef h (i + 1) = false → sb.hasEdge (.t i) (sName h (i + 1)) = true) ∧
            (∀ u v, sb.hasEdge u v = true → EdgeOk2 u v) ∧
            (∀ u j, sb.hasEdge u (.t j) = true → isRS u = true → u = .r j ∨ u = .s (j + 1)) := by
          dsimp only [sb]
          by_cases htp : isTDef h (i + 1) = true
          · rw [ite_eq_left htp]
            by_cases hzz : (z0 z (i + 1) && z0 z (i + 2)) = true
            · rw [ite_eq_left hzz]
              have hzz' := Bool.and_eq_true _ _ |>.mp hzz
              have htp_v : sa.hasVert (.t (i + 1)) = true := (hsa_vs _).mpr htp
              have hτ1 : B.tau1 (i + 1) = 0 := (B.z0_iff (i + 1) (by omega) (by omega)).mp (hz ▸ hzz'.1)
              have hτ2 : B.tau1 (i + 2) = 0 := (B.z0_iff (i + 2) (by omega) (by omega)).mp (hz ▸ hzz'.2)
              have hd1 : dist (B.tPt i) (B.tPt (i + 1)) = 1 :=
                (dist_t_succ_eq_one_iff B.A (i := i) (by omega)).mpr ⟨hτ1, hτ2⟩
              refine ⟨basicInv_addEdge hsa_B.1 ((hsa_vs _).mpr htd) htp_v, addEdge_fields sa _ _,
                fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
                fun _ _ _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨by intro he; injection he with h'; omega, Or.inl ⟨rfl, rfl⟩⟩),
                fun hf => (by cases htp.symm.trans hf), ?_, ?_⟩
              · intro u v huv; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
                · exact Or.inl ⟨B.tPt i, B.tPt (i + 1), by simp [canonicalEmb, ← hh_eq, htd], by simp [canonicalEmb, ← hh_eq, htp], hd1⟩
                · exact Or.inl ⟨B.tPt (i + 1), B.tPt i, by simp [canonicalEmb, ← hh_eq, htp], by simp [canonicalEmb, ← hh_eq, htd], by rw [dist_comm]; exact hd1⟩
                · exact hsa_B.2.2.2.2.2.1 u v h0
              · intro u j huv huRS; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | h0
                · simp [isRS] at huRS
                · simp [isRS] at huRS
                · exact hsa_B.2.2.2.2.2.2 u j h0 huRS
            · rw [ite_eq_right hzz]
              refine ⟨hsa_B.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                fun _ _ he => he, fun _ h1 h2 => (hzz (by simp [h1, h2])).elim,
                fun hf => (by cases htp.symm.trans hf), hsa_B.2.2.2.2.2.1, hsa_B.2.2.2.2.2.2⟩
          · rw [ite_eq_right htp]
            have hsn_eq : sName h (i + 1) = .s (i + 1) := by
              unfold sName; by_cases hi4 : i = 4
              · rw [hi4]; simp
              · rw [ite_eq_right (by simp; omega)]
                have hbrk : h = some (i + 1) := by
                  by_contra hnb; exact htp ((isTDef_iff h (i + 1)).mpr ⟨by omega, by omega, hnb⟩)
                simp [hbrk]
            have hsn_v : sa.hasVert (sName h (i + 1)) = true := (hsa_vs _).mpr (sName_valid h (by omega) (by omega))
            refine ⟨basicInv_addEdge hsa_B.1 ((hsa_vs _).mpr htd) hsn_v, addEdge_fields sa _ _,
              fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
              fun ht => (htp ht).elim,
              fun _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨fun he => VId.noConfusion (hsn_eq ▸ he.symm), Or.inl ⟨rfl, rfl⟩⟩), ?_, ?_⟩
            · intro u v huv; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
              · exact Or.inr (Or.inr (Or.inr ⟨i, rfl, htd, Or.inr (by rw [hh_eq]; exact canonicalEmb_sName B fr _ (by omega) (by omega))⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, htd, Or.inr (by rw [hh_eq]; exact canonicalEmb_sName B fr _ (by omega) (by omega))⟩))
              · exact hsa_B.2.2.2.2.2.1 u v h0
            · intro u j huv huRS; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, heq⟩⟩ | h0
              · simp [isRS] at huRS
              · injection heq with hj; subst hj; exact Or.inr hsn_eq
              · exact hsa_B.2.2.2.2.2.2 u j h0 huRS
        -- Step 3 (`sc`): `sb.setExt (.t i) 2`
        set sc := sb.setExt (.t i) 2
        have hsc_B := basicInv_setExt hsb_B.1 (.t i) 2
        have hsb_vs : ∀ u, sb.hasVert u = true ↔ BaseValidVId h u := fun u => by
          rw [← hsa_vs u]; simp [StripState.hasVert, hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
        have hsc_vs : ∀ u, sc.hasVert u = true ↔ BaseValidVId h u := fun u => by
          simpa [sc, StripState.setExt, StripState.hasVert] using hsb_vs u
        have hih := ih sc (fun k hk => hl k (List.mem_cons_of_mem a hk)) hsc_B hsc_vs
          (fun u v huv => hsb_B.2.2.2.2.2.1 u v (by simpa [sc, StripState.setExt, StripState.hasEdge] using huv))
          (fun u j huv => hsb_B.2.2.2.2.2.2 u j (by simpa [sc, StripState.setExt, StripState.hasEdge] using huv))
        rcases hih with ⟨hih_B, hih_m, hih_nonT, hih_keepT, hih_t2, hih_mono, hih_tedges, hih_E, hih_rs⟩
        have hmono : ∀ u v, s.hasEdge u v = true → sc.hasEdge u v = true := fun u v he =>
          hsb_B.2.2.1 u v (hsa_B.2.2.1 u v he)
        have hsb_ext : sb.ext = s.ext :=
          hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsc_ti : sc.getExt (.t i) = 2 := by
          rw [getExt_setExt hsb_B.1.ext_nodup hsb_B.1.ext_keys (.t i) 2 (.t i) ((hsb_vs _).mpr htd),
              ite_eq_left rfl]
        refine ⟨hih_B, ?_, ?_, ?_, ?_, fun u v he => hih_mono u v (hmono u v he), ?_, hih_E, hih_rs⟩
        · exact ⟨hih_m.1.trans (hsb_B.2.1.1.trans hsa_B.2.1.1),
            hih_m.2.1.trans (hsb_B.2.1.2.1.trans hsa_B.2.1.2.1),
            hih_m.2.2.1.trans (hsb_B.2.1.2.2.1.trans hsa_B.2.1.2.2.1),
            hih_m.2.2.2.1.trans (hsb_B.2.1.2.2.2.1.trans hsa_B.2.1.2.2.2.1),
            hih_m.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.1),
            hih_m.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
        · intro u huT
          rw [hih_nonT u huT]
          by_cases huv : sb.hasVert u = true
          · rw [getExt_setExt hsb_B.1.ext_nodup hsb_B.1.ext_keys (.t i) 2 u huv,
                ite_eq_right (fun heq => by rw [heq] at huT; cases huT)]
            simp [StripState.getExt, hsb_ext]
          · have hnot : ∀ p ∈ sb.ext, p.1 ≠ u := fun p hp hpe => huv ((hsb_B.1.ext_keys u).mp ⟨p, hp, hpe⟩)
            have hsc_e : sc.getExt u = 0 := by
              simp only [sc, StripState.getExt, StripState.setExt]
              have : (sb.ext.map (fun p => if p.1 == .t i then (VId.t i, 2) else p)).find? (fun p => p.1 == u) = none := by
                rw [List.find?_eq_none]; intro q hq
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                split_ifs with hp1
                · have hp1' : p.1 = VId.t i := (vid_beq_iff _ _).mp hp1
                  simp [vid_beq_iff, ← hp1', hnot p hp]
                · simp [vid_beq_iff, hnot p hp]
              rw [this]
            have hs_e : s.getExt u = 0 := by
              simp only [StripState.getExt, ← hsb_ext]
              have : sb.ext.find? (fun p => p.1 == u) = none := by
                rw [List.find?_eq_none]; intro p hp; simp [vid_beq_iff, hnot p hp]
              rw [this]
            rw [hsc_e, hs_e]
        · intro j hj
          apply hih_keepT j
          by_cases hji : j = i
          · subst hji; exact hsc_ti
          · by_cases hvj : sb.hasVert (.t j) = true
            · rw [getExt_setExt hsb_B.1.ext_nodup hsb_B.1.ext_keys (.t i) 2 (.t j) hvj,
                  ite_eq_right (fun h => hji (by injection h))]
              simpa [StripState.getExt, hsb_ext] using hj
            · exfalso
              have hnot : ∀ p ∈ sb.ext, p.1 ≠ .t j := fun p hp hpe => hvj ((hsb_B.1.ext_keys (.t j)).mp ⟨p, hp, hpe⟩)
              have : s.getExt (.t j) = 0 := by
                simp only [StripState.getExt, ← hsb_ext]
                have : sb.ext.find? (fun p => p.1 == .t j) = none := by
                  rw [List.find?_eq_none]; intro p hp; simp [vid_beq_iff, hnot p hp]
                rw [this]
              omega
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact hih_keepT i hsc_ti
          · exact hih_t2 k hk' htk
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact ⟨fun h1 h2 h3 => hih_mono _ _ (hsb_B.2.2.1 _ _ (hsa_B.2.2.2.1 h1 h2 h3)),
              fun h1 => hih_mono _ _ (hsb_B.2.2.1 _ _ (hsa_B.2.2.2.2.1 h1)),
              fun h1 h2 h3 => hih_mono _ _ (hsb_B.2.2.2.1 h1 h2 h3),
              fun h1 => hih_mono _ _ (hsb_B.2.2.2.2.1 h1)⟩
          · exact hih_tedges k hk' htk
      · rw [ite_eq_left (by dsimp only [i] at htd; simp [htd])]
        have hih := ih s (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB hvs hE hrs
        rcases hih with ⟨hih_B, hih_m, hih_nonT, hih_keepT, hih_t2, hih_mono, hih_tedges, hih_E, hih_rs⟩
        refine ⟨hih_B, hih_m, hih_nonT, hih_keepT, ?_, hih_mono, ?_, hih_E, hih_rs⟩
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact (htd htk).elim
          · exact hih_t2 k hk' htk
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact (htd htk).elim
          · exact hih_tedges k hk' htk
  rcases h1 with ⟨h1_B, h1_m, h1_vs, _, _, h1_E, h1_rs⟩
  have hres := hfold (List.range 4) s1 (fun k hk => by have := List.mem_range.mp hk; omega)
    h1_B h1_vs
    (fun u v huv => by
      rcases h1_E u v huv with hdist | hpm1
      · exact Or.inl hdist
      · exact Or.inr (Or.inl hpm1))
    (fun u j huv huRS => by have := h1_rs u j huv; rw [huRS] at this; cases this)
  rcases hres with ⟨hB2, hm2, hnonT2, _, ht2, hmono2, htedges2, hE2, hrs2⟩
  refine ⟨hB2, ?_, hnonT2, ?_, hmono2, ?_, ?_, hrs2⟩
  · exact ⟨hm2.1.trans h1_m.1, hm2.2.1.trans h1_m.2.1, hm2.2.2.1.trans h1_m.2.2.1,
      hm2.2.2.2.1.trans h1_m.2.2.2.1, hm2.2.2.2.2.1.trans h1_m.2.2.2.2.1,
      hm2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.1, hm2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1_m.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro i htd
    have hi := (isTDef_iff h i).mp htd
    have := ht2 (i - 1) (List.mem_range.mpr (by omega)) (by rwa [show i - 1 + 1 = i by omega])
    rwa [show i - 1 + 1 = i by omega] at this
  · intro i htd
    have hi := (isTDef_iff h i).mp htd
    have := htedges2 (i - 1) (List.mem_range.mpr (by omega)) (by rwa [show i - 1 + 1 = i by omega])
    rwa [show i - 1 + 1 = i by omega] at this
  · intro u v huv
    have hfr2 := hm2.2.2.1.trans h1_m.2.2.1
    have hh2 := hm2.1.trans h1_m.1
    rcases hE2 u v huv with hdist | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, rfl, htd, hcb⟩ | ⟨i, rfl, htd, hcb⟩
    · exact Or.inl hdist
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨i, rfl, by rw [hh2]; exact htd, by rw [hfr2]; exact hcb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, by rw [hh2]; exact htd, by rw [hfr2]; exact hcb⟩)))

/-- Helper: `initSt3` preserves all fields except `sel`, and selects every non-`isRS`, non-`p 8`, non-`q 7` vertex. -/
private lemma initSt3_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask) :
    let s3 := initSt3 b z fr
    let s2 := initSt2 b z fr
    BasicInv s3 ∧
    (s3.h = s2.h ∧ s3.z = s2.z ∧ s3.flatRun = s2.flatRun ∧ s3.srAdj = s2.srAdj ∧
     s3.eL = s2.eL ∧ s3.eR = s2.eR ∧ s3.rigidSub = s2.rigidSub ∧
     s3.hasY1 = s2.hasY1 ∧ s3.hasWstar = s2.hasWstar ∧ s3.hasX1 = s2.hasX1 ∧ s3.hasY1nt = s2.hasY1nt ∧
     s3.verts = s2.verts ∧ s3.edges = s2.edges ∧ s3.ext = s2.ext ∧ s3.v2c = s2.v2c) ∧
    (∀ u, s3.isSel u = true ↔ s2.hasVert u = true ∧ isRS u = false ∧ u ≠ .p 8 ∧ u ≠ .q 7) := by
  have h2 := initSt2_props fr hb hz
  dsimp only [initSt3, initSt3Step]
  set s2 := initSt2 b z fr
  clear_value s2
  have hfold : ∀ (l : List VId) (s : StripState),
      BasicInv s → (∀ v ∈ l, s.hasVert v = true) →
      let r := l.foldl (fun s v => if isRS v || v == VId.p 8 || v == VId.q 7 then s else s.addSel v) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.edges = s.edges ∧ r.ext = s.ext ∧ r.v2c = s.v2c) ∧
      (∀ u, r.isSel u = true ↔ s.isSel u = true ∨ (u ∈ l ∧ isRS u = false ∧ u ≠ .p 8 ∧ u ≠ .q 7)) := by
    intro l; induction l with
    | nil =>
      intro s hB _
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp⟩
    | cons a rest ih =>
      intro s hB hsub
      simp only [List.foldl_cons]
      by_cases hskip : (isRS a || a == VId.p 8 || a == VId.q 7) = true
      · rw [ite_eq_left hskip]
        have hih := ih s hB (fun v hv => hsub v (List.mem_cons_of_mem a hv))
        refine ⟨hih.1, hih.2.1, fun u => ?_⟩
        rw [hih.2.2 u]; simp only [List.mem_cons]
        constructor
        · rintro (hs | ⟨hr, h1, h2, h3⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨Or.inr hr, h1, h2, h3⟩
        · rintro (hs | ⟨rfl | hr, h1, h2, h3⟩)
          · exact Or.inl hs
          · exfalso
            simp only [Bool.or_eq_true, vid_beq_iff] at hskip
            rcases hskip with (hrs | hp8) | hq7
            · rw [hrs] at h1; cases h1
            · exact h2 hp8
            · exact h3 hq7
          · exact Or.inr ⟨hr, h1, h2, h3⟩
      · rw [ite_eq_right hskip]
        have ha_ok : isRS a = false ∧ a ≠ .p 8 ∧ a ≠ .q 7 := by
          have h1 : isRS a = false := by cases hc : isRS a; rfl; exact (hskip (by simp [hc])).elim
          have h2 : a ≠ .p 8 := fun heq => hskip (by simp [heq, vid_beq_self])
          have h3 : a ≠ .q 7 := fun heq => hskip (by simp [heq, vid_beq_self])
          exact ⟨h1, h2, h3⟩
        have hB' := basicInv_addSel hB (hsub a (List.mem_cons_self ..))
        have hf' := addSel_fields s a
        have hih := ih (s.addSel a) hB' (fun v hv => by
          simpa [StripState.hasVert, hf'.2.2.2.2.2.2.2.2.2.2.2.1] using hsub v (List.mem_cons_of_mem a hv))
        refine ⟨hih.1, ?_, fun u => ?_⟩
        · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
            hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · rw [hih.2.2 u, isSel_addSel]; simp only [List.mem_cons]
          constructor
          · rintro ((rfl | hs) | ⟨hr, h1, h2, h3⟩)
            · exact Or.inr ⟨Or.inl rfl, ha_ok⟩
            · exact Or.inl hs
            · exact Or.inr ⟨Or.inr hr, h1, h2, h3⟩
          · rintro (hs | ⟨rfl | hr, h1, h2, h3⟩)
            · exact Or.inl (Or.inr hs)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hr, h1, h2, h3⟩
  have hres := hfold s2.verts s2 h2.1 (fun v hv => (hasVert_iff s2 v).mpr hv)
  refine ⟨hres.1, hres.2.1, fun u => ?_⟩
  rw [hres.2.2 u]
  have hsel0 : s2.isSel u = false := by simp [StripState.isSel, h2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp [hsel0, hasVert_iff]

/-- Helper: `initSt4` preserves all fields except `v2c`, and registers exact flat-run `(p, q, t)` coords. -/
private lemma initSt4_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask)
    (hfr_bounds : ∀ L R, fr = some (L, R) → L < R ∧ R ≤ 7) :
    let s4 := initSt4 b z fr
    let s3 := initSt3 b z fr
    let h := (bucketSpec b).1
    BasicInv s4 ∧
    (s4.h = s3.h ∧ s4.z = s3.z ∧ s4.flatRun = s3.flatRun ∧ s4.srAdj = s3.srAdj ∧
     s4.eL = s3.eL ∧ s4.eR = s3.eR ∧ s4.rigidSub = s3.rigidSub ∧
     s4.hasY1 = s3.hasY1 ∧ s4.hasWstar = s3.hasWstar ∧ s4.hasX1 = s3.hasX1 ∧ s4.hasY1nt = s3.hasY1nt ∧
     s4.verts = s3.verts ∧ s4.sel = s3.sel ∧ s4.edges = s3.edges ∧ s4.ext = s3.ext) ∧
    (∀ w c, (w, c) ∈ s4.v2c ↔
      ∃ L R, fr = some (L, R) ∧ (
        (∃ k, L ≤ k ∧ k ≤ R + 1 ∧ w = .p (k : Int) ∧ c = ((k : Int) - (L : Int), 0)) ∨
        (∃ j, L ≤ j ∧ j ≤ R ∧ w = .q j ∧ c = ((j : Int) - (L : Int), 1)) ∨
        (∃ i, isTDef h i = true ∧ L ≤ i ∧ i < R ∧ w = .t i ∧ c = ((i : Int) - (L : Int), 2)))) := by
  have h1 := initSt1_props fr hb hz
  have h2 := initSt2_props fr hb hz
  have h3 := initSt3_props fr hb hz
  dsimp only [initSt4, initSt4Step]
  set s3 := initSt3 b z fr
  clear_value s3
  set h := (bucketSpec b).1
  have hs3_vs : ∀ u, s3.hasVert u = true ↔ BaseValidVId h u := fun u => by
    rw [← h1.2.2.1 u]
    simp [StripState.hasVert, h3.2.1.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
  have hs3_v2c : s3.v2c = [] := h3.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases fr with
  | none =>
    refine ⟨h3.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro w c; simp [hs3_v2c]
  | some p =>
    rcases p with ⟨L, R⟩
    have ⟨hLR, hR7⟩ := hfr_bounds L R rfl
    -- Generic `regCoord` fold helper (when every `(f d, g d)` is disjoint from prior `v2c` and injective)
    have hreg_fold : ∀ (f : Nat → VId) (g : Nat → Int × Int) (cond : StripState → Nat → Bool)
        (l : List Nat) (s : StripState),
        BasicInv s →
        (∀ d ∈ l, cond s d = true → s.hasVert (f d) = true) →
        (∀ s' s'', s'.verts = s''.verts → ∀ d, cond s' d = cond s'' d) →
        (∀ d ∈ l, ∀ w c, (w, c) ∈ s.v2c → w ≠ f d ∧ c ≠ g d) →
        (∀ d1 d2, d1 ≠ d2 → f d1 ≠ f d2 ∧ g d1 ≠ g d2) →
        l.Nodup →
        let r := l.foldl (fun a d => if cond a d then a.regCoord (f d) (g d) else a) s
        BasicInv r ∧
        (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
         r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
         r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
         r.verts = s.verts ∧ r.sel = s.sel ∧ r.edges = s.edges ∧ r.ext = s.ext) ∧
        (∀ w c, (w, c) ∈ r.v2c ↔ (w, c) ∈ s.v2c ∨ ∃ d ∈ l, cond s d = true ∧ w = f d ∧ c = g d) := by
      intro f g cond l; induction l with
      | nil =>
        intro s hB _ _ _ _ _
        exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp⟩
      | cons a rest ih =>
        intro s hB hsub hcond hdisj hinj hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons]
        by_cases hc : cond s a = true
        · rw [ite_eq_left hc]
          have hB' := basicInv_regCoord hB (g a) (hsub a (List.mem_cons_self ..) hc)
          have hf' := regCoord_fields s (f a) (g a)
          have hcond_eq : ∀ d, cond (s.regCoord (f a) (g a)) d = cond s d :=
            hcond _ _ hf'.2.2.2.2.2.2.2.2.2.2.2.1
          have hih := ih (s.regCoord (f a) (g a)) hB'
            (fun d hd hcd => by
              rw [hcond_eq] at hcd
              simpa [StripState.hasVert, hf'.2.2.2.2.2.2.2.2.2.2.2.1] using hsub d (List.mem_cons_of_mem a hd) hcd)
            hcond
            (fun d hd w cw hwc => by
              have hda : a ≠ d := fun heq => hnd.1 (heq ▸ hd)
              rcases (mem_v2c_regCoord s (f a) (g a) w cw).mp hwc with ⟨rfl, rfl⟩ | ⟨hm, _, _⟩
              · exact hinj a d hda
              · exact hdisj d (List.mem_cons_of_mem a hd) w cw hm)
            hinj hnd.2
          refine ⟨hih.1, ?_, fun w cw => ?_⟩
          · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
              hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [hih.2.2 w cw, mem_v2c_regCoord]
            simp only [hcond_eq, List.mem_cons]
            constructor
            · rintro ((⟨rfl, rfl⟩ | ⟨hm, _, _⟩) | ⟨d, hd, hcd, rfl, rfl⟩)
              · exact Or.inr ⟨a, Or.inl rfl, hc, rfl, rfl⟩
              · exact Or.inl hm
              · exact Or.inr ⟨d, Or.inr hd, hcd, rfl, rfl⟩
            · rintro (hm | ⟨d, rfl | hd, hcd, rfl, rfl⟩)
              · have hd_ne := hdisj a (List.mem_cons_self ..) w cw hm
                exact Or.inl (Or.inr ⟨hm, hd_ne.1, hd_ne.2⟩)
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr ⟨d, hd, hcd, rfl, rfl⟩
        · rw [ite_eq_right hc]
          have hih := ih s hB (fun d hd => hsub d (List.mem_cons_of_mem a hd)) hcond
            (fun d hd => hdisj d (List.mem_cons_of_mem a hd)) hinj hnd.2
          refine ⟨hih.1, hih.2.1, fun w cw => ?_⟩
          rw [hih.2.2 w cw]; simp only [List.mem_cons]
          constructor
          · rintro (hm | ⟨d, hd, hcd, rfl, rfl⟩)
            · exact Or.inl hm
            · exact Or.inr ⟨d, Or.inr hd, hcd, rfl, rfl⟩
          · rintro (hm | ⟨d, rfl | hd, hcd, rfl, rfl⟩)
            · exact Or.inl hm
            · exact (hc hcd).elim
            · exact Or.inr ⟨d, hd, hcd, rfl, rfl⟩
    -- Loop 1: `.p (L + d)` at `(d, 0)`
    set sP := (List.range (R + 2 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let pk := VId.p (Int.ofNat k)
      if a.hasVert pk then a.regCoord pk (Int.ofNat k - Int.ofNat L, 0) else a) s3
    have hP := hreg_fold (fun d => .p (Int.ofNat (L + d))) (fun d => (Int.ofNat (L + d) - Int.ofNat L, 0))
      (fun a d => a.hasVert (.p (Int.ofNat (L + d)))) (List.range (R + 2 - L)) s3 h3.1
      (fun _ _ h => h) (fun s' s'' hv d => by simp only [StripState.hasVert, hv])
      (fun _ _ _ _ hm => by rw [hs3_v2c] at hm; cases hm)
      (fun d1 d2 hne => ⟨fun h => by injection h with hi; have := Int.ofNat.inj hi; omega,
        fun h => by injection h with hi; change ((L + d1 : Nat) : Int) - (L : Int) = ((L + d2 : Nat) : Int) - (L : Int) at hi; omega⟩)
      List.nodup_range
    have hP_v : sP.verts = s3.verts := hP.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hsP_vs : ∀ u, sP.hasVert u = true ↔ BaseValidVId h u := fun u => by
      rw [← hs3_vs u]; simp only [StripState.hasVert, hP_v]
    have hsP_v2c : ∀ w c, (w, c) ∈ sP.v2c ↔
        ∃ k, L ≤ k ∧ k ≤ R + 1 ∧ w = .p (k : Int) ∧ c = ((k : Int) - (L : Int), 0) := by
      intro w c; rw [hP.2.2 w c]; simp only [hs3_v2c, List.not_mem_nil, false_or, List.mem_range]
      constructor
      · rintro ⟨d, hd, _, rfl, rfl⟩
        exact ⟨L + d, by omega, by omega, rfl, rfl⟩
      · rintro ⟨k, hLk, hkR, rfl, rfl⟩
        refine ⟨k - L, by omega, ?_, ?_, ?_⟩
        · rw [hs3_vs]; simp only [BaseValidVId]; change -1 ≤ ((L + (k - L) : Nat) : Int) ∧ ((L + (k - L) : Nat) : Int) ≤ 8; omega
        · congr 1; change (k : Int) = ((L + (k - L) : Nat) : Int); omega
        · congr 1; change (k : Int) - (L : Int) = ((L + (k - L) : Nat) : Int) - (L : Int); omega
    -- Loop 2: `.q (L + d)` at `(d, 1)`
    set sQ := (List.range (R + 1 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let qk := VId.q k
      if a.hasVert qk then a.regCoord qk (Int.ofNat k - Int.ofNat L, 1) else a) sP
    have hQ := hreg_fold (fun d => .q (L + d)) (fun d => (Int.ofNat (L + d) - Int.ofNat L, 1))
      (fun a d => a.hasVert (.q (L + d))) (List.range (R + 1 - L)) sP hP.1
      (fun _ _ h => h) (fun s' s'' hv d => by simp only [StripState.hasVert, hv])
      (fun d _ w c hm => by
        obtain ⟨k, _, _, rfl, rfl⟩ := (hsP_v2c w c).mp hm
        exact ⟨fun h => VId.noConfusion h, fun h => by injection h with _ h2; cases h2⟩)
      (fun d1 d2 hne => ⟨fun h => by injection h with hi; omega,
        fun h => by injection h with hi; change ((L + d1 : Nat) : Int) - (L : Int) = ((L + d2 : Nat) : Int) - (L : Int) at hi; omega⟩)
      List.nodup_range
    have hQ_v : sQ.verts = sP.verts := hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hsQ_vs : ∀ u, sQ.hasVert u = true ↔ BaseValidVId h u := fun u => by
      rw [← hsP_vs u]; simp only [StripState.hasVert, hQ_v]
    have hsQ_v2c : ∀ w c, (w, c) ∈ sQ.v2c ↔
        (∃ k, L ≤ k ∧ k ≤ R + 1 ∧ w = .p (k : Int) ∧ c = ((k : Int) - (L : Int), 0)) ∨
        (∃ j, L ≤ j ∧ j ≤ R ∧ w = .q j ∧ c = ((j : Int) - (L : Int), 1)) := by
      intro w c; rw [hQ.2.2 w c, hsP_v2c]; simp only [List.mem_range]
      constructor
      · rintro (hp | ⟨d, hd, _, rfl, rfl⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨L + d, by omega, by omega, rfl, rfl⟩
      · rintro (hp | ⟨j, hLj, hjR, rfl, rfl⟩)
        · exact Or.inl hp
        · refine Or.inr ⟨j - L, by omega, ?_, ?_, ?_⟩
          · rw [hsP_vs]; simp only [BaseValidVId]; omega
          · congr 1; omega
          · congr 1; change (j : Int) - (L : Int) = ((L + (j - L) : Nat) : Int) - (L : Int); omega
    -- Loop 3: `.t (L + d)` at `(d, 2)` when `isTDef h (L + d)`
    have hT := hreg_fold (fun d => .t (L + d)) (fun d => (Int.ofNat (L + d) - Int.ofNat L, 2))
      (fun _ d => isTDef h (L + d)) (List.range (R - L)) sQ hQ.1
      (fun d _ htd => (hsQ_vs _).mpr htd) (fun _ _ _ _ => rfl)
      (fun d _ w c hm => by
        rcases (hsQ_v2c w c).mp hm with ⟨k, _, _, rfl, rfl⟩ | ⟨j, _, _, rfl, rfl⟩
        · exact ⟨fun h => VId.noConfusion h, fun h => by injection h with _ h2; cases h2⟩
        · exact ⟨fun h => VId.noConfusion h, fun h => by injection h with _ h2; cases h2⟩)
      (fun d1 d2 hne => ⟨fun h => by injection h with hi; omega,
        fun h => by injection h with hi; change ((L + d1 : Nat) : Int) - (L : Int) = ((L + d2 : Nat) : Int) - (L : Int) at hi; omega⟩)
      List.nodup_range
    refine ⟨hT.1, ?_, fun w c => ?_⟩
    · exact ⟨hT.2.1.1.trans (hQ.2.1.1.trans hP.2.1.1),
        hT.2.1.2.1.trans (hQ.2.1.2.1.trans hP.2.1.2.1),
        hT.2.1.2.2.1.trans (hQ.2.1.2.2.1.trans hP.2.1.2.2.1),
        hT.2.1.2.2.2.1.trans (hQ.2.1.2.2.2.1.trans hP.2.1.2.2.2.1),
        hT.2.1.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.1.trans hP.2.1.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
    · rw [hT.2.2 w c, hsQ_v2c]; simp only [Option.some.injEq, Prod.mk.injEq, List.mem_range]
      constructor
      · rintro ((hp | hq) | ⟨d, hd, htd, rfl, rfl⟩)
        · exact ⟨L, R, ⟨rfl, rfl⟩, Or.inl hp⟩
        · exact ⟨L, R, ⟨rfl, rfl⟩, Or.inr (Or.inl hq)⟩
        · exact ⟨L, R, ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨L + d, htd, by omega, by omega, rfl, rfl⟩)⟩
      · rintro ⟨L', R', ⟨rfl, rfl⟩, hp | hq | ⟨i, htd, hLi, hiR, rfl, rfl⟩⟩
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr hq)
        · refine Or.inr ⟨i - L, by omega, ?_, ?_, ?_⟩
          · rwa [show L + (i - L) = i by omega]
          · congr 1; omega
          · congr 1; change (i : Int) - (L : Int) = ((L + (i - L) : Nat) : Int) - (L : Int); omega

/-- Helper: `initSt5` satisfies `GeoInv B b (defaultD2 B)`. -/
private lemma initSt5_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} {fr : Option (Nat × Nat)}
    (hb : BucketHyp B b) (hz : z = B.zMask)
    (hvalid : isValidHZ (bucketSpec b).1 z = true)
    (hfr_ok : ∀ L R, fr = some (L, R) → L < R ∧ R ≤ 7 ∧ ∀ d, d < R - L → z0 z (L + 1 + d) = true)
    (hrigid : (bucketSpec b).2.2.2.2 ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ fr = some (3, R)) :
    GeoInv B b (defaultD2 B) (initSt5 b z fr) := by
  classical
  have h1 := initSt1_props fr hb hz
  have h2 := initSt2_props fr hb hz
  have h3 := initSt3_props fr hb hz
  have h4 := initSt4_props fr hb hz (fun L R hf => ⟨(hfr_ok L R hf).1, (hfr_ok L R hf).2.1⟩)
  set s1 := initSt1 b z fr
  set s2 := initSt2 b z fr
  set s3 := initSt3 b z fr
  set s4 := initSt4 b z fr
  set s5 := initSt5 b z fr
  set h := (bucketSpec b).1
  set srAdj := (bucketSpec b).2.1
  set eL := (bucketSpec b).2.2.1
  set eR := (bucketSpec b).2.2.2.1
  set rigidSub := (bucketSpec b).2.2.2.2
  have hs5_eq_step : s5 = initSt5Step h srAdj eL eR fr s4 := rfl
  clear_value s1 s2 s3 s4 s5
  have hh_eq : h = B.hOpt := hb.hh.symm
  -- Pull `s4` metadata, `verts`, `sel`, `edges`, `ext`, `v2c` cleanly
  have hs4_m : s4.h = h ∧ s4.z = z ∧ s4.flatRun = fr ∧ s4.srAdj = srAdj ∧
      s4.eL = eL ∧ s4.eR = eR ∧ s4.rigidSub = rigidSub ∧
      s4.hasY1 = false ∧ s4.hasWstar = false ∧ s4.hasX1 = false ∧ s4.hasY1nt = false :=
    ⟨h4.2.1.1.trans (h3.2.1.1.trans h2.2.1.1),
     h4.2.1.2.1.trans (h3.2.1.2.1.trans h2.2.1.2.1),
     h4.2.1.2.2.1.trans (h3.2.1.2.2.1.trans h2.2.1.2.2.1),
     h4.2.1.2.2.2.1.trans (h3.2.1.2.2.2.1.trans h2.2.1.2.2.2.1),
     h4.2.1.2.2.2.2.1.trans (h3.2.1.2.2.2.2.1.trans h2.2.1.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.2.2.1)⟩
  have hs4_verts : s4.verts = s1.verts :=
    h4.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)
  have hs4_edges : s4.edges = s2.edges :=
    h4.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h3.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs4_ext : s4.ext = s2.ext :=
    h4.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h3.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs4_vs : ∀ u, s4.hasVert u = true ↔ BaseValidVId h u := fun u => by
    rw [← h1.2.2.1 u]; simp [StripState.hasVert, hs4_verts]
  have hs4_sel : ∀ u, s4.isSel u = true ↔ BaseValidVId h u ∧ isRS u = false ∧ u ≠ .p 8 ∧ u ≠ .q 7 := fun u => by
    have hs3s := h3.2.2 u
    have : s4.isSel u = s3.isSel u := by simp [StripState.isSel, h4.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [this, hs3s, ← h1.2.2.1 u]; simp [StripState.hasVert, h2.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
  have hs4_he : ∀ u v, s4.hasEdge u v = s2.hasEdge u v := fun u v => by simp [StripState.hasEdge, hs4_edges]
  have hs4_ge : ∀ u, s4.getExt u = s2.getExt u := fun u => by simp [StripState.getExt, hs4_ext]
  -- Flat run soundness (depends only on `fr`)
  have hfr_sound : ∀ L R, fr = some (L, R) → IsFlatRun B L R := by
    intro L R hfr
    have ⟨hLR, hR7, hz_all⟩ := hfr_ok L R hfr
    refine ⟨hLR, hR7, fun j hLj hjR => ?_⟩
    have hzj := hz_all (j - (L + 1)) (by omega)
    rw [show L + 1 + (j - (L + 1)) = j by omega] at hzj
    exact (B.z0_iff j (by omega) (by omega)).mp (hz ▸ hzj)
  -- `rigidSub ≠ .none` forces `h = some 2, srAdj = some true, eL = some true, eR = some true`
  have hrigid_spec : rigidSub ≠ .none →
      h = some 2 ∧ srAdj = some true ∧ eL = some true ∧ eR = some true := by
    cases b <;> simp [h, srAdj, eL, eR, rigidSub, bucketSpec]
  -- Helper: lift `SpeculativeEdge` from `s2` (`s2.v2c = []`) to any state with matching `h` and `flatRun`
  have hspec_s2 : ∀ (st' : StripState), st'.h = h → st'.flatRun = fr →
      ∀ u v, SpeculativeEdge B s2 (defaultD2 B) u v → SpeculativeEdge B st' (defaultD2 B) u v := by
    intro st' hh' hfr' u v hsp
    have hs2_v2c : s2.v2c = [] := h2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnone : ∀ a, s2.getCoord a = none := fun a => by simp [StripState.getCoord, hs2_v2c]
    have lift : ∀ (a b : VId),
        ((a = .p (-1) ∧ b = .q 0) ∨
         (∃ i, b = .t i ∧ isTDef s2.h i = true ∧ (canonicalEmb B s2.flatRun (defaultD2 B) a = some (B.rPt i) ∨ canonicalEmb B s2.flatRun (defaultD2 B) a = some (B.sPt (i + 1)))) ∨
         (∃ L R cw k, s2.flatRun = some (L, R) ∧ isLat a = true ∧ s2.getCoord a = some cw ∧ b = .q k ∧
           ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
            (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1))) ∨
         (a = .d2 1 ∧ b = .t 1) ∨
         (a = .d2 3 ∧ b = .lat (-1) 3)) →
        ((a = .p (-1) ∧ b = .q 0) ∨
         (∃ i, b = .t i ∧ isTDef st'.h i = true ∧ (canonicalEmb B st'.flatRun (defaultD2 B) a = some (B.rPt i) ∨ canonicalEmb B st'.flatRun (defaultD2 B) a = some (B.sPt (i + 1)))) ∨
         (∃ L R cw k, st'.flatRun = some (L, R) ∧ isLat a = true ∧ st'.getCoord a = some cw ∧ b = .q k ∧
           ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
            (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1))) ∨
         (a = .d2 1 ∧ b = .t 1) ∨
         (a = .d2 3 ∧ b = .lat (-1) 3)) := by
      intro a b h1'
      rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨_, _, _, _, _, _, hc, _⟩ | h1' | h1'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl ⟨i, h1', by rw [hh', ← h2.2.1.1]; exact h2', by rw [hfr', ← h2.2.1.2.2.1]; exact h3'⟩)
      · rw [hnone] at hc; cases hc
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
    exact hsp.elim (fun h1' => Or.inl (lift u v h1')) (fun h1' => Or.inr (lift v u h1'))
  -- Exact characterization of `s5` relative to `s4`
  have hs5_char :
      BasicInv s5 ∧
      (s5.h = h ∧ s5.z = z ∧ s5.flatRun = fr ∧ s5.srAdj = srAdj ∧
       s5.eL = eL ∧ s5.eR = eR ∧ s5.rigidSub = rigidSub ∧
       s5.hasY1 = false ∧ s5.hasWstar = false ∧ s5.hasX1 = false ∧ s5.hasY1nt = false ∧
       s5.verts = s1.verts) ∧
      (∀ u, s5.isSel u = true ↔
        s4.isSel u = true ∨
        (∃ h0 sr, h = some h0 ∧ srAdj = some sr ∧ (h0 = 2 ∨ h0 = 3) ∧ (u = .s h0 ∨ u = .r (h0 + 1)))) ∧
      (∀ u, s5.hasVert u = true →
        s5.getExt u =
          if (∃ h0 sr, h = some h0 ∧ srAdj = some sr ∧ (h0 = 2 ∨ h0 = 3) ∧ (u = .s h0 ∨ u = .r (h0 + 1)))
          then 2 else s4.getExt u) ∧
      (∀ u v, s5.hasEdge u v = true →
        (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
          canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
        SpeculativeEdge B s5 (defaultD2 B) u v) ∧
      (∀ u v, s4.hasEdge u v = true → s5.hasEdge u v = true ∨
        (∃ h0, h = some h0 ∧ (h0 = 2 ∨ h0 = 3) ∧
          ((eL = some false ∧ ((u = .s h0 ∧ v = .t (h0 - 1)) ∨ (u = .t (h0 - 1) ∧ v = .s h0))) ∨
           (eR = some false ∧ ((u = .r (h0 + 1) ∧ v = .t (h0 + 1)) ∨ (u = .t (h0 + 1) ∧ v = .r (h0 + 1))))))) ∧
      (∀ h0 sr, h = some h0 → srAdj = some sr → (h0 = 2 ∨ h0 = 3) →
        (eL ≠ some false → s5.hasEdge (.s h0) (.t (h0 - 1)) = true) ∧
        (eR ≠ some false → s5.hasEdge (.r (h0 + 1)) (.t (h0 + 1)) = true) ∧
        (sr = true → s5.hasEdge (.s h0) (.r (h0 + 1)) = true)) ∧
      (∀ u i, s5.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) ∧
      (∀ w c, (w, c) ∈ s4.v2c → (w, c) ∈ s5.v2c) ∧
      (∀ w c, (w, c) ∈ s5.v2c → BaseCoordOk s5 w c) ∧
      (rigidSub ≠ .none → s5.getCoord (.r 3) = some (-1, 2)) := by
    -- Helper: `bucketSpec` always gives `srAdj = some _` whenever `h = some 2 ∨ h = some 3`
    have hsr_some : ∀ h0, h = some h0 → (h0 = 2 ∨ h0 = 3) → srAdj.isSome = true := by
      cases b <;> simp [h, srAdj, bucketSpec]
    -- Split cleanly on whether `(h, srAdj) = (some h0, some sr)` with `h0 ∈ {2, 3}`
    by_cases hcond : ∃ h0 sr, h = some h0 ∧ srAdj = some sr ∧ (h0 = 2 ∨ h0 = 3)
    ·
          rcases hcond with ⟨h0, sr, hh_c, hsr_c, hh23⟩
          have h23 : (h0 == 2 || h0 == 3) = true := by rcases hh23 with rfl | rfl <;> rfl
          set sh := VId.s h0
          set rhp1 := VId.r (h0 + 1)
          set tL := VId.t (h0 - 1)
          set tR := VId.t (h0 + 1)
          have hsh_v : s4.hasVert sh = true := (hs4_vs sh).mpr ⟨by omega, by omega, Or.inr hh_c⟩
          have hrh_v : s4.hasVert rhp1 = true := (hs4_vs rhp1).mpr ⟨by omega, by omega, Or.inr (by rw [hh_c]; rfl)⟩
          have htL_td : isTDef h (h0 - 1) = true := (isTDef_iff h (h0 - 1)).mpr ⟨by omega, by omega, by rw [hh_c]; intro heq; injection heq with h'; omega⟩
          have htR_td : isTDef h (h0 + 1) = true := (isTDef_iff h (h0 + 1)).mpr ⟨by omega, by omega, by rw [hh_c]; intro heq; injection heq with h'; omega⟩
          have htL_v : s4.hasVert tL = true := (hs4_vs tL).mpr htL_td
          have htR_v : s4.hasVert tR = true := (hs4_vs tR).mpr htR_td
          -- Stage 5a: `minExt` + `addSel`
          set sA := (((s4.minExt sh 2).minExt rhp1 2).addSel sh).addSel rhp1
          have hsA_B : BasicInv sA :=
            basicInv_addSel (basicInv_addSel (basicInv_minExt (basicInv_minExt h4.1 sh 2) rhp1 2) hsh_v)
              (by simpa only [StripState.hasVert, (addSel_fields _ sh).2.2.2.2.2.2.2.2.2.2.2.1, StripState.minExt] using hrh_v)
          have hsA_f : sA.h = h ∧ sA.z = z ∧ sA.flatRun = fr ∧ sA.srAdj = srAdj ∧
              sA.eL = eL ∧ sA.eR = eR ∧ sA.rigidSub = rigidSub ∧
              sA.hasY1 = false ∧ sA.hasWstar = false ∧ sA.hasX1 = false ∧ sA.hasY1nt = false ∧
              sA.verts = s4.verts ∧ sA.edges = s4.edges ∧ sA.v2c = s4.v2c := by
            have hf1 := addSel_fields ((s4.minExt sh 2).minExt rhp1 2) sh
            have hf2 := addSel_fields (((s4.minExt sh 2).minExt rhp1 2).addSel sh) rhp1
            exact ⟨hf2.1.trans (hf1.1.trans hs4_m.1), hf2.2.1.trans (hf1.2.1.trans hs4_m.2.1),
              hf2.2.2.1.trans (hf1.2.2.1.trans hs4_m.2.2.1), hf2.2.2.2.1.trans (hf1.2.2.2.1.trans hs4_m.2.2.2.1),
              hf2.2.2.2.2.1.trans (hf1.2.2.2.2.1.trans hs4_m.2.2.2.2.1), hf2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.2.2.2),
              hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1,
              hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          have hsA_ext : ∀ u, s4.hasVert u = true →
              sA.getExt u = if (u = sh ∨ u = rhp1) then 2 else s4.getExt u := by
            intro u hu
            have hf1 := addSel_fields ((s4.minExt sh 2).minExt rhp1 2) sh
            have hf2 := addSel_fields (((s4.minExt sh 2).minExt rhp1 2).addSel sh) rhp1
            have hext : sA.ext = ((s4.minExt sh 2).minExt rhp1 2).ext :=
              hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hBm1 := basicInv_minExt h4.1 sh 2
            change StripState.getExt sA u = _
            rw [show sA.getExt u = ((s4.minExt sh 2).minExt rhp1 2).getExt u by simp [StripState.getExt, hext]]
            rw [getExt_minExt hBm1.ext_nodup hBm1.ext_keys rhp1 2 u hu,
                getExt_minExt h4.1.ext_nodup h4.1.ext_keys sh 2 u hu]
            have hsh_5 : s4.getExt sh = 5 := by
              rw [hs4_ge, h2.2.2.1 sh rfl]
              exact h1.2.2.2.1.2.2.2.2.2.2 h0 (by omega) (by omega) (by simpa [StripState.hasVert, hs4_verts] using hsh_v)
            have hrh_5 : s4.getExt rhp1 = 5 := by
              rw [hs4_ge, h2.2.2.1 rhp1 rfl]
              exact h1.2.2.2.1.2.2.2.2.2.1 (h0 + 1) (by omega) (by omega) (by simpa [StripState.hasVert, hs4_verts] using hrh_v)
            by_cases hur : u = rhp1
            · subst hur; rw [ite_eq_left rfl, ite_eq_right (fun h => VId.noConfusion h : rhp1 ≠ sh), hrh_5, ite_eq_left (Or.inr rfl)]; rfl
            · by_cases hus : u = sh
              · subst hus; rw [ite_eq_right hur, ite_eq_left rfl, hsh_5, ite_eq_left (Or.inl rfl)]; rfl
              · rw [ite_eq_right hur, ite_eq_right hus, ite_eq_right (not_or.mpr ⟨hus, hur⟩)]
          have hsA_sel : ∀ u, sA.isSel u = true ↔ s4.isSel u = true ∨ u = sh ∨ u = rhp1 := by
            intro u; rw [isSel_addSel, isSel_addSel]
            simp only [StripState.minExt, StripState.isSel]
            constructor
            · rintro (rfl | rfl | hs); exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hs
            · rintro (hs | rfl | rfl); exact Or.inr (Or.inr hs); exact Or.inr (Or.inl rfl); exact Or.inl rfl
          -- Stage 5b: edge adjustments (`sB1`, `sB2`, `sB`)
          set sB1 := if eL == some false then sA.removeEdge sh tL else sA.addEdge sh tL
          set sB2 := if eR == some false then sB1.removeEdge rhp1 tR else sB1.addEdge rhp1 tR
          set sB  := if sr then sB2.addEdge sh rhp1 else sB2
          have hsA_hv : ∀ u, sA.hasVert u = s4.hasVert u := fun u => by simp [StripState.hasVert, hsA_f.2.2.2.2.2.2.2.2.2.2.2.1]
          have hsB1_B : BasicInv sB1 := by
            dsimp only [sB1]; split_ifs
            · exact basicInv_removeEdge hsA_B sh tL
            · exact basicInv_addEdge hsA_B (by rw [hsA_hv]; exact hsh_v) (by rw [hsA_hv]; exact htL_v)
          have hsB1_f : sB1.h = sA.h ∧ sB1.z = sA.z ∧ sB1.flatRun = sA.flatRun ∧ sB1.srAdj = sA.srAdj ∧
              sB1.eL = sA.eL ∧ sB1.eR = sA.eR ∧ sB1.rigidSub = sA.rigidSub ∧
              sB1.hasY1 = sA.hasY1 ∧ sB1.hasWstar = sA.hasWstar ∧ sB1.hasX1 = sA.hasX1 ∧ sB1.hasY1nt = sA.hasY1nt ∧
              sB1.verts = sA.verts ∧ sB1.sel = sA.sel ∧ sB1.ext = sA.ext ∧ sB1.v2c = sA.v2c := by
            dsimp only [sB1]; split_ifs
            · exact removeEdge_fields sA sh tL
            · exact addEdge_fields sA sh tL
          have hsB1_hv : ∀ u, sB1.hasVert u = s4.hasVert u := fun u => by
            rw [← hsA_hv u]; simp [StripState.hasVert, hsB1_f.2.2.2.2.2.2.2.2.2.2.2.1]
          have hsB2_B : BasicInv sB2 := by
            dsimp only [sB2]; split_ifs
            · exact basicInv_removeEdge hsB1_B rhp1 tR
            · exact basicInv_addEdge hsB1_B (by rw [hsB1_hv]; exact hrh_v) (by rw [hsB1_hv]; exact htR_v)
          have hsB2_f : sB2.h = sB1.h ∧ sB2.z = sB1.z ∧ sB2.flatRun = sB1.flatRun ∧ sB2.srAdj = sB1.srAdj ∧
              sB2.eL = sB1.eL ∧ sB2.eR = sB1.eR ∧ sB2.rigidSub = sB1.rigidSub ∧
              sB2.hasY1 = sB1.hasY1 ∧ sB2.hasWstar = sB1.hasWstar ∧ sB2.hasX1 = sB1.hasX1 ∧ sB2.hasY1nt = sB1.hasY1nt ∧
              sB2.verts = sB1.verts ∧ sB2.sel = sB1.sel ∧ sB2.ext = sB1.ext ∧ sB2.v2c = sB1.v2c := by
            dsimp only [sB2]; split_ifs
            · exact removeEdge_fields sB1 rhp1 tR
            · exact addEdge_fields sB1 rhp1 tR
          have hsB2_hv : ∀ u, sB2.hasVert u = s4.hasVert u := fun u => by
            rw [← hsB1_hv u]; simp [StripState.hasVert, hsB2_f.2.2.2.2.2.2.2.2.2.2.2.1]
          have hsB_B : BasicInv sB := by
            dsimp only [sB]; split_ifs
            · exact basicInv_addEdge hsB2_B (by rw [hsB2_hv]; exact hsh_v) (by rw [hsB2_hv]; exact hrh_v)
            · exact hsB2_B
          have hsB_f : sB.h = sB2.h ∧ sB.z = sB2.z ∧ sB.flatRun = sB2.flatRun ∧ sB.srAdj = sB2.srAdj ∧
              sB.eL = sB2.eL ∧ sB.eR = sB2.eR ∧ sB.rigidSub = sB2.rigidSub ∧
              sB.hasY1 = sB2.hasY1 ∧ sB.hasWstar = sB2.hasWstar ∧ sB.hasX1 = sB2.hasX1 ∧ sB.hasY1nt = sB2.hasY1nt ∧
              sB.verts = sB2.verts ∧ sB.sel = sB2.sel ∧ sB.ext = sB2.ext ∧ sB.v2c = sB2.v2c := by
            dsimp only [sB]; split_ifs
            · exact addEdge_fields sB2 sh rhp1
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          -- Combine metadata for `sB`
          have hsB_meta : sB.h = h ∧ sB.z = z ∧ sB.flatRun = fr ∧ sB.srAdj = srAdj ∧
              sB.eL = eL ∧ sB.eR = eR ∧ sB.rigidSub = rigidSub ∧
              sB.hasY1 = false ∧ sB.hasWstar = false ∧ sB.hasX1 = false ∧ sB.hasY1nt = false ∧
              sB.verts = s4.verts ∧ sB.sel = sA.sel ∧ sB.ext = sA.ext ∧ sB.v2c = s4.v2c :=
            ⟨hsB_f.1.trans (hsB2_f.1.trans (hsB1_f.1.trans hsA_f.1)),
             hsB_f.2.1.trans (hsB2_f.2.1.trans (hsB1_f.2.1.trans hsA_f.2.1)),
             hsB_f.2.2.1.trans (hsB2_f.2.2.1.trans (hsB1_f.2.2.1.trans hsA_f.2.2.1)),
             hsB_f.2.2.2.1.trans (hsB2_f.2.2.2.1.trans (hsB1_f.2.2.2.1.trans hsA_f.2.2.2.1)),
             hsB_f.2.2.2.2.1.trans (hsB2_f.2.2.2.2.1.trans (hsB1_f.2.2.2.2.1.trans hsA_f.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsB1_f.2.2.2.2.2.2.2.2.2.2.2.2.1),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsB1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hsB1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.2))⟩
          -- Edge properties of `sB`
          have hsB_edge_src : ∀ u v, sB.hasEdge u v = true →
              s4.hasEdge u v = true ∨
              ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh)) ∨
              ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1)) ∨
              (sr = true ∧ ((u = sh ∧ v = rhp1) ∨ (u = rhp1 ∧ v = sh))) := by
            intro u v huv
            have h1' : sB2.hasEdge u v = true ∨ (sr = true ∧ ((u = sh ∧ v = rhp1) ∨ (u = rhp1 ∧ v = sh))) := by
              dsimp only [sB] at huv; by_cases hsr : sr = true
              · rw [ite_eq_left hsr, hasEdge_addEdge] at huv
                rcases huv with ⟨_, hpair⟩ | h2'; exact Or.inr ⟨hsr, hpair⟩; exact Or.inl h2'
              · rw [ite_eq_right hsr] at huv; exact Or.inl huv
            rcases h1' with h2' | hsrp
            · have h2'' : sB1.hasEdge u v = true ∨ ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1)) := by
                dsimp only [sB2] at h2'; split_ifs at h2'
                · exact Or.inl ((hasEdge_removeEdge ..).mp h2').1
                · rcases (hasEdge_addEdge ..).mp h2' with ⟨_, hp⟩ | h1''; exact Or.inr hp; exact Or.inl h1''
              rcases h2'' with h1'' | hrp
              · have h0'' : s4.hasEdge u v = true ∨ ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh)) := by
                  dsimp only [sB1] at h1''; split_ifs at h1''
                  · exact Or.inl (by simpa [StripState.hasEdge, hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.1] using ((hasEdge_removeEdge ..).mp h1'').1)
                  · rcases (hasEdge_addEdge ..).mp h1'' with ⟨_, hp⟩ | h0'
                    · exact Or.inr hp
                    · exact Or.inl (by simpa [StripState.hasEdge, hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.1] using h0')
                rcases h0'' with h0 | hsp; exact Or.inl h0; exact Or.inr (Or.inl hsp)
              · exact Or.inr (Or.inr (Or.inl hrp))
            · exact Or.inr (Or.inr (Or.inr hsrp))
          have hsB_mono : ∀ u v, s4.hasEdge u v = true → sB.hasEdge u v = true ∨
              (eL = some false ∧ ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh))) ∨
              (eR = some false ∧ ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1))) := by
            intro u v huv
            have hA : sA.hasEdge u v = true := by simpa [StripState.hasEdge, hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.1] using huv
            have h1' : sB1.hasEdge u v = true ∨ (eL = some false ∧ ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh))) := by
              dsimp only [sB1]; by_cases heLf : (eL == some false) = true
              · rw [ite_eq_left heLf, hasEdge_removeEdge]
                by_cases hp : (u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh)
                · exact Or.inr ⟨by simpa using heLf, hp⟩
                · exact Or.inl ⟨hA, hp⟩
              · rw [ite_eq_right heLf, hasEdge_addEdge]; exact Or.inl (Or.inr hA)
            rcases h1' with h1'' | hL
            · have h2' : sB2.hasEdge u v = true ∨ (eR = some false ∧ ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1))) := by
                dsimp only [sB2]; by_cases heRf : (eR == some false) = true
                · rw [ite_eq_left heRf, hasEdge_removeEdge]
                  by_cases hp : (u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1)
                  · exact Or.inr ⟨by simpa using heRf, hp⟩
                  · exact Or.inl ⟨h1'', hp⟩
                · rw [ite_eq_right heRf, hasEdge_addEdge]; exact Or.inl (Or.inr h1'')
              rcases h2' with h2'' | hR
              · left; dsimp only [sB]; split_ifs
                · exact (hasEdge_addEdge ..).mpr (Or.inr h2'')
                · exact h2''
              · exact Or.inr (Or.inr hR)
            · exact Or.inr (Or.inl hL)
          have hsB_req : (eL ≠ some false → sB.hasEdge sh tL = true) ∧
              (eR ≠ some false → sB.hasEdge rhp1 tR = true) ∧
              (sr = true → sB.hasEdge sh rhp1 = true) := by
            refine ⟨fun heL => ?_, fun heR => ?_, fun hsr => ?_⟩
            · have h1' : sB1.hasEdge sh tL = true := by
                dsimp only [sB1]; rw [ite_eq_right (by simpa using heL), hasEdge_addEdge]
                exact Or.inl ⟨fun h => VId.noConfusion h, Or.inl ⟨rfl, rfl⟩⟩
              have h2' : sB2.hasEdge sh tL = true := by
                dsimp only [sB2]; split_ifs
                · rw [hasEdge_removeEdge]; exact ⟨h1', by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> (dsimp only [sh, rhp1, tL, tR] at h; cases h)⟩
                · exact (hasEdge_addEdge ..).mpr (Or.inr h1')
              dsimp only [sB]; split_ifs
              · exact (hasEdge_addEdge ..).mpr (Or.inr h2')
              · exact h2'
            · have h2' : sB2.hasEdge rhp1 tR = true := by
                dsimp only [sB2]; rw [ite_eq_right (by simpa using heR), hasEdge_addEdge]
                exact Or.inl ⟨fun h => VId.noConfusion h, Or.inl ⟨rfl, rfl⟩⟩
              dsimp only [sB]; split_ifs
              · exact (hasEdge_addEdge ..).mpr (Or.inr h2')
              · exact h2'
            · dsimp only [sB]; rw [ite_eq_left hsr, hasEdge_addEdge]
              exact Or.inl ⟨fun h => VId.noConfusion h, Or.inl ⟨rfl, rfl⟩⟩
          -- Stage 5c: optional `cPin` registration
          set sEnd := match fr with
            | none => sB
            | some (L, _) =>
              let cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
              let s := if eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome &&
                  (sB.getAtCoord cPin).isNone then sB.regCoord sh cPin else sB
              if eR == some true && (s.getCoord (VId.q (h0 + 1))).isSome && (s.getCoord tR).isSome &&
                  (s.getAtCoord cPin).isNone then s.regCoord rhp1 cPin else s
          have hsEnd_props : BasicInv sEnd ∧
              (sEnd.h = sB.h ∧ sEnd.z = sB.z ∧ sEnd.flatRun = sB.flatRun ∧ sEnd.srAdj = sB.srAdj ∧
               sEnd.eL = sB.eL ∧ sEnd.eR = sB.eR ∧ sEnd.rigidSub = sB.rigidSub ∧
               sEnd.hasY1 = sB.hasY1 ∧ sEnd.hasWstar = sB.hasWstar ∧ sEnd.hasX1 = sB.hasX1 ∧ sEnd.hasY1nt = sB.hasY1nt ∧
               sEnd.verts = sB.verts ∧ sEnd.sel = sB.sel ∧ sEnd.edges = sB.edges ∧ sEnd.ext = sB.ext) ∧
              (∀ w c, (w, c) ∈ s4.v2c → (w, c) ∈ sEnd.v2c) ∧
              (∀ w c, (w, c) ∈ sEnd.v2c → BaseCoordOk sEnd w c) ∧
              (rigidSub ≠ .none → sEnd.getCoord (.r 3) = some (-1, 2)) := by
            dsimp only [sEnd]
            cases hfr_c : fr with
            | none =>
              dsimp only
              refine ⟨hsB_B, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                fun w c hm => (by rwa [hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.2]),
                fun w c hm => (by
                  rw [hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hm
                  obtain ⟨L, R, hfr, _⟩ := (h4.2.2 w c).mp hm; rw [hfr_c] at hfr; cases hfr),
                fun hr => (by obtain ⟨R, _, _, hfr⟩ := hrigid hr; rw [hfr_c] at hfr; cases hfr)⟩
            | some p =>
              dsimp only
              rcases p with ⟨L, R⟩
              have ⟨hLR, hR7, hz_all⟩ := hfr_ok L R hfr_c
              have hz_h0p1 : z0 z (h0 + 1) = false := by
                have hv' := hvalid
                rw [hh_c] at hv'
                simp only [isValidHZ, Bool.and_eq_true, Bool.not_eq_true'] at hv'
                exact hv'.2.2
              set cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
              set sP1 := if eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome &&
                  (sB.getAtCoord cPin).isNone then sB.regCoord sh cPin else sB
              -- `sB.v2c = s4.v2c` has only `.p, .q, .t` entries
              have hsB_v2c_eq : sB.v2c = s4.v2c := hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hsB_no_rs : ∀ w c, (w, c) ∈ sB.v2c → w ≠ sh ∧ w ≠ rhp1 := by
                intro w c hm; rw [hsB_v2c_eq] at hm
                obtain ⟨_, _, _, hc⟩ := (h4.2.2 w c).mp hm
                rcases hc with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
                  exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h⟩
              -- Step 1 (`sP1`)
              have hsP1_B : BasicInv sP1 := by
                dsimp only [sP1]; split_ifs
                · exact basicInv_regCoord hsB_B cPin (by simpa [StripState.hasVert, hsB_meta.2.2.2.2.2.2.2.2.2.2.2.1] using hsh_v)
                · exact hsB_B
              have hsP1_f : sP1.h = sB.h ∧ sP1.z = sB.z ∧ sP1.flatRun = sB.flatRun ∧ sP1.srAdj = sB.srAdj ∧
                  sP1.eL = sB.eL ∧ sP1.eR = sB.eR ∧ sP1.rigidSub = sB.rigidSub ∧
                  sP1.hasY1 = sB.hasY1 ∧ sP1.hasWstar = sB.hasWstar ∧ sP1.hasX1 = sB.hasX1 ∧ sP1.hasY1nt = sB.hasY1nt ∧
                  sP1.verts = sB.verts ∧ sP1.sel = sB.sel ∧ sP1.edges = sB.edges ∧ sP1.ext = sB.ext := by
                dsimp only [sP1]; split_ifs
                · exact regCoord_fields sB sh cPin
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hsP1_mono : ∀ w c, (w, c) ∈ sB.v2c → (w, c) ∈ sP1.v2c := by
                intro w c hm; dsimp only [sP1]; by_cases hc : (eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome && (sB.getAtCoord cPin).isNone) = true
                · rw [ite_eq_left hc, mem_v2c_regCoord]
                  have hnone : sB.getAtCoord cPin = none := by
                    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc; exact hc.2
                  have hcne : c ≠ cPin := by
                    intro heq; subst heq
                    have hsome := (getAtCoord_eq_some_iff hsB_B.v2c_nodup_snd cPin w).mpr hm
                    rw [hnone] at hsome; cases hsome
                  exact Or.inr ⟨hm, (hsB_no_rs w c hm).1, hcne⟩
                · rw [ite_eq_right hc]; exact hm
              have hsP1_sh_ok : ∀ c, (sh, c) ∈ sP1.v2c → R = h0 ∧ eL = some true ∧ c = cPin := by
                intro c hm; dsimp only [sP1] at hm
                by_cases hc : (eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome && (sB.getAtCoord cPin).isNone) = true
                · rw [ite_eq_left hc, mem_v2c_regCoord] at hm
                  rcases hm with ⟨_, rfl⟩ | ⟨hm0, hne, _⟩
                  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hc
                    obtain ⟨cq, hq⟩ := hc.1.1.2
                    obtain ⟨ct, ht⟩ := hc.1.2
                    have hq_mem : (VId.q h0, cq) ∈ s4.v2c := hsB_v2c_eq ▸ (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mp hq
                    have ht_mem : (tL, ct) ∈ s4.v2c := hsB_v2c_eq ▸ (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mp ht
                    obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hq_mem
                    obtain ⟨L2, R2, hfr2, hc2⟩ := (h4.2.2 _ _).mp ht_mem
                    rw [hfr_c] at hfr1 hfr2; injection hfr1 with hp1; injection hp1 with hL1 hR1; subst hL1; subst hR1
                    injection hfr2 with hp2; injection hp2 with hL2 hR2; subst hL2; subst hR2
                    have hq_bnd : L ≤ h0 ∧ h0 ≤ R := by
                      rcases hc1 with ⟨_, _, _, h, _⟩ | ⟨j, h1', h2', h, _⟩ | ⟨_, _, _, _, h, _⟩
                      · cases h
                      · injection h with hj; subst hj; exact ⟨h1', h2'⟩
                      · cases h
                    have ht_bnd : L ≤ h0 - 1 ∧ h0 - 1 < R := by
                      rcases hc2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, _, h1', h2', h, _⟩
                      · dsimp only [tL] at h; cases h
                      · dsimp only [tL] at h; cases h
                      · dsimp only [tL] at h; injection h with hi; subst hi; exact ⟨h1', h2'⟩
                    have hRh0 : R = h0 := by
                      by_contra hne
                      have hlt : h0 < R := by omega
                      have hzt := hz_all (h0 - L) (by omega)
                      rw [show L + 1 + (h0 - L) = h0 + 1 by omega] at hzt
                      rw [hz_h0p1] at hzt; cases hzt
                    exact ⟨hRh0, hc.1.1.1, rfl⟩
                  · exact (hne rfl).elim
                · rw [ite_eq_right hc] at hm; exact ((hsB_no_rs sh c hm).1 rfl).elim
              have hsP1_no_rh : ∀ c, (rhp1, c) ∉ sP1.v2c := by
                intro c hm; dsimp only [sP1] at hm; split_ifs at hm
                · rcases (mem_v2c_regCoord sB sh cPin rhp1 c).mp hm with ⟨heq, _⟩ | ⟨hm0, _, _⟩
                  · dsimp only [sh, rhp1] at heq; cases heq
                  · exact (hsB_no_rs rhp1 c hm0).2 rfl
                · exact (hsB_no_rs rhp1 c hm).2 rfl
              -- Step 2 (`sP2`)
              set sP2 := if eR == some true && (sP1.getCoord (VId.q (h0 + 1))).isSome && (sP1.getCoord tR).isSome &&
                  (sP1.getAtCoord cPin).isNone then sP1.regCoord rhp1 cPin else sP1
              have hsP2_B : BasicInv sP2 := by
                dsimp only [sP2]; split_ifs
                · exact basicInv_regCoord hsP1_B cPin (by simpa [StripState.hasVert, hsP1_f.2.2.2.2.2.2.2.2.2.2.2.1, hsB_meta.2.2.2.2.2.2.2.2.2.2.2.1] using hrh_v)
                · exact hsP1_B
              have hsP2_f : sP2.h = sB.h ∧ sP2.z = sB.z ∧ sP2.flatRun = sB.flatRun ∧ sP2.srAdj = sB.srAdj ∧
                  sP2.eL = sB.eL ∧ sP2.eR = sB.eR ∧ sP2.rigidSub = sB.rigidSub ∧
                  sP2.hasY1 = sB.hasY1 ∧ sP2.hasWstar = sB.hasWstar ∧ sP2.hasX1 = sB.hasX1 ∧ sP2.hasY1nt = sB.hasY1nt ∧
                  sP2.verts = sB.verts ∧ sP2.sel = sB.sel ∧ sP2.edges = sB.edges ∧ sP2.ext = sB.ext := by
                have hf2 : sP2.h = sP1.h ∧ sP2.z = sP1.z ∧ sP2.flatRun = sP1.flatRun ∧ sP2.srAdj = sP1.srAdj ∧
                    sP2.eL = sP1.eL ∧ sP2.eR = sP1.eR ∧ sP2.rigidSub = sP1.rigidSub ∧
                    sP2.hasY1 = sP1.hasY1 ∧ sP2.hasWstar = sP1.hasWstar ∧ sP2.hasX1 = sP1.hasX1 ∧ sP2.hasY1nt = sP1.hasY1nt ∧
                    sP2.verts = sP1.verts ∧ sP2.sel = sP1.sel ∧ sP2.edges = sP1.edges ∧ sP2.ext = sP1.ext := by
                  dsimp only [sP2]; split_ifs
                  · exact regCoord_fields sP1 rhp1 cPin
                  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                exact ⟨hf2.1.trans hsP1_f.1, hf2.2.1.trans hsP1_f.2.1, hf2.2.2.1.trans hsP1_f.2.2.1,
                  hf2.2.2.2.1.trans hsP1_f.2.2.2.1, hf2.2.2.2.2.1.trans hsP1_f.2.2.2.2.1,
                  hf2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.1, hf2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              have hsP2_mono : ∀ w c, (w, c) ∈ sP1.v2c → (w, c) ∈ sP2.v2c := by
                intro w c hm; dsimp only [sP2]
                by_cases hc : (eR == some true && (sP1.getCoord (VId.q (h0 + 1))).isSome && (sP1.getCoord tR).isSome && (sP1.getAtCoord cPin).isNone) = true
                · rw [ite_eq_left hc, mem_v2c_regCoord]
                  have hnone : sP1.getAtCoord cPin = none := by
                    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc; exact hc.2
                  have hcne : c ≠ cPin := by
                    intro heq; subst heq
                    have hsome := (getAtCoord_eq_some_iff hsP1_B.v2c_nodup_snd cPin w).mpr hm
                    rw [hnone] at hsome; cases hsome
                  have hwne : w ≠ rhp1 := fun heq => hsP1_no_rh c (heq ▸ hm)
                  exact Or.inr ⟨hm, hwne, hcne⟩
                · rw [ite_eq_right hc]; exact hm
              refine ⟨hsP2_B, hsP2_f, fun w c hm => hsP2_mono w c (hsP1_mono w c (hsB_v2c_eq.symm ▸ hm)), ?_, ?_⟩
              · -- `BaseCoordOk sP2 w c`
                intro w c hm
                have hsP2_h : sP2.h = h := hsP2_f.1.trans hsB_meta.1
                have hsP2_fr : sP2.flatRun = some (L, R) := hsP2_f.2.2.1.trans (hsB_meta.2.2.1.trans hfr_c)
                have hsP2_eL : sP2.eL = eL := hsP2_f.2.2.2.2.1.trans hsB_meta.2.2.2.2.1
                have hsP2_eR : sP2.eR = eR := hsP2_f.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.1
                refine ⟨L, R, hsP2_fr, hLR, hR7, ?_⟩
                -- Split on whether `(w, c)` came from `sP2`, `sP1`, or `s4`
                have hsrc : (w = rhp1 ∧ c = cPin ∧ eR = some true ∧ L = h0 + 1) ∨
                    (w = sh ∧ c = cPin ∧ eL = some true ∧ R = h0) ∨ (w, c) ∈ s4.v2c := by
                  have hfrom1 : (w = rhp1 ∧ c = cPin ∧ eR = some true ∧ L = h0 + 1) ∨ (w, c) ∈ sP1.v2c := by
                    dsimp only [sP2] at hm
                    by_cases hc : (eR == some true && (sP1.getCoord (VId.q (h0 + 1))).isSome && (sP1.getCoord tR).isSome && (sP1.getAtCoord cPin).isNone) = true
                    · rw [ite_eq_left hc, mem_v2c_regCoord] at hm
                      rcases hm with ⟨rfl, rfl⟩ | ⟨hm1, _, _⟩
                      · left
                        simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hc
                        obtain ⟨cq, hq⟩ := hc.1.1.2
                        obtain ⟨ct, ht⟩ := hc.1.2
                        have hq1 := (getCoord_eq_some_iff hsP1_B.v2c_nodup_fst _ _).mp hq
                        have ht1 := (getCoord_eq_some_iff hsP1_B.v2c_nodup_fst _ _).mp ht
                        have hq4 : (VId.q (h0 + 1), cq) ∈ s4.v2c := by
                          dsimp only [sP1] at hq1; split_ifs at hq1
                          · rcases (mem_v2c_regCoord sB sh cPin _ _).mp hq1 with ⟨heq, _⟩ | ⟨hm0, _, _⟩
                            · dsimp only [sh] at heq; cases heq
                            · exact hsB_v2c_eq ▸ hm0
                          · exact hsB_v2c_eq ▸ hq1
                        have ht4 : (tR, ct) ∈ s4.v2c := by
                          dsimp only [sP1] at ht1; split_ifs at ht1
                          · rcases (mem_v2c_regCoord sB sh cPin _ _).mp ht1 with ⟨heq, _⟩ | ⟨hm0, _, _⟩
                            · dsimp only [sh, tR] at heq; cases heq
                            · exact hsB_v2c_eq ▸ hm0
                          · exact hsB_v2c_eq ▸ ht1
                        obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hq4
                        obtain ⟨L2, R2, hfr2, hc2⟩ := (h4.2.2 _ _).mp ht4
                        rw [hfr_c] at hfr1 hfr2; injection hfr1 with hp1; injection hp1 with hL1 hR1; subst hL1; subst hR1
                        injection hfr2 with hp2; injection hp2 with hL2 hR2; subst hL2; subst hR2
                        have hq_bnd : L ≤ h0 + 1 ∧ h0 + 1 ≤ R := by
                          rcases hc1 with ⟨_, _, _, h, _⟩ | ⟨j, h1', h2', h, _⟩ | ⟨_, _, _, _, h, _⟩
                          · cases h
                          · injection h with hj; subst hj; exact ⟨h1', h2'⟩
                          · cases h
                        have ht_bnd : L ≤ h0 + 1 ∧ h0 + 1 < R := by
                          rcases hc2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, _, h1', h2', h, _⟩
                          · dsimp only [tR] at h; cases h
                          · dsimp only [tR] at h; cases h
                          · dsimp only [tR] at h; injection h with hi; subst hi; exact ⟨h1', h2'⟩
                        have hLh : L = h0 + 1 := by
                          by_contra hne
                          have hlt : L ≤ h0 := by omega
                          have hzt := hz_all (h0 - L) (by omega)
                          rw [show L + 1 + (h0 - L) = h0 + 1 by omega] at hzt
                          rw [hz_h0p1] at hzt; cases hzt
                        exact ⟨rfl, rfl, hc.1.1.1, hLh⟩
                      · exact Or.inr hm1
                    · rw [ite_eq_right hc] at hm; exact Or.inr hm
                  rcases hfrom1 with hr | hm1
                  · exact Or.inl hr
                  · by_cases hwsh : w = sh
                    · subst hwsh
                      have ⟨hRh0, heLt, hceq⟩ := hsP1_sh_ok c hm1
                      exact Or.inr (Or.inl ⟨rfl, hceq, heLt, hRh0⟩)
                    · right; right; dsimp only [sP1] at hm1; split_ifs at hm1
                      · rcases (mem_v2c_regCoord sB sh cPin w c).mp hm1 with ⟨hweq, _⟩ | ⟨hm0, _, _⟩
                        · exact (hwsh hweq).elim
                        · exact hsB_v2c_eq ▸ hm0
                      · exact hsB_v2c_eq ▸ hm1
                rcases hsrc with ⟨rfl, rfl, heRt, hLh⟩ | ⟨rfl, rfl, heLt, hRh⟩ | hm4
                · refine ⟨by rw [hsP2_h, hh_c]; rfl, by omega, hLh, by rw [hsP2_eR]; exact heRt, ?_⟩
                  dsimp only [cPin]; refine Prod.ext ?_ rfl
                  change (h0 : Int) - (L : Int) = -1; omega
                · exact ⟨by rw [hsP2_h, hh_c], hh23, hRh, by rw [hsP2_eL]; exact heLt, rfl⟩
                · obtain ⟨L', R', hfr', hcase⟩ := (h4.2.2 w c).mp hm4
                  rw [hfr_c] at hfr'; injection hfr' with hp'; injection hp' with hL' hR'; subst hL'; subst hR'
                  rcases hcase with ⟨k, hLk, hkR, rfl, rfl⟩ | ⟨j, hLj, hjR, rfl, rfl⟩ | ⟨i, htd, hLi, hiR, rfl, rfl⟩
                  · exact ⟨by omega, by omega, by omega, rfl⟩
                  · exact ⟨hLj, hjR, rfl⟩
                  · exact ⟨by rw [hsP2_h]; exact htd, hLi, hiR, rfl⟩
              · -- `rigidSub ≠ .none → sP2.getCoord (.r 3) = some (-1, 2)`
                intro hr
                have ⟨hh2, _, _, heRt⟩ := hrigid_spec hr
                have ⟨R', hR5, hR7', hfr3⟩ := hrigid hr
                rw [hh_c] at hh2; injection hh2 with hh02; subst hh02
                rw [hfr_c] at hfr3; injection hfr3 with hp3; injection hp3 with hL3 hR3; subst hL3; subst hR3
                have hcPin_eq : cPin = (-1, 2) := by dsimp only [cPin]; decide
                -- `.q 2` is NOT in `sB.v2c` (`L = 3 > 2`), so `sP1 = sB`
                have hq2_none : sB.getCoord (.q 2) = none := by
                  cases hq : sB.getCoord (.q 2)
                  · rfl
                  · exfalso
                    have hm0 : (VId.q 2, _) ∈ s4.v2c := hsB_v2c_eq ▸ (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mp hq
                    obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hm0
                    rw [hfr_c] at hfr1; injection hfr1 with hp1; injection hp1 with hL1 _; subst hL1
                    rcases hc1 with ⟨_, _, _, h, _⟩ | ⟨j, h3j, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
                    · cases h
                    · injection h with hj; omega
                    · cases h
                have hsP1_eq : sP1 = sB := by dsimp only [sP1]; simp [hq2_none]
                -- `.q 3` and `.t 3` ARE in `sB.v2c`, and `(-1, 2)` is unoccupied
                have hq3_mem : (VId.q 3, (0, 1)) ∈ sB.v2c := by
                  rw [hsB_v2c_eq, h4.2.2]
                  exact ⟨3, R, hfr_c, Or.inr (Or.inl ⟨3, le_rfl, by omega, rfl, by decide⟩)⟩
                have ht3_mem : (VId.t 3, (0, 2)) ∈ sB.v2c := by
                  rw [hsB_v2c_eq, h4.2.2]
                  exact ⟨3, R, hfr_c, Or.inr (Or.inr ⟨3, htR_td, le_rfl, by omega, rfl, by decide⟩)⟩
                have hq3_some : (sP1.getCoord (.q 3)).isSome = true := by
                  rw [hsP1_eq, (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mpr hq3_mem]; rfl
                have ht3_some : (sP1.getCoord (.t 3)).isSome = true := by
                  rw [hsP1_eq, (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mpr ht3_mem]; rfl
                have hcPin_none : (sP1.getAtCoord cPin).isNone = true := by
                  rw [hsP1_eq]; cases ha : sB.getAtCoord cPin
                  · rfl
                  · exfalso
                    have hm0 : (_, cPin) ∈ s4.v2c := hsB_v2c_eq ▸ (getAtCoord_eq_some_iff hsB_B.v2c_nodup_snd _ _).mp ha
                    obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hm0
                    rw [hfr_c] at hfr1; injection hfr1 with hp1; injection hp1 with hL1 _; subst hL1
                    rw [hcPin_eq] at hc1
                    rcases hc1 with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨i, _, h3i, _, _, h⟩
                    · injection h with _ h2; cases h2
                    · injection h with _ h2; cases h2
                    · injection h with hr' _; omega
                have hcond2 : (eR == some true && (sP1.getCoord (.q (2 + 1))).isSome && (sP1.getCoord tR).isSome && (sP1.getAtCoord cPin).isNone) = true := by
                  dsimp only [tR]; simp [heRt, hq3_some, ht3_some, hcPin_none]
                have hsP2_eq : sP2 = sP1.regCoord (.r 3) (-1, 2) := by
                  dsimp only [sP2]; rw [ite_eq_left hcond2, hcPin_eq]
                rw [hsP2_eq]
                exact (getCoord_eq_some_iff (by rw [← hsP2_eq]; exact hsP2_B.v2c_nodup_fst) (.r 3) (-1, 2)).mpr
                  ((mem_v2c_regCoord sP1 (.r 3) (-1, 2) (.r 3) (-1, 2)).mpr (Or.inl ⟨rfl, rfl⟩))
          -- Assemble all 11 conjuncts of `hs5_char` for `(some h0, some sr)` with `h0 ∈ {2, 3}`
          have hsEnd_m : sEnd.h = h ∧ sEnd.z = z ∧ sEnd.flatRun = fr ∧ sEnd.srAdj = srAdj ∧
              sEnd.eL = eL ∧ sEnd.eR = eR ∧ sEnd.rigidSub = rigidSub ∧
              sEnd.hasY1 = false ∧ sEnd.hasWstar = false ∧ sEnd.hasX1 = false ∧ sEnd.hasY1nt = false ∧
              sEnd.verts = s1.verts :=
            ⟨hsEnd_props.2.1.1.trans hsB_meta.1,
             hsEnd_props.2.1.2.1.trans hsB_meta.2.1,
             hsEnd_props.2.1.2.2.1.trans hsB_meta.2.2.1,
             hsEnd_props.2.1.2.2.2.1.trans hsB_meta.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.1.trans hsB_meta.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB_meta.2.2.2.2.2.2.2.2.2.2.2.1.trans hs4_verts)⟩
          have hsEnd_edges : sEnd.edges = sB.edges := hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsEnd_sel_eq : sEnd.sel = sA.sel := hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsEnd_ext_eq : sEnd.ext = sA.ext := hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hs5_eq_end : s5 = sEnd := by
            rw [hs5_eq_step, hh_c, hsr_c]; dsimp only [initSt5Step]; rw [ite_eq_left h23]
          rw [hs5_eq_end]
          refine ⟨hsEnd_props.1, hsEnd_m, ?_, ?_, ?_, ?_, ?_, ?_,
            hsEnd_props.2.2.1, hsEnd_props.2.2.2.1, hsEnd_props.2.2.2.2⟩
          · intro u
            have : sEnd.isSel u = sA.isSel u := by simp [StripState.isSel, hsEnd_sel_eq]
            rw [this, hsA_sel u]; simp only [hh_c, hsr_c, Option.some.injEq]
            constructor
            · rintro (h0' | hsh | hrh)
              · exact Or.inl h0'
              · exact Or.inr ⟨h0, sr, rfl, rfl, hh23, Or.inl hsh⟩
              · exact Or.inr ⟨h0, sr, rfl, rfl, hh23, Or.inr hrh⟩
            · rintro (h0' | ⟨h0', sr', rfl, rfl, _, hsh | hrh⟩)
              · exact Or.inl h0'
              · exact Or.inr (Or.inl hsh)
              · exact Or.inr (Or.inr hrh)
          · intro u hu
            have hu4 : s4.hasVert u = true := by simpa [StripState.hasVert, hsEnd_m.2.2.2.2.2.2.2.2.2.2.2, hs4_verts] using hu
            rw [show sEnd.getExt u = sA.getExt u by simp [StripState.getExt, hsEnd_ext_eq], hsA_ext u hu4]
            simp only [hh_c, hsr_c, Option.some.injEq]
            by_cases husr : u = sh ∨ u = rhp1
            · rw [ite_eq_left husr, ite_eq_left ⟨h0, sr, rfl, rfl, hh23, husr⟩]
            · rw [ite_eq_right husr, ite_eq_right (by rintro ⟨h0', sr', rfl, rfl, _, h'⟩; exact husr h')]
          · intro u v huv
            have huvB : sB.hasEdge u v = true := by simpa [StripState.hasEdge, hsEnd_edges] using huv
            have hsh_bnd : 1 ≤ h0 ∧ h0 ≤ 5 := by omega
            have hrh_bnd : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 := by omega
            rcases hsB_edge_src u v huvB with h0' | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hsr_t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · rw [hs4_he] at h0'
              rcases h2.2.2.2.2.2.2.1 u v h0' with hdist | hsp
              · exact Or.inl hdist
              · exact Or.inr (hspec_s2 sEnd hsEnd_m.1 hsEnd_m.2.2.1 u v hsp)
            · right; left; right; left
              refine ⟨h0 - 1, rfl, by rw [hsEnd_m.1]; exact htL_td, Or.inr ?_⟩
              rw [show h0 - 1 + 1 = h0 by omega]; dsimp only [sh]; simp [canonicalEmb, hsh_bnd]
            · right; right; right; left
              refine ⟨h0 - 1, rfl, by rw [hsEnd_m.1]; exact htL_td, Or.inr ?_⟩
              rw [show h0 - 1 + 1 = h0 by omega]; dsimp only [sh]; simp [canonicalEmb, hsh_bnd]
            · right; left; right; left
              refine ⟨h0 + 1, rfl, by rw [hsEnd_m.1]; exact htR_td, Or.inl ?_⟩
              dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd]
            · right; right; right; left
              refine ⟨h0 + 1, rfl, by rw [hsEnd_m.1]; exact htR_td, Or.inl ?_⟩
              dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd]
            · left; refine ⟨B.sPt h0, B.rPt (h0 + 1), by dsimp only [sh]; simp [canonicalEmb, hsh_bnd],
                by dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd],
                (hb.hsr h0 true hh_c (hsr_t ▸ hsr_c)).mp rfl⟩
            · left; refine ⟨B.rPt (h0 + 1), B.sPt h0, by dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd],
                by dsimp only [sh]; simp [canonicalEmb, hsh_bnd], by
                rw [dist_comm]; exact (hb.hsr h0 true hh_c (hsr_t ▸ hsr_c)).mp rfl⟩
          · intro u v huv
            rcases hsB_mono u v huv with hB' | hL | hR
            · exact Or.inl (by simpa [StripState.hasEdge, hsEnd_edges] using hB')
            · exact Or.inr ⟨h0, hh_c, hh23, Or.inl hL⟩
            · exact Or.inr ⟨h0, hh_c, hh23, Or.inr hR⟩
          · intro h0' sr' hh' hsr' _
            rw [hh_c] at hh'; injection hh' with heq1; subst heq1
            rw [hsr_c] at hsr'; injection hsr' with heq2; subst heq2
            exact ⟨fun hL => by simpa [StripState.hasEdge, hsEnd_edges] using hsB_req.1 hL,
                   fun hR => by simpa [StripState.hasEdge, hsEnd_edges] using hsB_req.2.1 hR,
                   fun hs => by simpa [StripState.hasEdge, hsEnd_edges] using hsB_req.2.2 hs⟩
          · intro u i huv huRS
            have huvB : sB.hasEdge u (.t i) = true := by simpa [StripState.hasEdge, hsEnd_edges] using huv
            rcases hsB_edge_src u (.t i) huvB with h0' | (⟨rfl, heq⟩ | ⟨_, h'⟩) | (⟨rfl, heq⟩ | ⟨_, h'⟩) | ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩
            · exact h2.2.2.2.2.2.2.2 u i (by rwa [← hs4_he]) huRS
            · dsimp only [tL] at heq; injection heq with hi; subst hi; right; dsimp only [sh]; congr 1; omega
            · dsimp only [sh] at h'; cases h'
            · dsimp only [tR] at heq; injection heq with hi; subst hi; exact Or.inl rfl
            · dsimp only [rhp1] at h'; cases h'
            · dsimp only [rhp1] at h'; cases h'
            · dsimp only [sh] at h'; cases h'
    · -- Otherwise `s5 = s4`
      have hs5_eq4 : s5 = s4 := by
        rw [hs5_eq_step]; dsimp only [initSt5Step]
        cases hh_c : h with
        | none => rfl
        | some h0 =>
          cases hsr_c : srAdj with
          | none => rfl
          | some sr =>
            dsimp only
            rw [ite_eq_right (fun hc => by
              simp only [Bool.or_eq_true, beq_iff_eq] at hc
              exact hcond ⟨h0, sr, hh_c, hsr_c, hc⟩)]
      rw [hs5_eq4]
      refine ⟨h4.1, ⟨hs4_m.1, hs4_m.2.1, hs4_m.2.2.1, hs4_m.2.2.2.1, hs4_m.2.2.2.2.1, hs4_m.2.2.2.2.2.1,
          hs4_m.2.2.2.2.2.2.1, hs4_m.2.2.2.2.2.2.2.1, hs4_m.2.2.2.2.2.2.2.2.1, hs4_m.2.2.2.2.2.2.2.2.2.1,
          hs4_m.2.2.2.2.2.2.2.2.2.2, hs4_verts⟩,
        fun u => ⟨fun hu => Or.inl hu, fun h' => h'.elim id (fun ⟨h0, sr, h1', h2', h3', _⟩ => (hcond ⟨h0, sr, h1', h2', h3'⟩).elim)⟩,
        fun u _ => (ite_eq_right (fun ⟨h0, sr, h1', h2', h3', _⟩ => hcond ⟨h0, sr, h1', h2', h3'⟩)).symm,
        fun u v huv => (by
          rw [hs4_he] at huv
          rcases h2.2.2.2.2.2.2.1 u v huv with hdist | hspec
          · exact Or.inl hdist
          · exact Or.inr (hspec_s2 s4 hs4_m.1 hs4_m.2.2.1 u v hspec)),
        fun u v huv => Or.inl huv,
        fun h0 sr h1' h2' h3' => (hcond ⟨h0, sr, h1', h2', h3'⟩).elim,
        fun u i huv huRS => h2.2.2.2.2.2.2.2 u i (by rwa [← hs4_he]) huRS,
        fun _ _ hm => hm, ?_,
        fun hr => (by have ⟨h1', h2', _, _⟩ := hrigid_spec hr; exact (hcond ⟨2, true, h1', h2', Or.inl rfl⟩).elim)⟩
      · intro w c hm
        obtain ⟨L, R, hfr, hcase⟩ := (h4.2.2 w c).mp hm
        have ⟨hLR, hR7, _⟩ := hfr_ok L R hfr
        refine ⟨L, R, hs4_m.2.2.1.trans hfr, hLR, hR7, ?_⟩
        rcases hcase with ⟨k, hLk, hkR, rfl, rfl⟩ | ⟨j, hLj, hjR, rfl, rfl⟩ | ⟨i, htd, hLi, hiR, rfl, rfl⟩
        · exact ⟨by omega, by omega, by omega, rfl⟩
        · exact ⟨hLj, hjR, rfl⟩
        · exact ⟨by rw [hs4_m.1]; exact htd, hLi, hiR, rfl⟩
  -- Unpack `hs5_char` and assemble `GeoInv B b (defaultD2 B) s5`!
  rcases hs5_char with ⟨hB5, hm5, hsel5, hext5, hedge_spec5, hmono5, hreq5, hrs_t5, hv2c_mono5, hv2c_base5, hrig_r3⟩
  have hs5_vs : ∀ u, s5.hasVert u = true ↔ BaseValidVId h u := fun u => by
    rw [← h1.2.2.1 u]; simp [StripState.hasVert, hm5.2.2.2.2.2.2.2.2.2.2.2]
  have hs5_no_lat : ∀ r s, s5.hasVert (.lat r s) = false := fun r s => by
    cases hv : s5.hasVert (.lat r s); rfl; exact False.elim ((hs5_vs _).mp hv)
  -- Helper: any edge of `s1` is still in `s5`! (`s1` has NO edges between `.s h0`/`.r (h0+1)` and `.t _`)
  have hs1_to_s5 : ∀ u v, s1.hasEdge u v = true → s5.hasEdge u v = true := by
    intro u v huv
    have h4e : s4.hasEdge u v = true := by rw [hs4_he]; exact h2.2.2.2.2.1 u v huv
    rcases hmono5 u v h4e with h5 | ⟨h0, _, _, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact h5
    · exfalso; have := h1.2.2.2.2.2.2 (.s h0) (h0 - 1) huv; simp [isRS] at this
    · exfalso; have := h1.2.2.2.2.2.2 (.s h0) (h0 - 1) ((hasEdge_symm s1 _ _).trans huv); simp [isRS] at this
    · exfalso; have := h1.2.2.2.2.2.2 (.r (h0 + 1)) (h0 + 1) huv; simp [isRS] at this
    · exfalso; have := h1.2.2.2.2.2.2 (.r (h0 + 1)) (h0 + 1) ((hasEdge_symm s1 _ _).trans huv); simp [isRS] at this
  -- Build `StructInv s5`
  have hStruct5 : StructInv s5 := by
    refine ⟨hB5.verts_nodup, hB5.sel_nodup, hB5.sel_sub, hB5.edges_sub, hB5.edges_irrefl,
      hB5.ext_nodup, hB5.ext_keys, hB5.v2c_nodup_fst, hB5.v2c_nodup_snd, hB5.v2c_sub,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s hv; rw [hs5_no_lat r s] at hv; cases hv
    · intro r s hv; rw [hs5_no_lat r s] at hv; cases hv
    · intro u hu; have hbv := (hs5_vs u).mp hu
      cases u <;> simp only [BaseValidVId] at hbv <;> simp only [ValidVId, hm5.1] <;> exact hbv
    · intro u hu
      rcases (hsel5 u).mp hu with hs4 | ⟨h0, sr, hh', _, h23, rfl | rfl⟩
      · rcases (hs4_sel u).mp hs4 with ⟨_, hrs, hp8, hq7⟩
        refine ⟨hp8, hq7, fun i heq => by subst heq; simp [isRS] at hrs, fun i heq => by subst heq; simp [isRS] at hrs⟩
      · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun i heq => (by injection heq with hi; subst hi; exact ⟨hm5.1.trans hh', h23⟩)⟩
      · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun i heq => (by injection heq with hi; subst hi; exact ⟨by rw [hm5.1, hh']; rfl, by omega⟩), fun _ h => VId.noConfusion h⟩
    · intro w c hm _; exact hv2c_base5 w c hm
    · intro r s c hm; have hv := hB5.v2c_sub (.lat r s) c hm; rw [hs5_no_lat] at hv; cases hv
    · refine ⟨fun hc => (by cases hm5.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hr => (by rw [hm5.2.2.2.2.2.2.1] at hr; rw [hm5.2.2.1]; exact hrigid hr)⟩
    · refine ⟨fun k hk1 hk8 => (hs5_vs _).mpr ⟨hk1, hk8⟩,
        fun j hj7 => (hs5_vs _).mpr hj7,
        fun i htd => (hs5_vs _).mpr (by rwa [← hm5.1]),
        fun h0 hh' h23 => ⟨fun _ _ _ _ => (hs5_vs _).mpr ⟨by omega, by omega, Or.inr (by rw [← hm5.1, hh']; rfl)⟩,
          fun _ _ _ _ => (hs5_vs _).mpr ⟨by omega, by omega, Or.inr (hm5.1.symm.trans hh')⟩⟩,
        fun hr => ⟨hrig_r3 (hm5.2.2.2.2.2.2.1 ▸ hr), (by
          have hh2 := (hrigid_spec (hm5.2.2.2.2.2.2.1 ▸ hr)).1
          exact (hs5_vs _).mpr ⟨by omega, by omega, Or.inr hh2⟩)⟩⟩
    · intro L R hfr
      have hfr' : fr = some (L, R) := hm5.2.2.1.symm.trans hfr
      refine ⟨fun k hLk hkR => (getCoord_eq_some_iff hB5.v2c_nodup_fst _ _).mpr
          (hv2c_mono5 _ _ ((h4.2.2 _ _).mpr ⟨L, R, hfr', Or.inl ⟨k, hLk, hkR, rfl, rfl⟩⟩)),
        fun j hLj hjR => (getCoord_eq_some_iff hB5.v2c_nodup_fst _ _).mpr
          (hv2c_mono5 _ _ ((h4.2.2 _ _).mpr ⟨L, R, hfr', Or.inr (Or.inl ⟨j, hLj, hjR, rfl, rfl⟩)⟩)),
        fun i htd hLi hiR => (getCoord_eq_some_iff hB5.v2c_nodup_fst _ _).mpr
          (hv2c_mono5 _ _ ((h4.2.2 _ _).mpr ⟨L, R, hfr', Or.inr (Or.inr ⟨i, hm5.1 ▸ htd, hLi, hiR, rfl, rfl⟩)⟩))⟩
    · intro u i huv huRS _
      rcases hrs_t5 u i huv huRS with h1' | h2'; exact Or.inl h1'; exact Or.inr (Or.inl h2')
  -- Build `EssentialEdges B (defaultD2 B) s5`
  have hEss5 : EssentialEdges B (defaultD2 B) s5 := by
    have hsr_some : ∀ h0, h = some h0 → (h0 = 2 ∨ h0 = 3) → srAdj.isSome = true := by
      cases b <;> simp [h, srAdj, bucketSpec]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `q_nbs`
      intro i h1i hi5
      have hp := h1.2.2.2.2.1.2.2.1 i (by omega)
      have hq := h1.2.2.2.2.1.2.2.2.1
      have hrs := h1.2.2.2.2.1.2.2.2.2 i h1i hi5
      refine ⟨(hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp.2.1),
        (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp.2.2),
        fun hzi => (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hq i h1i (by omega) (hm5.2.1 ▸ hzi))),
        fun hzip1 => hs1_to_s5 _ _ (hq (i + 1) (by omega) (by omega) (hm5.2.1 ▸ hzip1)),
        ⟨sName h i, hs1_to_s5 _ _ hrs.2, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_sName B fr _ h1i hi5⟩,
        ⟨rName h i, hs1_to_s5 _ _ hrs.1, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_rName B fr _ h1i hi5⟩⟩
    · -- `q6_nbs`
      have hp6 := h1.2.2.2.2.1.2.2.1 6 (by omega)
      have hq := h1.2.2.2.2.1.2.2.2.1
      refine ⟨(hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp6.2.1),
        (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp6.2.2),
        fun hz6 => (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hq 6 (by omega) (by omega) (hm5.2.1 ▸ hz6))),
        fun hz7 => hs1_to_s5 _ _ (hq 7 (by omega) (by omega) (hm5.2.1 ▸ hz7))⟩
    · -- `t_nbs`
      intro i htd
      have htd' : isTDef h i = true := hm5.1 ▸ htd
      have ⟨hi1, hi4, hnb⟩ := (isTDef_iff h i).mp htd'
      have hnb' : B.hOpt ≠ some i := hh_eq ▸ hnb
      have hrs_i := h1.2.2.2.2.1.2.2.2.2 i hi1 (by omega)
      have hrs_ip1 := h1.2.2.2.2.1.2.2.2.2 (i + 1) (by omega) (by omega)
      have hsn_eq : sName h i = .t i := by
        unfold sName; rw [ite_eq_right (by simp; omega), ite_eq_right (by simp [hnb])]
      have hrn_eq : rName h (i + 1) = .t i := by
        unfold rName; rw [ite_eq_right (by simp; omega), show i + 1 - 1 = i by omega, ite_eq_right (by simp [hnb])]
      have ht_e := h2.2.2.2.2.2.1 i htd'
      refine ⟨(hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hsn_eq ▸ hrs_i.2)),
        (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hrn_eq ▸ hrs_ip1.1)), ?_, ?_⟩
      · -- `dist (B.tPt i) (B.rPt i) = 1 → ∃ wr, ...`
        intro hdist
        by_cases htm : isTDef h (i - 1) = true
        · have htm' := (isTDef_iff h (i - 1)).mp htm
          have hr_eq : B.rPt i = B.tPt (i - 1) := by
            have := (B.nonbreak_eq_tPt (i := i - 1) htm'.1 htm'.2.1 (hh_eq ▸ htm'.2.2)).2
            rw [show i - 1 + 1 = i by omega] at this; exact this
          have hdist' : dist (B.tPt (i - 1)) (B.tPt (i - 1 + 1)) = 1 := by
            rw [show i - 1 + 1 = i by omega, dist_comm, ← hr_eq]; exact hdist
          have ⟨hτ1, hτ2⟩ := (dist_t_succ_eq_one_iff B.A (i := i - 1) (by omega)).mp hdist'
          rw [show i - 1 + 1 = i by omega] at hτ1
          rw [show i - 1 + 2 = i + 1 by omega] at hτ2
          have hzi : z0 z i = true := hz ▸ (B.z0_iff i (by omega) (by omega)).mpr hτ1
          have hzip1 : z0 z (i + 1) = true := hz ▸ (B.z0_iff (i + 1) (by omega) (by omega)).mpr hτ2
          have h4e : s4.hasEdge (.t (i - 1)) (.t i) = true := by rw [hs4_he]; exact ht_e.1 htm hzi hzip1
          have h5e : s5.hasEdge (.t (i - 1)) (.t i) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, _, _, ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩⟩
            · exact h5
            · cases h
            · cases h
            · cases h
            · cases h
          exact ⟨.t (i - 1), (hasEdge_symm s5 _ _).trans h5e, by simp [canonicalEmb, ← hh_eq, htm, hr_eq]⟩
        · have htm_f : isTDef h (i - 1) = false := by cases hc : isTDef h (i - 1); rfl; exact (htm hc).elim
          have hrn_r : rName h i = .r i := by
            unfold rName; by_cases hi1' : i = 1
            · rw [hi1']; simp
            · rw [ite_eq_right (by simp [hi1'])]
              have hbrk : h = some (i - 1) := by
                by_contra hnb'; exact htm ((isTDef_iff h (i - 1)).mpr ⟨by omega, by omega, hnb'⟩)
              simp [hbrk]
          have h4e : s4.hasEdge (rName h i) (.t i) = true := by rw [hs4_he]; exact ht_e.2.1 htm_f
          have h5e : s5.hasEdge (rName h i) (.t i) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, hh', h23, ⟨heLf, ⟨h', _⟩ | ⟨_, h'⟩⟩ | ⟨heRf, ⟨h', hi'⟩ | ⟨hi', h'⟩⟩⟩
            · exact h5
            · exfalso; rw [hrn_r] at h'; cases h'
            · exfalso; cases h'
            · exfalso; injection hi' with hi_eq; subst hi_eq
              have heq_f := hb.heR h0 false hh' heRf
              have hd_ne : dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) ≠ 1 := fun hd => by cases heq_f.mpr hd
              exact hd_ne (by rw [dist_comm]; exact hdist)
            · exfalso; rw [hrn_r] at hi'; cases hi'
          exact ⟨rName h i, (hasEdge_symm s5 _ _).trans h5e, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_rName B fr _ hi1 (by omega)⟩
      · -- `dist (B.tPt i) (B.sPt (i + 1)) = 1 → ∃ ws, ...`
        intro hdist
        by_cases htp : isTDef h (i + 1) = true
        · have htp' := (isTDef_iff h (i + 1)).mp htp
          have hs_eq : B.sPt (i + 1) = B.tPt (i + 1) :=
            (B.nonbreak_eq_tPt (i := i + 1) htp'.1 htp'.2.1 (hh_eq ▸ htp'.2.2)).1
          have hdist' : dist (B.tPt i) (B.tPt (i + 1)) = 1 := by rw [← hs_eq]; exact hdist
          have ⟨hτ1, hτ2⟩ := (dist_t_succ_eq_one_iff B.A (i := i) (by omega)).mp hdist'
          have hz1 : z0 z (i + 1) = true := hz ▸ (B.z0_iff (i + 1) (by omega) (by omega)).mpr hτ1
          have hz2 : z0 z (i + 2) = true := hz ▸ (B.z0_iff (i + 2) (by omega) (by omega)).mpr hτ2
          have h4e : s4.hasEdge (.t i) (.t (i + 1)) = true := by rw [hs4_he]; exact ht_e.2.2.1 htp hz1 hz2
          have h5e : s5.hasEdge (.t i) (.t (i + 1)) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, _, _, ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩⟩
            · exact h5
            · cases h
            · cases h
            · cases h
            · cases h
          exact ⟨.t (i + 1), h5e, by simp [canonicalEmb, ← hh_eq, htp, hs_eq]⟩
        · have htp_f : isTDef h (i + 1) = false := by cases hc : isTDef h (i + 1); rfl; exact (htp hc).elim
          have hsn_s : sName h (i + 1) = .s (i + 1) := by
            unfold sName; by_cases hi4' : i = 4
            · rw [hi4']; simp
            · rw [ite_eq_right (by simp; omega)]
              have hbrk : h = some (i + 1) := by
                by_contra hnb'; exact htp ((isTDef_iff h (i + 1)).mpr ⟨by omega, by omega, hnb'⟩)
              simp [hbrk]
          have h4e : s4.hasEdge (.t i) (sName h (i + 1)) = true := by rw [hs4_he]; exact ht_e.2.2.2 htp_f
          have h5e : s5.hasEdge (.t i) (sName h (i + 1)) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, hh', h23, ⟨heLf, ⟨h', _⟩ | ⟨hi', h'⟩⟩ | ⟨heRf, ⟨h', _⟩ | ⟨_, h'⟩⟩⟩
            · exact h5
            · exfalso; cases h'
            · exfalso; injection hi' with hi_eq
              have hi_eq' : i + 1 = h0 := by omega
              have heq_f := hb.heL h0 false hh' heLf
              have hd_ne : dist (B.sPt h0) (B.tPt (h0 - 1)) ≠ 1 := fun hd => by cases heq_f.mpr hd
              exact hd_ne (by rw [← hi_eq', show i + 1 - 1 = i by omega, dist_comm]; exact hdist)
            · exfalso; cases h'
            · exfalso; rw [hsn_s] at h'; cases h'
          exact ⟨sName h (i + 1), h5e, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_sName B fr _ (by omega) (by omega)⟩
    · -- `brk_nbs`
      intro h0 hh' h23
      have hh0 : h = some h0 := hm5.1.symm.trans hh'
      obtain ⟨sr, hsr_eq⟩ := Option.isSome_iff_exists.mp (hsr_some h0 hh0 h23)
      have hreq := hreq5 h0 sr hh0 hsr_eq h23
      have hsn : sName h h0 = .s h0 := by unfold sName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [hh0])]
      have hrn : rName h (h0 + 1) = .r (h0 + 1) := by
        unfold rName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [show h0 + 1 - 1 = h0 by omega, hh0])]
      have hq_sh := hsn ▸ (h1.2.2.2.2.1.2.2.2.2 h0 (by omega) (by omega)).2
      have hq_rh := hrn ▸ (h1.2.2.2.2.1.2.2.2.2 (h0 + 1) (by omega) (by omega)).1
      refine ⟨⟨.s h0, (hs5_vs _).mpr ⟨by omega, by omega, Or.inr hh0⟩,
          by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega],
          (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_sh),
          fun hd => hreq.1 (fun heLf => by have := (hb.heL h0 false hh0 heLf).mpr hd; cases this),
          fun hd => ⟨.r (h0 + 1), hreq.2.2 ((hb.hsr h0 sr hh0 hsr_eq).mpr hd),
            by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]⟩⟩,
        ⟨.r (h0 + 1), (hs5_vs _).mpr ⟨by omega, by omega, Or.inr (by rw [hh0]; rfl)⟩,
          by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega],
          (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_rh),
          fun hd => hreq.2.1 (fun heRf => by have := (hb.heR h0 false hh0 heRf).mpr hd; cases this),
          fun hd => ⟨.s h0, (hasEdge_symm s5 _ _).trans (hreq.2.2 ((hb.hsr h0 sr hh0 hsr_eq).mpr hd)),
            by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]⟩⟩⟩
    · -- `d2_edges` (all flags `false`)
      refine ⟨fun hc => (by cases hm5.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc)⟩
  -- Build `GeoInv B b (defaultD2 B) s5`
  refine ⟨hb, hStruct5, ⟨hm5.1, hm5.2.1.trans hz, hm5.2.2.2.1, hm5.2.2.2.2.1, hm5.2.2.2.2.2.1, hm5.2.2.2.2.2.2.1⟩,
    fun L R hfr => hfr_sound L R (hm5.2.2.1.symm.trans hfr),
    ⟨fun hc => (by cases hm5.2.2.2.2.2.2.2.2.1.symm.trans hc),
     fun hc => (by cases hm5.2.2.2.2.2.2.2.1.symm.trans hc),
     fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
     fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc)⟩,
    ?_, ?_, ?_, hEss5⟩
  · -- `verts_mem`
    intro u hu; have hbv := (hs5_vs u).mp hu
    cases u with
    | p k => dsimp only [BaseValidVId] at hbv; exact ⟨B.pPt k, pPt_mem B.A hbv.1 hbv.2, by simp [canonicalEmb, hbv.1, hbv.2]⟩
    | q j => dsimp only [BaseValidVId] at hbv; exact ⟨B.qPt j, qPt_mem B.A hbv, by simp [canonicalEmb, hbv]⟩
    | t i =>
      dsimp only [BaseValidVId] at hbv
      have hi := (isTDef_iff h i).mp hbv
      exact ⟨B.tPt i, B.tPt_mem_of_nonbreak hi.1 hi.2.1 (hh_eq ▸ hi.2.2), by simp [canonicalEmb, ← hh_eq, hbv]⟩
    | r i => dsimp only [BaseValidVId] at hbv; exact ⟨B.rPt i, B.rPt_mem hbv.1 hbv.2.1, by simp [canonicalEmb, hbv.1, hbv.2.1]⟩
    | s i => dsimp only [BaseValidVId] at hbv; exact ⟨B.sPt i, B.sPt_mem hbv.1 hbv.2.1, by simp [canonicalEmb, hbv.1, hbv.2.1]⟩
    | lat _ _ => cases hbv
    | d2 _ => cases hbv
  · -- `edge_spec`
    intro u v huv; rw [hm5.2.2.1]; exact hedge_spec5 u v huv
  · -- `ext_bound`
    intro u x husel huemb
    have huv : s5.hasVert u = true := hB5.sel_sub u husel
    have hbv : BaseValidVId h u := (hs5_vs u).mp huv
    have hmem_nb : ∀ w, s5.hasEdge u w = true → ∀ y, canonicalEmb B fr (defaultD2 B) w = some y →
        y ∈ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors u) := by
      intro w hw y hy
      rw [hm5.2.2.1, mem_embedVOf]
      exact ⟨w, (mem_neighbors_iff s5 u w).mpr hw, hy⟩
    cases u with
    | p k =>
      dsimp only [BaseValidVId] at hbv
      have hk_x : x = B.pPt k := by simp [canonicalEmb, hbv.1, hbv.2] at huemb; exact huemb.symm
      subst hk_x
      have hne8 : k ≠ 8 := by
        intro heq; subst heq; exact (hStruct5.sel_valid (.p 8) husel).1 rfl
      have hext_p : s5.getExt (.p k) = s1.getExt (.p k) := by
        rw [hext5 _ huv, ite_eq_right (by rintro ⟨_, _, _, _, _, h | h⟩ <;> cases h), hs4_ge, h2.2.2.1 (.p k) rfl]
      by_cases hm1 : k = -1
      · subst hm1
        rw [hext_p, h1.2.2.2.1.1]
        obtain ⟨U, hU_card, hU_sub⟩ := B.A.pm1_nb_decomp
        have hsub : unitNbs M.X (B.pPt (-1)) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.p (-1))) ⊆ U := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          have hy' : y ∈ unitNbs M.X (B.A.p 0) := by simpa [pPt] using hy.1
          have hmem := hU_sub hy'
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with (rfl | rfl) | hU
          · exfalso; apply hy.2
            exact hmem_nb (.p 0) (hs1_to_s5 _ _ h1.2.2.2.2.1.1) (B.pPt 0) (by simp [canonicalEmb])
          · exfalso; apply hy.2
            exact hmem_nb (.q 0) (hs1_to_s5 _ _ h1.2.2.2.2.1.2.1) (B.qPt 0) (by simp [canonicalEmb])
          · exact hU
        exact (Finset.card_le_card hsub).trans hU_card
      · have hk07 : k.toNat ≤ 7 ∧ (k.toNat : Int) = k := by omega
        have hk_ext0 : s1.getExt (.p k) = 0 := by
          rw [← hk07.2]; exact h1.2.2.2.1.2.1 k.toNat hk07.1
        rw [hext_p, hk_ext0]
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        by_cases hk0 : k.toNat = 0
        · have hk_zero : k = 0 := by omega
          subst hk_zero
          rw [unitNbs_p0 B.A]
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hmem_nb (.p (-1)) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ h1.2.2.2.2.1.1)) _ (by simp [canonicalEmb])
          · exact hmem_nb (.p 1) (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).1) _ (by simp [canonicalEmb])
          · exact hmem_nb (.q 0) (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).2.1) _ (by simp [canonicalEmb])
        · have hkn_le : k.toNat ≤ 7 := hk07.1
          have hkn_eq : (k.toNat : Int) = k := hk07.2
          have hprev := h1.2.2.2.2.1.2.2.1 (k.toNat - 1) (by omega)
          have hcurr := h1.2.2.2.2.1.2.2.1 k.toNat hkn_le
          have hsucc_eq : Int.ofNat (k.toNat - 1 + 1) = k := by change ((k.toNat - 1 + 1 : Nat) : Int) = k; omega
          have hm_bnd : (-1 : Int) ≤ ((k.toNat - 1 : Nat) : Int) ∧ ((k.toNat - 1 : Nat) : Int) ≤ 8 := by omega
          have hp_bnd : (-1 : Int) ≤ ((k.toNat + 1 : Nat) : Int) ∧ ((k.toNat + 1 : Nat) : Int) ≤ 8 := by omega
          rw [← hkn_eq, unitNbs_pi B.A (by omega : 1 ≤ k.toNat) hkn_le]
          rw [← hkn_eq] at hmem_nb
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hmem_nb (.p ((k.toNat - 1 : Nat) : Int))
              ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (by rw [hsucc_eq, ← hkn_eq] at hprev; exact hprev.1)))
              (B.pPt ((k.toNat - 1 : Nat) : Int)) (by simp [canonicalEmb, hm_bnd])
          · exact hmem_nb (.p ((k.toNat + 1 : Nat) : Int))
              (hs1_to_s5 _ _ hcurr.1) (B.pPt ((k.toNat + 1 : Nat) : Int))
              (by simp only [canonicalEmb, hp_bnd, and_self, ↓reduceIte])
          · exact hmem_nb (.q (k.toNat - 1))
              (hs1_to_s5 _ _ (by rw [hsucc_eq, ← hkn_eq] at hprev; exact hprev.2.2))
              (B.qPt (k.toNat - 1)) (by simp [canonicalEmb, show k.toNat - 1 ≤ 7 by omega])
          · exact hmem_nb (.q k.toNat)
              (hs1_to_s5 _ _ hcurr.2.1) (B.qPt k.toNat) (by simp [canonicalEmb, hkn_le])
    | q j =>
      dsimp only [BaseValidVId] at hbv
      have hj_x : x = B.qPt j := by simp [canonicalEmb, hbv] at huemb; exact huemb.symm
      subst hj_x
      have hne7 : j ≠ 7 := fun heq => (hStruct5.sel_valid (.q 7) (heq ▸ husel)).2.1 rfl
      have hext_q : s5.getExt (.q j) = s1.getExt (.q j) := by
        rw [hext5 _ huv, ite_eq_right (by rintro ⟨_, _, _, _, _, h | h⟩ <;> cases h), hs4_ge, h2.2.2.1 (.q j) rfl]
      by_cases hj0 : j = 0
      · subst hj0
        rw [hext_q, h1.2.2.2.1.2.2.1]
        have hp0 := hmem_nb (.p 0) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).2.1))
          (B.pPt 0) (by simp [canonicalEmb])
        have hp1 := hmem_nb (.p 1) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).2.2))
          (B.pPt 1) (by simp [canonicalEmb])
        have hsub : {B.pPt 0, B.pPt 1} ⊆ unitNbs M.X (B.qPt 0) ∩ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 0)) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [Finset.mem_inter]
          rcases hy with rfl | rfl
          · exact ⟨Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), by rw [dist_comm]; exact (qPt_dists B.A (by omega : 0 ≤ 7)).1⟩, hp0⟩
          · exact ⟨Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), by rw [dist_comm]; exact (qPt_dists B.A (by omega : 0 ≤ 7)).2⟩, hp1⟩
        have hne01 : B.pPt 0 ≠ B.pPt 1 := fun heq => by
          have hd := pPt_edge_dist B.A (by omega : 0 ≤ 7); change dist (B.pPt 0) (B.pPt 1) = 1 at hd
          rw [heq, dist_self] at hd; linarith
        have hcard2 : 2 ≤ (unitNbs M.X (B.qPt 0) ∩ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 0))).card := by
          calc 2 = ({B.pPt 0, B.pPt 1} : Finset Plane).card := (Finset.card_pair hne01).symm
            _ ≤ _ := Finset.card_le_card hsub
        have hdeg6 : (unitNbs M.X (B.qPt 0)).card ≤ 6 := M.deg_le_six (qPt_mem B.A (by omega : 0 ≤ 7))
        have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X (B.qPt 0))
          (embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 0)))
        omega
      · by_cases hj6 : j = 6
        · subst hj6
          rw [hext_q, h1.2.2.2.1.2.2.2.2.1]
          have hsub : unitNbs M.X (B.qPt 6) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 6)) ⊆ outNbs B.A 6 := by
            intro y hy; rw [Finset.mem_sdiff] at hy
            refine Finset.mem_filter.mpr ⟨hy.1, ?_, ?_, ?_, ?_⟩
            · rintro rfl; exact hy.2 (hmem_nb (.p 6) hEss5.q6_nbs.1 _ (by simp [canonicalEmb]))
            · rintro rfl; exact hy.2 (hmem_nb (.p 7) hEss5.q6_nbs.2.1 _ (by simp [canonicalEmb]))
            · rintro rfl
              have hτ6 : B.tau1 6 = 0 := (dist_q_prev_eq_one_iff B.A (i := 6) (by omega) (by omega)).mp
                (by rw [dist_comm]; exact (Finset.mem_filter.mp hy.1).2)
              have hz6 : z0 s5.z 6 = true := by rw [hm5.2.1, hz]; exact (B.z0_iff 6 (by omega) (by omega)).mpr hτ6
              exact hy.2 (hmem_nb (.q 5) (hEss5.q6_nbs.2.2.1 hz6) _ (by simp [canonicalEmb]))
            · rintro rfl
              have hτ7 : B.tau1 7 = 0 := (dist_q_prev_eq_one_iff B.A (i := 7) (by omega) (by omega)).mp
                (Finset.mem_filter.mp hy.1).2
              have hz7 : z0 s5.z 7 = true := by rw [hm5.2.1, hz]; exact (B.z0_iff 7 (by omega) (by omega)).mpr hτ7
              exact hy.2 (hmem_nb (.q 7) (hEss5.q6_nbs.2.2.2 hz7) _ (by simp [canonicalEmb]))
          exact (Finset.card_le_card hsub).trans (outNbs_card_le_two B.A (by omega) (by omega))
        · have hj15 : 1 ≤ j ∧ j ≤ 5 := by omega
          rw [hext_q, h1.2.2.2.1.2.2.2.1 j hj15.1 hj15.2]
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro y hy
          have hqn := hEss5.q_nbs j hj15.1 hj15.2
          by_cases hp1 : y = B.pPt (j : Int)
          · subst hp1; exact hmem_nb (.p (j : Int)) hqn.1 _ (by simp [canonicalEmb]; omega)
          by_cases hp2 : y = B.pPt ((j + 1 : Nat) : Int)
          · subst hp2; exact hmem_nb (.p ((j + 1 : Nat) : Int)) hqn.2.1 _ (by simp [canonicalEmb]; omega)
          by_cases hqm : y = B.qPt (j - 1)
          · subst hqm
            have hτ := (dist_q_prev_eq_one_iff B.A (i := j) hj15.1 (by omega)).mp
              (by rw [dist_comm]; exact (Finset.mem_filter.mp hy).2)
            have hzj : z0 s5.z j = true := by rw [hm5.2.1, hz]; exact (B.z0_iff j hj15.1 (by omega)).mpr hτ
            exact hmem_nb (.q (j - 1)) (hqn.2.2.1 hzj) _ (by simp [canonicalEmb]; omega)
          by_cases hqp : y = B.qPt (j + 1)
          · subst hqp
            have hτ := (dist_q_prev_eq_one_iff B.A (i := j + 1) (by omega) (by omega)).mp
              (by simpa [show j + 1 - 1 = j by omega] using (Finset.mem_filter.mp hy).2)
            have hzp : z0 s5.z (j + 1) = true := by rw [hm5.2.1, hz]; exact (B.z0_iff (j + 1) (by omega) (by omega)).mpr hτ
            exact hmem_nb (.q (j + 1)) (hqn.2.2.2.1 hzp) _ (by simp [canonicalEmb]; omega)
          have hout : y ∈ outNbs B.A j := Finset.mem_filter.mpr ⟨hy, hp1, hp2, hqm, hqp⟩
          have heq_out := B.outNbs_eq ⟨j - 1, by omega⟩
          rw [show j - 1 + 1 = j by omega] at heq_out
          rw [heq_out, ← B.sPt_eq hj15.1 hj15.2, ← B.rPt_eq hj15.1 hj15.2] at hout
          simp only [Finset.mem_insert, Finset.mem_singleton] at hout
          rcases hout with rfl | rfl
          · obtain ⟨ws, hws_e, hws_emb⟩ := hqn.2.2.2.2.1
            exact hmem_nb ws hws_e _ (hm5.2.2.1 ▸ hws_emb)
          · obtain ⟨wr, hwr_e, hwr_emb⟩ := hqn.2.2.2.2.2
            exact hmem_nb wr hwr_e _ (hm5.2.2.1 ▸ hwr_emb)
    | t i =>
      dsimp only [BaseValidVId] at hbv
      have hi := (isTDef_iff h i).mp hbv
      have hx : x = B.tPt i := by simp [canonicalEmb, ← hh_eq, hbv] at huemb; exact huemb.symm
      subst hx
      have hext_t : s5.getExt (.t i) = 2 := by
        rw [hext5 _ huv, ite_eq_right (by rintro ⟨_, _, _, _, _, h | h⟩ <;> cases h), hs4_ge, h2.2.2.2.1 i hbv]
      rw [hext_t]
      have htn := hEss5.t_nbs i (hm5.1.symm ▸ hbv)
      have hsub : unitNbs M.X (B.tPt i) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.t i)) ⊆
          unitNbs M.X (B.tPt i) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} := by
        intro y hy; rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hy.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 (hmem_nb (.q i) htn.1 _ (by simp [canonicalEmb]; omega))
        · rintro rfl; exact hy.2 (hmem_nb (.q (i + 1)) htn.2.1 _ (by simp [canonicalEmb]; omega))
        · rintro rfl
          obtain ⟨wr, hwr_e, hwr_emb⟩ := htn.2.2.1 (Finset.mem_filter.mp hy.1).2
          exact hy.2 (hmem_nb wr hwr_e _ (hm5.2.2.1 ▸ hwr_emb))
        · rintro rfl
          obtain ⟨ws, hws_e, hws_emb⟩ := htn.2.2.2 (Finset.mem_filter.mp hy.1).2
          exact hy.2 (hmem_nb ws hws_e _ (hm5.2.2.1 ▸ hws_emb))
      exact (Finset.card_le_card hsub).trans (lemma_3_1_tPt_ext_le_two B hi.1 hi.2.1 (hh_eq ▸ hi.2.2))
    | s h0 =>
      have ⟨hh0, h23⟩ := (hStruct5.sel_valid (.s h0) husel).2.2.2 h0 rfl
      have hh0' : h = some h0 := hm5.1.symm.trans hh0
      have hsr_some : srAdj.isSome = true := by
        dsimp only [h, srAdj] at hh0' ⊢
        cases b <;> simp [bucketSpec] at hh0' ⊢ <;> omega
      obtain ⟨sr, hsr_eq⟩ := Option.isSome_iff_exists.mp hsr_some
      have hx : x = B.sPt h0 := by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega] at huemb; exact huemb.symm
      subst hx
      have hext_s : s5.getExt (.s h0) = 2 := by
        rw [hext5 _ huv, ite_eq_left ⟨h0, sr, hh0', hsr_eq, h23, Or.inl rfl⟩]
      rw [hext_s]
      have hreq := hreq5 h0 sr hh0' hsr_eq h23
      have hsn : sName h h0 = .s h0 := by unfold sName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [hh0'])]
      have hq_sh := hsn ▸ (h1.2.2.2.2.1.2.2.2.2 h0 (by omega) (by omega)).2
      have hsub : unitNbs M.X (B.sPt h0) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.s h0)) ⊆
          unitNbs M.X (B.sPt h0) \ {B.qPt h0, B.tPt (h0 - 1), B.rPt (h0 + 1)} := by
        intro y hy; rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hy.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 (hmem_nb (.q h0) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_sh)) _ (by simp [canonicalEmb]; omega))
        · rintro rfl
          have hd := (Finset.mem_filter.mp hy.1).2
          have he := hreq.1 (fun heLf => by have := (hb.heL h0 false hh0' heLf).mpr hd; cases this)
          have htdL : isTDef B.hOpt (h0 - 1) = true := (isTDef_iff B.hOpt (h0 - 1)).mpr ⟨by omega, by omega, by rw [← hh_eq, hh0']; intro h'; injection h' with h''; omega⟩
          exact hy.2 (hmem_nb (.t (h0 - 1)) he _ (by simp [canonicalEmb, htdL]))
        · rintro rfl
          have hd := (Finset.mem_filter.mp hy.1).2
          have he := hreq.2.2 ((hb.hsr h0 sr hh0' hsr_eq).mpr hd)
          exact hy.2 (hmem_nb (.r (h0 + 1)) he _ (by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]))
      exact (Finset.card_le_card hsub).trans (lemma_3_2_sh_ext_le_two B h23 (hb.hh.trans hh0'))
    | r h1' =>
      have ⟨hh0, h23⟩ := (hStruct5.sel_valid (.r h1') husel).2.2.1 h1' rfl
      set h0 := h1' - 1
      have hh1_eq : h1' = h0 + 1 := by omega
      have hh0' : h = some h0 := hm5.1.symm.trans hh0
      have hsr_some : srAdj.isSome = true := by
        dsimp only [h, srAdj] at hh0' ⊢
        cases b <;> simp [bucketSpec] at hh0' ⊢ <;> omega
      obtain ⟨sr, hsr_eq⟩ := Option.isSome_iff_exists.mp hsr_some
      have hx : x = B.rPt (h0 + 1) := by rw [hh1_eq] at huemb; simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega] at huemb; exact huemb.symm
      subst hx
      have hext_r : s5.getExt (.r h1') = 2 := by
        rw [hext5 _ huv, ite_eq_left ⟨h0, sr, hh0', hsr_eq, h23, Or.inr (by rw [hh1_eq])⟩]
      rw [hext_r, hh1_eq]
      rw [hh1_eq] at hmem_nb
      have hreq := hreq5 h0 sr hh0' hsr_eq h23
      have hrn : rName h (h0 + 1) = .r (h0 + 1) := by
        unfold rName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [show h0 + 1 - 1 = h0 by omega, hh0'])]
      have hq_rh := hrn ▸ (h1.2.2.2.2.1.2.2.2.2 (h0 + 1) (by omega) (by omega)).1
      have hsub : unitNbs M.X (B.rPt (h0 + 1)) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.r (h0 + 1))) ⊆
          unitNbs M.X (B.rPt (h0 + 1)) \ {B.qPt (h0 + 1), B.tPt (h0 + 1), B.sPt h0} := by
        intro y hy; rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hy.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 (hmem_nb (.q (h0 + 1)) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_rh)) _ (by simp [canonicalEmb]; omega))
        · rintro rfl
          have hd := (Finset.mem_filter.mp hy.1).2
          have he := hreq.2.1 (fun heRf => by have := (hb.heR h0 false hh0' heRf).mpr hd; cases this)
          have htdR : isTDef B.hOpt (h0 + 1) = true := (isTDef_iff B.hOpt (h0 + 1)).mpr ⟨by omega, by omega, by rw [← hh_eq, hh0']; intro h'; injection h' with h''; omega⟩
          exact hy.2 (hmem_nb (.t (h0 + 1)) he _ (by simp [canonicalEmb, htdR]))
        · rintro rfl
          have hd : dist (B.sPt h0) (B.rPt (h0 + 1)) = 1 := by rw [dist_comm]; exact (Finset.mem_filter.mp hy.1).2
          have he := (hasEdge_symm s5 _ _).trans (hreq.2.2 ((hb.hsr h0 sr hh0' hsr_eq).mpr hd))
          exact hy.2 (hmem_nb (.s h0) he _ (by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]))
      exact (Finset.card_le_card hsub).trans (lemma_3_2_rhp1_ext_le_two B h23 (hb.hh.trans hh0'))
    | lat _ _ => cases hbv
    | d2 _ => cases hbv

/-- Master Round-0 initialization soundness theorem: `initState` produces `ExistsPostMergeInv`. -/
theorem initState_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} {fr : Option (Nat × Nat)} {st0 : StripState}
    (hb : BucketHyp B b) (hz : z = B.zMask)
    (hrigid : (bucketSpec b).2.2.2.2 ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ fr = some (3, R))
    (hinit : StripState.initState b z fr = some st0) :
    ExistsPostMergeInv B b st0 := by
  obtain ⟨hvalid, hfr_ok, hst0_eq⟩ := initState_decomp hinit
  rw [hst0_eq]
  exact ⟨defaultD2 B, refreshAll_sound (initSt5_geoInv hb hz hvalid hfr_ok hrigid)⟩

/-! ## Section 3: Lattice-Force Step Soundness (`commitLatticeStep_sound`) -/

private lemma rigidSub_beq_iff (a b : RigidSub) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma rigidSub_bne_iff (a b : RigidSub) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private lemma edge_snd_hasVert {st : StripState} (hB : BasicInv st) {u v : VId}
    (he : st.hasEdge u v = true) : st.hasVert v = true := by
  obtain ⟨e, hm, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (hasEdge_iff st u v).mp he
  · rw [← h2]; exact (hB.edges_sub e hm).2
  · rw [← h1]; exact (hB.edges_sub e hm).1

/-- Helper: negating an Eisenstein direction stays in `eisDirs`. -/
private lemma neg_mem_eisDirs {d : Int × Int} (hd : d ∈ eisDirs) : (-d.1, -d.2) ∈ eisDirs := by
  simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Helper: adding one verified lattice site `nc` (when unoccupied) preserves `GeoInv` and grows `v2c` monotonically. -/
private lemma addLatSite_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {L R : Nat} (hfr : st.flatRun = some (L, R)) (nc : Int × Int)
    (hocc : ∃ d ∈ eisDirs, (st.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true)
    (hmem : latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X)
    (hs2 : (nc.2 = 2 ∧ allowedS2Bool st nc.1 = true) ∨ 3 ≤ nc.2)
    (hd2 : st.rigidSub ≠ .none → nc ∈ allD2LatCoords) :
    let st' := if (st.getAtCoord nc).isSome then st
               else let nm := VId.lat nc.1 nc.2
                    ((st.addVert nm 6).addSel nm).regCoord nm nc
    GeoInv B b d2 st' ∧
    (st'.h = st.h ∧ st'.z = st.z ∧ st'.flatRun = st.flatRun ∧ st'.srAdj = st.srAdj ∧
     st'.eL = st.eL ∧ st'.eR = st.eR ∧ st'.rigidSub = st.rigidSub ∧
     st'.hasY1 = st.hasY1 ∧ st'.hasWstar = st.hasWstar ∧ st'.hasX1 = st.hasX1 ∧ st'.hasY1nt = st.hasY1nt ∧
     st'.edges = st.edges) ∧
    (∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ st'.v2c) := by
  dsimp only
  by_cases hpres : (st.getAtCoord nc).isSome = true
  · rw [ite_eq_left hpres]
    exact ⟨G, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => h⟩
  · rw [ite_eq_right hpres]
    have hnone : st.getAtCoord nc = none := by
      cases h : st.getAtCoord nc; rfl; rw [h] at hpres; exact (hpres rfl).elim
    set nm := VId.lat nc.1 nc.2
    have hnot_v : st.hasVert nm = false := by
      cases hv : st.hasVert nm
      · rfl
      · exfalso
        have hgc := G.hstruct.lat_in_v2c nc.1 nc.2 hv
        have hga := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd nm nc).mp hgc
        rw [hnone] at hga; cases hga
    have hnot_v2c_w : ∀ c, (nm, c) ∉ st.v2c := fun c hm => by
      have hv := G.hstruct.v2c_sub nm c hm; rw [hnot_v] at hv; cases hv
    have hnot_v2c_c : ∀ w, (w, nc) ∉ st.v2c := fun w hm => by
      have hga := (getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd nc w).mpr hm
      rw [hnone] at hga; cases hga
    set s1 := st.addVert nm 6
    set s2 := s1.addSel nm
    set s3 := s2.regCoord nm nc
    rcases addVert_fields st nm 6 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
      hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
    rcases addSel_fields s1 nm with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
      hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_edg, hf2_ext, hf2_v2c⟩
    rcases regCoord_fields s2 nm nc with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
      hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_edg, hf3_ext⟩
    have hs2_v_eq : s2.verts = s1.verts := hf2_v
    have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
    have hs3_sel_eq : s3.sel = s2.sel := hf3_sel
    have hs1_sel_eq : s1.sel = st.sel := hf1_sel
    have hs3_ext_eq : s3.ext = s1.ext := hf3_ext.trans hf2_ext
    have hs1_v : s1.hasVert nm = true := (hasVert_addVert st nm 6 nm).mpr (Or.inl rfl)
    have hB1 : BasicInv s1 := basicInv_addVert (StructInv.toBasic G.hstruct) nm 6
    have hB2 : BasicInv s2 := basicInv_addSel hB1 hs1_v
    have hB3 : BasicInv s3 := basicInv_regCoord hB2 nc (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v)
    have hm3 : s3.h = st.h ∧ s3.z = st.z ∧ s3.flatRun = st.flatRun ∧ s3.srAdj = st.srAdj ∧
        s3.eL = st.eL ∧ s3.eR = st.eR ∧ s3.rigidSub = st.rigidSub ∧
        s3.hasY1 = st.hasY1 ∧ s3.hasWstar = st.hasWstar ∧ s3.hasX1 = st.hasX1 ∧ s3.hasY1nt = st.hasY1nt ∧
        s3.edges = st.edges :=
      ⟨hf3_h.trans (hf2_h.trans hf1_h),
       hf3_z.trans (hf2_z.trans hf1_z),
       hf3_fr.trans (hf2_fr.trans hf1_fr),
       hf3_sr.trans (hf2_sr.trans hf1_sr),
       hf3_eL.trans (hf2_eL.trans hf1_eL),
       hf3_eR.trans (hf2_eR.trans hf1_eR),
       hf3_rig.trans (hf2_rig.trans hf1_rig),
       hf3_y1.trans (hf2_y1.trans hf1_y1),
       hf3_ws.trans (hf2_ws.trans hf1_ws),
       hf3_x1.trans (hf2_x1.trans hf1_x1),
       hf3_ynt.trans (hf2_ynt.trans hf1_ynt),
       hf3_edg.trans (hf2_edg.trans hf1_edg)⟩
    have hs3_hv : ∀ u, s3.hasVert u = true ↔ u = nm ∨ st.hasVert u = true := fun u => by
      have : s3.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs3_v_eq]
      rw [this, hasVert_addVert]
    have hs3_sel : ∀ u, s3.isSel u = true ↔ u = nm ∨ st.isSel u = true := fun u => by
      have : s3.isSel u = s2.isSel u := by simp only [StripState.isSel, hs3_sel_eq]
      rw [this, isSel_addSel]; simp only [StripState.isSel, hs1_sel_eq]
    have hs2_v2c_eq : s2.v2c = st.v2c := hf2_v2c.trans hf1_v2c
    have hs3_v2c : ∀ w c, (w, c) ∈ s3.v2c ↔ (w = nm ∧ c = nc) ∨ (w, c) ∈ st.v2c := fun w c => by
      rw [mem_v2c_regCoord, hs2_v2c_eq]
      constructor
      · rintro (h | ⟨hm, _, _⟩); exact Or.inl h; exact Or.inr hm
      · rintro (h | hm)
        · exact Or.inl h
        · exact Or.inr ⟨hm, fun heq => hnot_v2c_w c (heq ▸ hm), fun heq => hnot_v2c_c w (heq ▸ hm)⟩
    have hs3_v2c_mono : ∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ s3.v2c := fun w c hm => (hs3_v2c w c).mpr (Or.inr hm)
    have hs3_gc_mono : ∀ w c, st.getCoord w = some c → s3.getCoord w = some c := fun w c hgc =>
      (getCoord_eq_some_iff hB3.v2c_nodup_fst w c).mpr
        (hs3_v2c_mono w c ((getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w c).mp hgc))
    have hs3_ga_mono : ∀ c w, st.getAtCoord c = some w → s3.getAtCoord c = some w := fun c w hga =>
      (getAtCoord_eq_some_iff hB3.v2c_nodup_snd c w).mpr
        (hs3_v2c_mono w c ((getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd c w).mp hga))
    have hs3_ga_isSome : ∀ c, (st.getAtCoord c).isSome = true → (s3.getAtCoord c).isSome = true := fun c hs => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
      rw [hs3_ga_mono c w hw]; rfl
    have hs3_he : ∀ u v, s3.hasEdge u v = st.hasEdge u v := fun u v => by simp only [StripState.hasEdge, hm3.2.2.2.2.2.2.2.2.2.2.2]
    have hs3_nb : ∀ u, s3.neighbors u = st.neighbors u := fun u => by simp only [StripState.neighbors, hm3.2.2.2.2.2.2.2.2.2.2.2]
    have hs3_ge : ∀ u, s3.hasVert u = true → s3.getExt u = if u = nm then 6 else st.getExt u := fun u hu => by
      have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs3_v_eq] using hu
      have hge1 : s3.getExt u = s1.getExt u := by simp only [StripState.getExt, hs3_ext_eq]
      rw [hge1, getExt_addVert G.hstruct.ext_nodup G.hstruct.ext_keys nm 6 u hu1]
      by_cases hunm : u = nm
      · rw [ite_eq_left hunm, ite_eq_left hunm, ite_eq_right (by rw [hnot_v]; decide)]
      · rw [ite_eq_right hunm, ite_eq_right hunm]
    -- Build `StructInv s3`
    have hStruct3 : StructInv s3 := by
      refine ⟨hB3.verts_nodup, hB3.sel_nodup, hB3.sel_sub, hB3.edges_sub, hB3.edges_irrefl,
        hB3.ext_nodup, hB3.ext_keys, hB3.v2c_nodup_fst, hB3.v2c_nodup_snd, hB3.v2c_sub,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s hv
        rcases (hs3_hv (.lat r s)).mp hv with heq | hv0
        · dsimp only [nm] at heq; injection heq with hr hs; subst hr; subst hs
          exact (getCoord_eq_some_iff hB3.v2c_nodup_fst (.lat nc.1 nc.2) nc).mpr ((hs3_v2c _ _).mpr (Or.inl ⟨rfl, rfl⟩))
        · exact hs3_gc_mono _ _ (G.hstruct.lat_in_v2c r s hv0)
      · intro r s hv
        rcases (hs3_hv (.lat r s)).mp hv with heq | hv0
        · dsimp only [nm] at heq; injection heq with hr hs; subst hr; subst hs
          obtain ⟨d, hd, hsome⟩ := hocc
          exact ⟨d, hd, hs3_ga_isSome _ hsome⟩
        · obtain ⟨d, hd, hsome⟩ := G.hstruct.lat_has_occ r s hv0
          exact ⟨d, hd, hs3_ga_isSome _ hsome⟩
      · intro u hu
        rcases (hs3_hv u).mp hu with rfl | hu0
        · refine ⟨by rw [hm3.2.2.1, hfr]; rfl, ?_, by rw [hm3.2.2.2.2.2.2.1]; exact hd2⟩
          rcases hs2 with ⟨h2, ha⟩ | h3
          · left; exact ⟨h2, by simpa only [allowedS2Bool, hm3.2.2.1, hm3.1] using ha⟩
          · exact Or.inr h3
        · have hv0 := G.hstruct.valid_vid u hu0
          cases u <;> simp only [ValidVId, allowedS2Bool, hm3.1, hm3.2.2.1, hm3.2.2.2.2.2.2.1,
            hm3.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.2.2.1,
            hm3.2.2.2.2.2.2.2.2.2.2.1] at hv0 ⊢ <;> exact hv0
      · intro u hu
        rcases (hs3_sel u).mp hu with rfl | hu0
        · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · have hsv := G.hstruct.sel_valid u hu0
          exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm3.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm3.1]; exact hsv.2.2.2 i hi⟩
      · intro w c hm hnl
        rcases (hs3_v2c w c).mp hm with ⟨rfl, _⟩ | hm0
        · simp [nm, isLat] at hnl
        · obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm0 hnl
          refine ⟨L', R', hm3.2.2.1.trans hfr', hLR', hR7', ?_⟩
          cases w <;> simp only [hm3.1, hm3.2.2.2.2.1, hm3.2.2.2.2.2.1] at hok ⊢ <;> exact hok
      · intro r s c hm
        rcases (hs3_v2c (.lat r s) c).mp hm with ⟨heq, rfl⟩ | hm0
        · dsimp only [nm] at heq; injection heq with hr hs; subst hr; subst hs; rfl
        · exact G.hstruct.v2c_lat_self r s c hm0
      · have hd := G.hstruct.d2_flags_ok
        exact ⟨fun h => hm3.2.2.2.2.2.2.1 ▸ hd.1 (hm3.2.2.2.2.2.2.2.1 ▸ h),
          fun h => hm3.2.2.2.2.2.2.1 ▸ hd.2.1 (hm3.2.2.2.2.2.2.2.2.1 ▸ h),
          fun h => let ⟨h1, h2⟩ := hd.2.2.1 (hm3.2.2.2.2.2.2.2.2.2.1 ▸ h)
            ⟨hm3.2.2.2.2.2.2.2.2.1.trans h1, hm3.2.2.2.2.2.2.1 ▸ h2⟩,
          fun h => let ⟨h1, h2, h3⟩ := hd.2.2.2.1 (hm3.2.2.2.2.2.2.2.2.2.2.1 ▸ h)
            ⟨hm3.2.2.2.2.2.2.2.2.1.trans h1, hm3.2.2.2.2.2.2.1.trans h2, hs3_ga_isSome (0, 3) h3⟩,
          fun hr => let ⟨R', h5, h7, hf'⟩ := hd.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
            ⟨R', h5, h7, hm3.2.2.1.trans hf'⟩⟩
      · have hbp := G.hstruct.base_present
        exact ⟨fun k h1 h8 => (hs3_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
          fun j hj => (hs3_hv _).mpr (Or.inr (hbp.2.1 j hj)),
          fun i htd => (hs3_hv _).mpr (Or.inr (hbp.2.2.1 i (hm3.1 ▸ htd))),
          fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).1 L' R' (hm3.2.2.1 ▸ hfr') hR)),
            fun L' R' hfr' hL => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).2 L' R' (hm3.2.2.1 ▸ hfr') hL))⟩,
          fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
            ⟨hs3_gc_mono _ _ h1, (hs3_hv _).mpr (Or.inr h2)⟩⟩
      · intro L' R' hfr'
        have hfp := G.hstruct.flat_v2c_present L' R' (hm3.2.2.1 ▸ hfr')
        exact ⟨fun k h1 h2 => hs3_gc_mono _ _ (hfp.1 k h1 h2),
          fun j h1 h2 => hs3_gc_mono _ _ (hfp.2.1 j h1 h2),
          fun i htd h1 h2 => hs3_gc_mono _ _ (hfp.2.2 i (hm3.1 ▸ htd) h1 h2)⟩
      · intro u i huv huRS hnone'
        have hnone0 : st.getCoord u = none := by
          cases hc : st.getCoord u
          · rfl
          · have := hs3_gc_mono u _ hc; rw [hnone'] at this; cases this
        exact G.hstruct.rs_t_edge_ok u i (by rwa [← hs3_he]) huRS hnone0
    -- Build `GeoInv B b d2 s3`
    refine ⟨⟨G.hb, hStruct3,
      ⟨hm3.1.trans G.hspec.1, hm3.2.1.trans G.hspec.2.1, hm3.2.2.2.1.trans G.hspec.2.2.1,
       hm3.2.2.2.2.1.trans G.hspec.2.2.2.1, hm3.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
       hm3.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
      fun L' R' hfr' => G.hfr L' R' (hm3.2.2.1 ▸ hfr'),
      ⟨fun h => G.hd2.hwstar (hm3.2.2.2.2.2.2.2.2.1 ▸ h),
       fun h => G.hd2.hy1_ok (hm3.2.2.2.2.2.2.2.1 ▸ h),
       fun h => by
         have hx := G.hd2.hx1_ok (hm3.2.2.2.2.2.2.2.2.2.1 ▸ h)
         simpa only [hm3.2.2.2.2.2.2.1] using hx,
       fun h => G.hd2.hy1nt_ok (hm3.2.2.2.2.2.2.2.2.2.2.1 ▸ h)⟩,
      ?_, ?_, ?_, ?_⟩, hm3, hs3_v2c_mono⟩
    · -- `verts_mem`
      intro u hu
      rcases (hs3_hv u).mp hu with rfl | hu0
      · exact ⟨latPt (B.pPt (L : Int)) (B.eVec L) nc, hmem, by rw [hm3.2.2.1, hfr]; simp [nm, canonicalEmb]⟩
      · rw [hm3.2.2.1]; exact G.verts_mem u hu0
    · -- `edge_spec`
      intro u v huv
      rw [hs3_he] at huv
      rcases G.edge_spec u v huv with hdist | hspec
      · exact Or.inl (by rw [hm3.2.2.1]; exact hdist)
      · right
        have lift : ∀ (a b : VId),
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨
             (a = .d2 3 ∧ b = .lat (-1) 3)) →
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef s3.h i = true ∧ (canonicalEmb B s3.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B s3.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, s3.flatRun = some (L', R') ∧ isLat a = true ∧ s3.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨
             (a = .d2 3 ∧ b = .lat (-1) 3)) := by
          intro a b h1'
          rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl ⟨i, h1', by rw [hm3.1]; exact h2', by rw [hm3.2.2.1]; exact h3'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm3.2.2.1.trans h1', h2', hs3_gc_mono a cw h3', h4', h5'⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
        exact hspec.elim (fun h1' => Or.inl (lift u v h1')) (fun h1' => Or.inr (lift v u h1'))
    · -- `ext_bound`
      intro u x husel huemb
      have hu_v : s3.hasVert u = true := hB3.sel_sub u husel
      rw [hs3_ge u hu_v]
      rcases (hs3_sel u).mp husel with rfl | husel0
      · rw [ite_eq_left rfl]
        have hx_eq : x = latPt (B.pPt (L : Int)) (B.eVec L) nc := by
          rw [hm3.2.2.1, hfr] at huemb; simp [nm, canonicalEmb] at huemb; exact huemb.symm
        subst hx_eq
        exact (Finset.card_le_card Finset.sdiff_subset).trans (M.deg_le_six hmem)
      · have hne : u ≠ nm := fun heq => by
          have hv := G.hstruct.sel_sub u husel0; rw [heq, hnot_v] at hv; cases hv
        rw [ite_eq_right hne, hs3_nb u, hm3.2.2.1]
        exact G.ext_bound u x husel0 (hm3.2.2.1 ▸ huemb)
    · -- `hess`
      have he := G.hess
      refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
      · have hq := he.q_nbs i h1 h5
        exact ⟨(by rw [hs3_he]; exact hq.1), (by rw [hs3_he]; exact hq.2.1),
          fun hz => (by rw [hs3_he]; exact hq.2.2.1 (hm3.2.1 ▸ hz)),
          fun hz => (by rw [hs3_he]; exact hq.2.2.2.1 (hm3.2.1 ▸ hz)),
          (let ⟨ws, he1, he2⟩ := hq.2.2.2.2.1; ⟨ws, (by rw [hs3_he]; exact he1), (by rw [hm3.2.2.1]; exact he2)⟩),
          (let ⟨wr, he1, he2⟩ := hq.2.2.2.2.2; ⟨wr, (by rw [hs3_he]; exact he1), (by rw [hm3.2.2.1]; exact he2)⟩)⟩
      · have hq6 := he.q6_nbs
        exact ⟨(by rw [hs3_he]; exact hq6.1), (by rw [hs3_he]; exact hq6.2.1),
          fun hz => (by rw [hs3_he]; exact hq6.2.2.1 (hm3.2.1 ▸ hz)),
          fun hz => (by rw [hs3_he]; exact hq6.2.2.2 (hm3.2.1 ▸ hz))⟩
      · have ht := he.t_nbs i (hm3.1 ▸ htd)
        exact ⟨(by rw [hs3_he]; exact ht.1), (by rw [hs3_he]; exact ht.2.1),
          fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, (by rw [hs3_he]; exact h1), (by rw [hm3.2.2.1]; exact h2)⟩),
          fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, (by rw [hs3_he]; exact h1), (by rw [hm3.2.2.1]; exact h2)⟩)⟩
      · have hb' := he.brk_nbs h0 (hm3.1 ▸ hh') h23
        refine ⟨?_, ?_⟩
        · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
          exact ⟨ws, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1]; exact h2), (by rw [hs3_he]; exact h3),
            fun hd => (by rw [hs3_he]; exact h4 hd),
            fun hd => (let ⟨wr, e1, e2⟩ := h5 hd; ⟨wr, (by rw [hs3_he]; exact e1), (by rw [hm3.2.2.1]; exact e2)⟩)⟩
        · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
          exact ⟨wr, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1]; exact h2), (by rw [hs3_he]; exact h3),
            fun hd => (by rw [hs3_he]; exact h4 hd),
            fun hd => (let ⟨ws, e1, e2⟩ := h5 hd; ⟨ws, (by rw [hs3_he]; exact e1), (by rw [hm3.2.2.1]; exact e2)⟩)⟩
      · have hd := he.d2_edges
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · obtain ⟨h1, h2⟩ := hd.1 (hm3.2.2.2.2.2.2.2.1 ▸ h)
          exact ⟨by rw [hs3_he]; exact h1, by rw [hs3_he]; exact h2⟩
        · obtain ⟨h1, h2⟩ := hd.2.1 (hm3.2.2.2.2.2.2.2.2.1 ▸ h)
          exact ⟨by rw [hs3_he]; exact h1, by rw [hs3_he]; exact h2⟩
        · obtain ⟨h1, h2⟩ := hd.2.2.1 (hm3.2.2.2.2.2.2.2.2.2.1 ▸ h)
          exact ⟨by rw [hs3_he]; exact h1, by simpa only [hm3.2.2.2.2.2.2.1, hs3_he] using h2⟩
        · rw [hs3_he]; exact hd.2.2.2 (hm3.2.2.2.2.2.2.2.2.2.2.1 ▸ h)

/-- Helper: `commitLatticeStep` preserves `GeoInv`, metadata, `edges`, and grows `v2c` monotonically. -/
private lemma commitLatticeStep_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st st' : StripState} (G : GeoInv B b d2 st)
    {L R : Nat} (hfr : st.flatRun = some (L, R))
    {miss : List (Int × Int)} {expectedAdded : List VId}
    (hmiss : ∀ nc ∈ miss,
      (∃ d ∈ eisDirs, (st.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true) ∧
      latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X ∧
      ((nc.2 = 2 ∧ allowedS2Bool st nc.1 = true) ∨ 3 ≤ nc.2) ∧
      (st.rigidSub ≠ .none → nc ∈ allD2LatCoords))
    (hcom : st.commitLatticeStep miss expectedAdded = some st') :
    GeoInv B b d2 st' ∧
    (st'.h = st.h ∧ st'.z = st.z ∧ st'.flatRun = st.flatRun ∧ st'.srAdj = st.srAdj ∧
     st'.eL = st.eL ∧ st'.eR = st.eR ∧ st'.rigidSub = st.rigidSub ∧
     st'.hasY1 = st.hasY1 ∧ st'.hasWstar = st.hasWstar ∧ st'.hasX1 = st.hasX1 ∧ st'.hasY1nt = st.hasY1nt ∧
     st'.edges = st.edges) ∧
    (∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ st'.v2c) := by
  have hfold : ∀ (l : List (Int × Int)) (s : StripState) (acc : List VId),
      GeoInv B b d2 s → s.flatRun = some (L, R) →
      (∀ nc ∈ l,
        (∃ d ∈ eisDirs, (s.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true) ∧
        latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X ∧
        ((nc.2 = 2 ∧ allowedS2Bool s nc.1 = true) ∨ 3 ≤ nc.2) ∧
        (s.rigidSub ≠ .none → nc ∈ allD2LatCoords)) →
      let r := (l.foldl (fun (p : StripState × List VId) nc =>
        if (p.1.getAtCoord nc).isSome then (p.1, p.2)
        else
          let nm := VId.lat nc.1 nc.2
          (((p.1.addVert nm 6).addSel nm).regCoord nm nc, nm :: p.2)) (s, acc)).1
      GeoInv B b d2 r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.edges = s.edges) ∧
      (∀ w c, (w, c) ∈ s.v2c → (w, c) ∈ r.v2c) := by
    intro l; induction l with
    | nil =>
      intro s _ Gs _ _
      exact ⟨Gs, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => h⟩
    | cons nc rest ih =>
      intro s acc Gs hfr_s hok
      simp only [List.foldl_cons]
      have hnc := hok nc (List.mem_cons_self ..)
      have hstep := addLatSite_geoInv Gs hfr_s nc hnc.1 hnc.2.1 hnc.2.2.1 hnc.2.2.2
      set s1 := if (s.getAtCoord nc).isSome then s else ((s.addVert (.lat nc.1 nc.2) 6).addSel (.lat nc.1 nc.2)).regCoord (.lat nc.1 nc.2) nc
      set acc1 := if (s.getAtCoord nc).isSome then acc else VId.lat nc.1 nc.2 :: acc
      have hpair_eq : (if (s.getAtCoord nc).isSome then (s, acc)
          else (((s.addVert (.lat nc.1 nc.2) 6).addSel (.lat nc.1 nc.2)).regCoord (.lat nc.1 nc.2) nc, VId.lat nc.1 nc.2 :: acc)) = (s1, acc1) := by
        dsimp only [s1, acc1]; split_ifs <;> rfl
      rw [hpair_eq]
      have hs1_ga_isSome : ∀ c, (s.getAtCoord c).isSome = true → (s1.getAtCoord c).isSome = true := by
        intro c hs
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
        have hm := hstep.2.2 w c ((getAtCoord_eq_some_iff Gs.hstruct.v2c_nodup_snd c w).mp hw)
        rw [(getAtCoord_eq_some_iff hstep.1.hstruct.v2c_nodup_snd c w).mpr hm]; rfl
      have hih := ih s1 acc1 hstep.1 (hstep.2.1.2.2.1.trans hfr_s) (fun nc' hnc' => by
        have h' := hok nc' (List.mem_cons_of_mem nc hnc')
        refine ⟨let ⟨d, hd, hs⟩ := h'.1; ⟨d, hd, hs1_ga_isSome _ hs⟩, h'.2.1, ?_, ?_⟩
        · rcases h'.2.2.1 with ⟨h2, ha⟩ | h3
          · left; exact ⟨h2, by simpa only [allowedS2Bool, hstep.2.1.2.2.1, hstep.2.1.1] using ha⟩
          · exact Or.inr h3
        · rw [hstep.2.1.2.2.2.2.2.2.1]; exact h'.2.2.2)
      refine ⟨hih.1,
        ⟨hih.2.1.1.trans hstep.2.1.1,
         hih.2.1.2.1.trans hstep.2.1.2.1,
         hih.2.1.2.2.1.trans hstep.2.1.2.2.1,
         hih.2.1.2.2.2.1.trans hstep.2.1.2.2.2.1,
         hih.2.1.2.2.2.2.1.trans hstep.2.1.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.2.2.2.trans hstep.2.1.2.2.2.2.2.2.2.2.2.2.2⟩,
        fun w c hm => hih.2.2 w c (hstep.2.2 w c hm)⟩
  dsimp only [StripState.commitLatticeStep] at hcom
  have hres := hfold miss st [] G hfr hmiss
  cases hpair : miss.foldl (fun (p : StripState × List VId) nc =>
      if (p.1.getAtCoord nc).isSome then (p.1, p.2)
      else let nm := VId.lat nc.1 nc.2; (((p.1.addVert nm 6).addSel nm).regCoord nm nc, nm :: p.2)) (st, []) with
  | mk s_end added =>
    rw [hpair] at hcom hres
    dsimp only at hcom hres
    split_ifs at hcom with hsame
    injection hcom with heq; subst heq; exact hres

/-- **Master Lattice-Phase Soundness Theorem:**
Given `PostMergeInv B b d2 st`, if Phase A of `checkRoundWellFormed` succeeds with `some acts`
and Phase B (`commitLatticeStep` fold + `refreshAll`) succeeds with `some s1`, then:
1. Phase A of `replayRound` returns the exact same `some acts`;
2. `PostMergeInv B b d2 s1` holds! -/
theorem round_latSteps_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st s1 : StripState} (P : PostMergeInv B b d2 st)
    (latSteps : List TraceStep)
    {acts : List (List (Int × Int) × List VId)}
    (hlatWF : latSteps.foldl (fun acc step =>
      match acc, step with
      | some acts, .lattice _ atV wS wN added =>
        match st.getCoord atV, st.checkLatticeStep atV wS wN with
        | some cv, some miss =>
          let occNe := eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
          let missOk := miss.all (fun nc =>
            ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
            (st.rigidSub == .none || allD2LatCoords.elem nc))
          if occNe && missOk then some (acts ++ [(miss, added)]) else none
        | _, _ => none
      | _, _ => none) (some []) = some acts)
    (hphaseB : (if acts.isEmpty then some st
      else match acts.foldl (fun acc (p : List (Int × Int) × List VId) =>
        match acc with
        | some s => s.commitLatticeStep p.1 p.2
        | none => none) (some st) with
      | some s => some s.refreshAll
      | none => none) = some s1) :
    latSteps.foldl (fun acc step =>
      match acc, step with
      | some acts, .lattice _ atV wS wN added =>
        match st.checkLatticeStep atV wS wN with
        | some miss => some (acts ++ [(miss, added)])
        | none => none
      | _, _ => none) (some []) = some acts ∧
    PostMergeInv B b d2 s1 := by
  have G := P.hgeo
  let ActOk (p : List (Int × Int) × List VId) : Prop :=
    ∃ L R, st.flatRun = some (L, R) ∧
      ∀ nc ∈ p.1,
        (∃ d ∈ eisDirs, (st.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true) ∧
        latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X ∧
        ((nc.2 = 2 ∧ allowedS2Bool st nc.1 = true) ∨ 3 ≤ nc.2) ∧
        (st.rigidSub ≠ .none → nc ∈ allD2LatCoords)
  -- Phase A induction: WF fold succeeds ⇒ replay fold matches AND every action satisfies `ActOk`
  have hphaseA : ∀ (steps : List TraceStep) (init : List (List (Int × Int) × List VId))
      (out : List (List (Int × Int) × List VId)),
      (∀ p ∈ init, ActOk p) →
      steps.foldl (fun acc step =>
        match acc, step with
        | some acts, .lattice _ atV wS wN added =>
          match st.getCoord atV, st.checkLatticeStep atV wS wN with
          | some cv, some miss =>
            let occNe := eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
            let missOk := miss.all (fun nc =>
              ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
              (st.rigidSub == .none || allD2LatCoords.elem nc))
            if occNe && missOk then some (acts ++ [(miss, added)]) else none
          | _, _ => none
        | _, _ => none) (some init) = some out →
      steps.foldl (fun acc step =>
        match acc, step with
        | some acts, .lattice _ atV wS wN added =>
          match st.checkLatticeStep atV wS wN with
          | some miss => some (acts ++ [(miss, added)])
          | none => none
        | _, _ => none) (some init) = some out ∧
      (∀ p ∈ out, ActOk p) := by
    have hnone_wf : ∀ (steps : List TraceStep),
        steps.foldl (fun acc step =>
          match acc, step with
          | some acts, .lattice _ atV wS wN added =>
            match st.getCoord atV, st.checkLatticeStep atV wS wN with
            | some cv, some miss =>
              let occNe := eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
              let missOk := miss.all (fun nc =>
                ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
                (st.rigidSub == .none || allD2LatCoords.elem nc))
              if occNe && missOk then some (acts ++ [(miss, added)]) else none
            | _, _ => none
          | _, _ => none) none = none := by
      intro steps; induction steps with
      | nil => rfl
      | cons _ rest ih => simp only [List.foldl_cons]; exact ih
    intro steps; induction steps with
    | nil =>
      intro init out hinit heq
      simp only [List.foldl_nil, Option.some.injEq] at heq ⊢
      subst heq; exact ⟨rfl, hinit⟩
    | cons step rest ih =>
      intro init out hinit hwf
      simp only [List.foldl_cons] at hwf ⊢
      cases step with
      | lattice rd atV wS wN added =>
        dsimp only at hwf ⊢
        cases hgc : st.getCoord atV with
        | none => rw [hgc] at hwf; dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
        | some cv =>
          rw [hgc] at hwf
          cases hchk : st.checkLatticeStep atV wS wN with
          | none => rw [hchk] at hwf; dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
          | some miss =>
            rw [hchk] at hwf
            dsimp only at hwf ⊢
            by_cases hguard : (eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome) &&
                miss.all (fun nc => ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
                  (st.rigidSub == .none || allD2LatCoords.elem nc))) = true
            · rw [ite_eq_left hguard] at hwf
              -- Prove `ActOk (miss, added)` via `tight_six_forces_eisenstein_sites`!
              have hact : ActOk (miss, added) := by
                simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hguard
                obtain ⟨hocc_ne, hmiss_ok⟩ := hguard
                obtain ⟨L, R, hfr, _, _, _⟩ := geoInv_coord_emb G hgc
                have hsites := P.toDetailedSoundModel.tight_six_forces_eisenstein_sites M.hmin_openNb hchk hgc hocc_ne
                have hmiss_eq : miss = (eisDirs.filter (fun (d : Int × Int) =>
                    (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isNone)).map (fun (d : Int × Int) => (cv.1 + d.1, cv.2 + d.2)) := by
                  have hc' := hchk
                  dsimp only [StripState.checkLatticeStep] at hc'
                  rw [hgc] at hc'; dsimp only at hc'
                  split_ifs at hc'
                  exact (Option.some.inj hc').symm
                refine ⟨L, R, hfr, fun nc hnc => ?_⟩
                rw [hmiss_eq, List.mem_map] at hnc
                obtain ⟨d, hd_f, rfl⟩ := hnc
                have hd_dir : d ∈ eisDirs := (List.mem_filter.mp hd_f).1
                have hsite_d := hsites d hd_dir
                -- Identify `P.toDetailedSoundModel.origin = B.pPt L` and `.e₁ = B.eVec L`
                have horig : P.toDetailedSoundModel.origin = B.pPt (L : Int) := by
                  dsimp only [PostMergeInv.toDetailedSoundModel]; rw [hfr]
                have he1 : P.toDetailedSoundModel.e₁ = B.eVec L := by
                  dsimp only [PostMergeInv.toDetailedSoundModel]; rw [hfr]
                rw [horig, he1] at hsite_d
                have hga_cv : (st.getAtCoord cv).isSome = true := by
                  rw [(getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd atV cv).mp hgc]; rfl
                have hocc_nc : ∃ d' ∈ eisDirs, (st.getAtCoord (cv.1 + d.1 + d'.1, cv.2 + d.2 + d'.2)).isSome = true := by
                  refine ⟨(-d.1, -d.2), neg_mem_eisDirs hd_dir, ?_⟩
                  have hcv_eq : (cv.1 + d.1 + -d.1, cv.2 + d.2 + -d.2) = cv := by ext <;> omega
                  rw [hcv_eq]; exact hga_cv
                have hok_nc := hmiss_ok (cv.1 + d.1, cv.2 + d.2) (by rw [hmiss_eq]; exact List.mem_map.mpr ⟨d, hd_f, rfl⟩)
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok_nc
                refine ⟨hocc_nc, hsite_d, hok_nc.1, fun hr => ?_⟩
                rcases hok_nc.2 with hnone | helem
                · exact (hr ((rigidSub_beq_iff _ _).mp hnone)).elim
                · exact List.mem_of_elem_eq_true helem
              exact ih (init ++ [(miss, added)]) out (fun p hp => by
                rcases List.mem_append.mp hp with h1 | h2
                · exact hinit p h1
                · simp only [List.mem_singleton] at h2; subst h2; exact hact) hwf
            · rw [ite_eq_right hguard] at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2Y1 _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2Wstar _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2X1 _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2Z _ _ _ _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
  obtain ⟨hreplay_lat, hacts_ok⟩ := hphaseA latSteps [] acts (fun _ h => by cases h) hlatWF
  refine ⟨hreplay_lat, ?_⟩
  -- Phase B induction over `acts`
  by_cases hemp : acts.isEmpty = true
  · rw [ite_eq_left hemp] at hphaseB; injection hphaseB with heq; subst heq; exact P
  · rw [ite_eq_right hemp] at hphaseB
    have hnone_b : ∀ (l : List (List (Int × Int) × List VId)),
        l.foldl (fun (acc : Option StripState) (p : List (Int × Int) × List VId) =>
          match acc with | some s => s.commitLatticeStep p.1 p.2 | none => none) none = none := by
      intro l; induction l with
      | nil => rfl
      | cons _ rest ih => simp only [List.foldl_cons]; exact ih
    have hfoldB : ∀ (l : List (List (Int × Int) × List VId)) (s s_out : StripState),
        GeoInv B b d2 s →
        (s.h = st.h ∧ s.flatRun = st.flatRun ∧ s.rigidSub = st.rigidSub) →
        (∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ s.v2c) →
        (∀ p ∈ l, ActOk p) →
        l.foldl (fun acc (p : List (Int × Int) × List VId) =>
          match acc with | some s => s.commitLatticeStep p.1 p.2 | none => none) (some s) = some s_out →
        GeoInv B b d2 s_out := by
      intro l; induction l with
      | nil =>
        intro s s_out Gs _ _ _ heq
        simp only [List.foldl_nil, Option.some.injEq] at heq; subst heq; exact Gs
      | cons p rest ih =>
        intro s s_out Gs hmeta hv2c hl heq
        simp only [List.foldl_cons] at heq
        cases hcom : s.commitLatticeStep p.1 p.2 with
        | none => rw [hcom] at heq; rw [hnone_b] at heq; cases heq
        | some s_next =>
          rw [hcom] at heq
          obtain ⟨L, R, hfr_st, hnc_ok⟩ := hl p (List.mem_cons_self ..)
          have hs_ga_isSome : ∀ c, (st.getAtCoord c).isSome = true → (s.getAtCoord c).isSome = true := by
            intro c hs; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
            have hm := hv2c w c ((getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd c w).mp hw)
            rw [(getAtCoord_eq_some_iff Gs.hstruct.v2c_nodup_snd c w).mpr hm]; rfl
          have hstep := commitLatticeStep_geoInv Gs (hmeta.2.1.trans hfr_st) (fun nc hnc => by
            have h' := hnc_ok nc hnc
            refine ⟨let ⟨d, hd, hs⟩ := h'.1; ⟨d, hd, hs_ga_isSome _ hs⟩, h'.2.1, ?_, ?_⟩
            · rcases h'.2.2.1 with ⟨h2, ha⟩ | h3
              · left; exact ⟨h2, by simpa only [allowedS2Bool, hmeta.2.1, hmeta.1] using ha⟩
              · exact Or.inr h3
            · rw [hmeta.2.2]; exact h'.2.2.2) hcom
          exact ih s_next s_out hstep.1
            ⟨hstep.2.1.1.trans hmeta.1, hstep.2.1.2.2.1.trans hmeta.2.1, hstep.2.1.2.2.2.2.2.2.1.trans hmeta.2.2⟩
            (fun w c hm => hstep.2.2 w c (hv2c w c hm))
            (fun q hq => hl q (List.mem_cons_of_mem p hq)) heq
    cases hres : acts.foldl (fun acc (p : List (Int × Int) × List VId) =>
        match acc with | some s => s.commitLatticeStep p.1 p.2 | none => none) (some st) with
    | none => rw [hres] at hphaseB; cases hphaseB
    | some s_pre =>
      rw [hres] at hphaseB; injection hphaseB with hs1_eq; subst hs1_eq
      exact refreshAll_sound (hfoldB acts st s_pre G ⟨rfl, rfl, rfl⟩ (fun _ _ h => h) hacts_ok hres)

/-! ## Section 4: Lemma D2 Step Soundness (`applyD2Step_sound`) -/

/-- Helper: exact unit distances of `wStarPt B` and `x1PinPt B` under `RigidH2Cfg B`. -/
private lemma rigid_h2_wstar_x1_dists {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    dist (wStarPt B) (B.sPt 2) = 1 ∧
    dist (wStarPt B) (B.rPt 3) = 1 ∧
    dist (x1PinPt B) (B.sPt 2) = 1 ∧
    dist (x1PinPt B) (wStarPt B) = 1 := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hrot60_sq : ∀ u : Plane, (rMulC u rOmega) 0 ^ 2 + (rMulC u rOmega) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsub_rot_sq : ∀ u : Plane, (rMulC u rOmega - u) 0 ^ 2 + (rMulC u rOmega - u) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [PiLp.sub_apply, rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsr_sq : (rR3 - rS2) 0 ^ 2 + (rR3 - rS2) 1 ^ 2 = 1 := by
    have hsr_d : dist rR3 rS2 = 1 := by
      rw [← hr3, ← hs2, toFrame_dist (o := B.pPt 3) he3, dist_comm]; exact hR.2.2.2.1
    have h : dist rR3 rS2 ^ 2 = 1 := by rw [hsr_d]; norm_num
    rw [plane_dist_sq] at h; simpa only [PiLp.sub_apply] using h
  have hws_sq : dist rWstar rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rS2 = rMulC (rR3 - rS2) rOmega := by dsimp only [rWstar]; abel
    have h0 : (rWstar - rS2) 0 = (rMulC (rR3 - rS2) rOmega) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rWstar - rS2) 1 = (rMulC (rR3 - rS2) rOmega) 1 := congrArg (fun p : Plane => p 1) h
    change (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1
    rw [h0, h1, hrot60_sq, hsr_sq]
  have hwr_sq : dist rWstar rR3 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rR3 = rMulC (rR3 - rS2) rOmega - (rR3 - rS2) := by dsimp only [rWstar]; abel
    have h0 : (rWstar - rR3) 0 = (rMulC (rR3 - rS2) rOmega - (rR3 - rS2)) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rWstar - rR3) 1 = (rMulC (rR3 - rS2) rOmega - (rR3 - rS2)) 1 := congrArg (fun p : Plane => p 1) h
    change (rWstar - rR3) 0 ^ 2 + (rWstar - rR3) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hsr_sq]
  have hxs_sq : dist rX1pin rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rS2 = rMulC (rWstar - rS2) rOmega := by dsimp only [rX1pin]; abel
    have h0 : (rX1pin - rS2) 0 = (rMulC (rWstar - rS2) rOmega) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rX1pin - rS2) 1 = (rMulC (rWstar - rS2) rOmega) 1 := congrArg (fun p : Plane => p 1) h
    have hu : (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1 := by
      rw [plane_dist_sq] at hws_sq; simpa only [PiLp.sub_apply] using hws_sq
    change (rX1pin - rS2) 0 ^ 2 + (rX1pin - rS2) 1 ^ 2 = 1
    rw [h0, h1, hrot60_sq, hu]
  have hxw_sq : dist rX1pin rWstar ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rWstar = rMulC (rWstar - rS2) rOmega - (rWstar - rS2) := by dsimp only [rX1pin]; abel
    have h0 : (rX1pin - rWstar) 0 = (rMulC (rWstar - rS2) rOmega - (rWstar - rS2)) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rX1pin - rWstar) 1 = (rMulC (rWstar - rS2) rOmega - (rWstar - rS2)) 1 := congrArg (fun p : Plane => p 1) h
    have hu : (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1 := by
      rw [plane_dist_sq] at hws_sq; simpa only [PiLp.sub_apply] using hws_sq
    change (rX1pin - rWstar) 0 ^ 2 + (rX1pin - rWstar) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt, hs2]; nlinarith only [hws_sq, dist_nonneg (x := rWstar) (y := rS2)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt, hr3]; nlinarith only [hwr_sq, dist_nonneg (x := rWstar) (y := rR3)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt, hs2]; nlinarith only [hxs_sq, dist_nonneg (x := rX1pin) (y := rS2)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt, toFrame_wStarPt]; nlinarith only [hxw_sq, dist_nonneg (x := rX1pin) (y := rWstar)]

/-- Helper: in `P.toDetailedSoundModel`, `extSet u` equals `unitNbs M.X x \ embedVOf ... (st.neighbors u)`
for every `u ≠ .t 3` with `u ≠ .t 4`. -/
private lemma postMerge_extSet_eq_base {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    {u : VId} {x : Plane} (h3 : u ≠ .t 3) (h4 : u ≠ .t 4)
    (hemb : canonicalEmb B st.flatRun d2 u = some x) :
    P.toDetailedSoundModel.extSet u =
      unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
  simp only [PostMergeInv.toDetailedSoundModel, h3, h4, ↓reduceIte, hemb]
  split_ifs <;> rfl

/-- Helper: any occupied lattice coordinate `c` with `c.2 ≥ 3` is `VId.lat c.1 c.2` and embeds into `M.X`. -/
private lemma geoInv_atCoord_ge3 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {c : Int × Int} (hc : 3 ≤ c.2) (hs : (st.getAtCoord c).isSome = true) :
    ∃ L R, st.flatRun = some (L, R) ∧
      st.hasVert (.lat c.1 c.2) = true ∧
      st.getCoord (.lat c.1 c.2) = some c ∧
      latPt (B.pPt (L : Int)) (B.eVec L) c ∈ M.X := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hmem := (getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd c w).mp hw
  have hw_eq := geoInv_v2c_lat_ge3 G hmem hc
  subst hw_eq
  have hgc := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst (.lat c.1 c.2) c).mpr hmem
  obtain ⟨L, R, hfr, _, hhv, hemb⟩ := geoInv_coord_emb G hgc
  obtain ⟨x, hxX, hux⟩ := G.verts_mem (.lat c.1 c.2) hhv
  rw [hemb] at hux; injection hux with hxeq; subst hxeq
  exact ⟨L, R, hfr, hhv, hgc, hxX⟩

/-- Helper: when `st.rigidSub ≠ .none`, extract `h = some 2, srAdj = some true, eL = some true, eR = some true`,
`flatRun = some (3, R)`, `RigidH2Flat5Cfg B`, and base neighborhood coverage of `r_3` and `s_2`. -/
private lemma postMerge_rigid_base_cov {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    (hrig : st.rigidSub ≠ .none) :
    RigidH2Flat5Cfg B ∧
    st.h = some 2 ∧ st.srAdj = some true ∧ st.eL = some true ∧ st.eR = some true ∧
    (∃ R, 5 ≤ R ∧ R ≤ 7 ∧ st.flatRun = some (3, R)) ∧
    st.hasVert (.r 3) = true ∧ st.hasVert (.s 2) = true ∧ st.getCoord (.r 3) = some (-1, 2) ∧
    ({B.qPt 3, B.tPt 3, B.sPt 2} : Finset Plane) ⊆ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) ∧
    ({B.qPt 2, B.tPt 1, B.rPt 3} : Finset Plane) ⊆ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2)) := by
  have G := P.hgeo
  have hrig_b : (bucketSpec b).2.2.2.2 ≠ .none := G.hspec.2.2.2.2.2 ▸ hrig
  have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg hrig_b
  have hspec_rig : (bucketSpec b).1 = some 2 ∧ (bucketSpec b).2.1 = some true ∧
      (bucketSpec b).2.2.1 = some true ∧ (bucketSpec b).2.2.2.1 = some true := by
    cases b <;> simp [bucketSpec] at hrig_b ⊢
  have hh2 : st.h = some 2 := G.hspec.1.trans hspec_rig.1
  have hsr : st.srAdj = some true := G.hspec.2.2.1.trans hspec_rig.2.1
  have heL : st.eL = some true := G.hspec.2.2.2.1.trans hspec_rig.2.2.1
  have heR : st.eR = some true := G.hspec.2.2.2.2.1.trans hspec_rig.2.2.2
  have hfr_ex := G.hstruct.d2_flags_ok.2.2.2.2 hrig
  have ⟨hr3_c, hs2_v⟩ := G.hstruct.base_present.2.2.2.2 hrig
  have hr3_v : st.hasVert (.r 3) = true := G.hstruct.v2c_sub (.r 3) (-1, 2)
    ((getCoord_eq_some_iff G.hstruct.v2c_nodup_fst _ _).mp hr3_c)
  have hbrk := G.hess.brk_nbs 2 hh2 (Or.inl rfl)
  -- Identify `ws = .s 2` and `wr = .r 3` via `postMerge_verts_inj`
  have hws_eq : hbrk.1.choose = .s 2 := by
    have hsp := hbrk.1.choose_spec
    exact postMerge_verts_inj P _ _ _ hsp.1 hs2_v hsp.2.1 (by simp [canonicalEmb])
  have hwr_eq : hbrk.2.choose = .r 3 := by
    have hsp := hbrk.2.choose_spec
    exact postMerge_verts_inj P _ _ _ hsp.1 hr3_v hsp.2.1 (by simp [canonicalEmb])
  have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
  have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
  refine ⟨hF, hh2, hsr, heL, heR, hfr_ex, hr3_v, hs2_v, hr3_c, ?_, ?_⟩
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_embedVOf]
    have hsp := hbrk.2.choose_spec; rw [hwr_eq] at hsp
    rcases hy with rfl | rfl | rfl
    · exact ⟨.q 3, (mem_neighbors_iff st _ _).mpr hsp.2.2.1, by simp [canonicalEmb]⟩
    · exact ⟨.t 3, (mem_neighbors_iff st _ _).mpr (hsp.2.2.2.1 hF.1.2.2.2.2.2), by simp [canonicalEmb, htd3]⟩
    · obtain ⟨ws', he', hemb'⟩ := hsp.2.2.2.2 hF.1.2.2.2.1
      exact ⟨ws', (mem_neighbors_iff st _ _).mpr he', hemb'⟩
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_embedVOf]
    have hsp := hbrk.1.choose_spec; rw [hws_eq] at hsp
    rcases hy with rfl | rfl | rfl
    · exact ⟨.q 2, (mem_neighbors_iff st _ _).mpr hsp.2.2.1, by simp [canonicalEmb]⟩
    · exact ⟨.t 1, (mem_neighbors_iff st _ _).mpr (hsp.2.2.2.1 hF.1.2.2.2.2.1), by simp [canonicalEmb, htd1]⟩
    · obtain ⟨wr', he', hemb'⟩ := hsp.2.2.2.2 hF.1.2.2.2.1
      exact ⟨wr', (mem_neighbors_iff st _ _).mpr he', hemb'⟩

/-- Helper: `st.installWstar` preserves `GeoInv B b d2` (reused in both `.d2Wstar` and `.d2Z`). -/
private lemma installWstar_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (hws_f : st.hasWstar = false) (hy1_f : st.hasY1 = false)
    (hx1_f : st.hasX1 = false) (hy1nt_f : st.hasY1nt = false)
    (hrig_in : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Znt, RigidSub.Zta, RigidSub.Ztb])
    (hw_mem : wStarPt B ∈ M.X) :
    let st' := st.installWstar
    GeoInv B b d2 st' ∧
    (st'.h = st.h ∧ st'.z = st.z ∧ st'.flatRun = st.flatRun ∧ st'.srAdj = st.srAdj ∧
     st'.eL = st.eL ∧ st'.eR = st.eR ∧ st'.rigidSub = st.rigidSub ∧
     st'.hasY1 = false ∧ st'.hasWstar = true ∧ st'.hasX1 = false ∧ st'.hasY1nt = false ∧
     st'.v2c = st.v2c) := by
  have hrig_ne : st.rigidSub ≠ .none := by intro h; rw [h] at hrig_in; simp at hrig_in
  have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrig_ne)
  have hdists := rigid_h2_wstar_x1_dists B hF.1
  have ⟨hr3_c, hs2_v⟩ := G.hstruct.base_present.2.2.2.2 hrig_ne
  have hr3_v : st.hasVert (.r 3) = true := G.hstruct.v2c_sub (.r 3) (-1, 2)
    ((getCoord_eq_some_iff G.hstruct.v2c_nodup_fst _ _).mp hr3_c)
  have hnot_d20 : st.hasVert (.d2 0) = false := by
    cases hv : st.hasVert (.d2 0); rfl
    have := G.hstruct.valid_vid (.d2 0) hv; simp [ValidVId, hws_f] at this
  set s0 : StripState := { st with hasWstar := true }
  set s1 := s0.addVert (.d2 0) 4
  set s2 := s1.addEdge (.d2 0) (.s 2)
  set s3 := s2.addEdge (.d2 0) (.r 3)
  set s4 := s3.addSel (.d2 0)
  have hst'_eq : st.installWstar = s4 := rfl
  rw [hst'_eq]
  rcases addVert_fields s0 (.d2 0) 4 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
    hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
  rcases addEdge_fields s1 (.d2 0) (.s 2) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
    hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
  rcases addEdge_fields s2 (.d2 0) (.r 3) with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
    hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_ext, hf3_v2c⟩
  rcases addSel_fields s3 (.d2 0) with ⟨hf4_h, hf4_z, hf4_fr, hf4_sr, hf4_eL, hf4_eR, hf4_rig,
    hf4_y1, hf4_ws, hf4_x1, hf4_ynt, hf4_v, hf4_edg, hf4_ext, hf4_v2c⟩
  let hB0 := StructInv.toBasic G.hstruct
  have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
    hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
  have hs1_v_d0 : s1.hasVert (.d2 0) = true := (hasVert_addVert s0 (.d2 0) 4 (.d2 0)).mpr (Or.inl rfl)
  have hs1_v_s2 : s1.hasVert (.s 2) = true := (hasVert_addVert s0 (.d2 0) 4 (.s 2)).mpr (Or.inr hs2_v)
  have hs1_v_r3 : s1.hasVert (.r 3) = true := (hasVert_addVert s0 (.d2 0) 4 (.r 3)).mpr (Or.inr hr3_v)
  have hs2_v_eq : s2.verts = s1.verts := hf2_v
  have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
  have hs4_v_eq : s4.verts = s1.verts := hf4_v.trans hs3_v_eq
  have hs4_ext_eq : s4.ext = s1.ext := hf4_ext.trans (hf3_ext.trans hf2_ext)
  have hs3_sel_eq : s3.sel = st.sel := hf3_sel.trans (hf2_sel.trans hf1_sel)
  have hs4_v2c_eq : s4.v2c = st.v2c := hf4_v2c.trans (hf3_v2c.trans (hf2_v2c.trans hf1_v2c))
  have hs1_edg_eq : s1.edges = st.edges := hf1_edg
  have hs4_edg_eq : s4.edges = s3.edges := hf4_edg
  have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 0) 4
  have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d0 hs1_v_s2
  have hB3 : BasicInv s3 := basicInv_addEdge hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d0)
    (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_r3)
  have hB4 : BasicInv s4 := basicInv_addSel hB3 (by simpa only [StripState.hasVert, hs3_v_eq] using hs1_v_d0)
  have hm4 : s4.h = st.h ∧ s4.z = st.z ∧ s4.flatRun = st.flatRun ∧ s4.srAdj = st.srAdj ∧
      s4.eL = st.eL ∧ s4.eR = st.eR ∧ s4.rigidSub = st.rigidSub ∧
      s4.hasY1 = false ∧ s4.hasWstar = true ∧ s4.hasX1 = false ∧ s4.hasY1nt = false ∧
      s4.v2c = st.v2c :=
    ⟨hf4_h.trans (hf3_h.trans (hf2_h.trans hf1_h)),
     hf4_z.trans (hf3_z.trans (hf2_z.trans hf1_z)),
     hf4_fr.trans (hf3_fr.trans (hf2_fr.trans hf1_fr)),
     hf4_sr.trans (hf3_sr.trans (hf2_sr.trans hf1_sr)),
     hf4_eL.trans (hf3_eL.trans (hf2_eL.trans hf1_eL)),
     hf4_eR.trans (hf3_eR.trans (hf2_eR.trans hf1_eR)),
     hf4_rig.trans (hf3_rig.trans (hf2_rig.trans hf1_rig)),
     hf4_y1.trans (hf3_y1.trans (hf2_y1.trans (hf1_y1.trans hy1_f))),
     hf4_ws.trans (hf3_ws.trans (hf2_ws.trans hf1_ws)),
     hf4_x1.trans (hf3_x1.trans (hf2_x1.trans (hf1_x1.trans hx1_f))),
     hf4_ynt.trans (hf3_ynt.trans (hf2_ynt.trans (hf1_ynt.trans hy1nt_f))),
     hs4_v2c_eq⟩
  have hs4_hv : ∀ u, s4.hasVert u = true ↔ u = .d2 0 ∨ st.hasVert u = true := fun u => by
    have : s4.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs4_v_eq]
    rw [this, hasVert_addVert]; rfl
  have hs4_sel : ∀ u, s4.isSel u = true ↔ u = .d2 0 ∨ st.isSel u = true := fun u => by
    rw [isSel_addSel]; simp only [StripState.isSel, hs3_sel_eq]
  have hs4_he : ∀ u v, s4.hasEdge u v = true ↔
      ((u = .d2 0 ∧ v = .r 3) ∨ (u = .r 3 ∧ v = .d2 0)) ∨
      ((u = .d2 0 ∧ v = .s 2) ∨ (u = .s 2 ∧ v = .d2 0)) ∨
      st.hasEdge u v = true := fun u v => by
    have : s4.hasEdge u v = s3.hasEdge u v := by simp only [StripState.hasEdge, hs4_edg_eq]
    rw [this, hasEdge_addEdge, hasEdge_addEdge]
    have h1e : s1.hasEdge u v = st.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
    rw [h1e]
    constructor
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr h0)
    · rintro (hp | hp | h0)
      · exact Or.inl ⟨fun h => VId.noConfusion h, hp⟩
      · exact Or.inr (Or.inl ⟨fun h => VId.noConfusion h, hp⟩)
      · exact Or.inr (Or.inr h0)
  have hs4_he_mono : ∀ u v, st.hasEdge u v = true → s4.hasEdge u v = true := fun u v h =>
    (hs4_he u v).mpr (Or.inr (Or.inr h))
  have hs4_ge : ∀ u, s4.hasVert u = true → s4.getExt u = if u = .d2 0 then 4 else st.getExt u := fun u hu => by
    have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs4_v_eq] using hu
    have hge1 : s4.getExt u = s1.getExt u := by simp only [StripState.getExt, hs4_ext_eq]
    rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 0) 4 u hu1]
    by_cases hu0 : u = .d2 0
    · rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_right (by show ¬st.hasVert (.d2 0) = true; rw [hnot_d20]; decide)]
    · rw [ite_eq_right hu0, ite_eq_right hu0]; rfl
  have hs4_gc : ∀ w, s4.getCoord w = st.getCoord w := fun w => by simp only [StripState.getCoord, hs4_v2c_eq]
  have hs4_ga : ∀ c, s4.getAtCoord c = st.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs4_v2c_eq]
  -- Build `StructInv s4`
  have hStruct4 : StructInv s4 := by
    refine ⟨hB4.verts_nodup, hB4.sel_nodup, hB4.sel_sub, hB4.edges_sub, hB4.edges_irrefl,
      hB4.ext_nodup, hB4.ext_keys, hB4.v2c_nodup_fst, hB4.v2c_nodup_snd, hB4.v2c_sub,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s hv
      rcases (hs4_hv (.lat r s)).mp hv with h | hv0
      · cases h
      · rw [hs4_gc]; exact G.hstruct.lat_in_v2c r s hv0
    · intro r s hv
      rcases (hs4_hv (.lat r s)).mp hv with h | hv0
      · cases h
      · obtain ⟨d, hd, hs⟩ := G.hstruct.lat_has_occ r s hv0
        exact ⟨d, hd, by rw [hs4_ga]; exact hs⟩
    · intro u hu
      rcases (hs4_hv u).mp hu with rfl | hu0
      · exact hm4.2.2.2.2.2.2.2.2.1
      · have hv0 := G.hstruct.valid_vid u hu0
        cases u with
        | d2 k =>
          cases k with
          | zero => simp [ValidVId, hws_f] at hv0
          | succ k' =>
            cases k' with
            | zero => simp [ValidVId, hx1_f] at hv0
            | succ k'' =>
              cases k'' with
              | zero => simp [ValidVId, hy1nt_f] at hv0
              | succ k''' =>
                cases k''' with
                | zero => simp [ValidVId, hy1_f] at hv0
                | succ _ => exact hv0
        | _ =>
          simp only [ValidVId, allowedS2Bool, hm4.1, hm4.2.2.1, hm4.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
    · intro u hu
      rcases (hs4_sel u).mp hu with rfl | hu0
      · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
      · have hsv := G.hstruct.sel_valid u hu0
        exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm4.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm4.1]; exact hsv.2.2.2 i hi⟩
    · intro w c hm hnl
      rw [hs4_v2c_eq] at hm
      obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm hnl
      refine ⟨L', R', hm4.2.2.1.trans hfr', hLR', hR7', ?_⟩
      cases w <;> simp only [hm4.1, hm4.2.2.2.2.1, hm4.2.2.2.2.2.1] at hok ⊢ <;> exact hok
    · intro r s c hm; rw [hs4_v2c_eq] at hm; exact G.hstruct.v2c_lat_self r s c hm
    · exact ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
        fun _ => hm4.2.2.2.2.2.2.1 ▸ hrig_in,
        fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
        fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h),
        fun hr => let ⟨R', h5, h7, hf'⟩ := G.hstruct.d2_flags_ok.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
          ⟨R', h5, h7, hm4.2.2.1.trans hf'⟩⟩
    · have hbp := G.hstruct.base_present
      exact ⟨fun k h1 h8 => (hs4_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
        fun j hj => (hs4_hv _).mpr (Or.inr (hbp.2.1 j hj)),
        fun i htd => (hs4_hv _).mpr (Or.inr (hbp.2.2.1 i (hm4.1 ▸ htd))),
        fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).1 L' R' (hm4.2.2.1 ▸ hfr') hR)),
          fun L' R' hfr' hL => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).2 L' R' (hm4.2.2.1 ▸ hfr') hL))⟩,
        fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
          ⟨by rw [hs4_gc]; exact h1, (hs4_hv _).mpr (Or.inr h2)⟩⟩
    · intro L' R' hfr'
      have hfp := G.hstruct.flat_v2c_present L' R' (hm4.2.2.1 ▸ hfr')
      exact ⟨fun k h1 h2 => by rw [hs4_gc]; exact hfp.1 k h1 h2,
        fun j h1 h2 => by rw [hs4_gc]; exact hfp.2.1 j h1 h2,
        fun i htd h1 h2 => by rw [hs4_gc]; exact hfp.2.2 i (hm4.1 ▸ htd) h1 h2⟩
    · intro u i huv huRS hnone
      rcases (hs4_he u (.t i)).mp huv with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) | h0
      · cases h
      · cases h
      · cases h
      · cases h
      · exact G.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs4_gc])
  -- Build `GeoInv B b d2 s4`
  refine ⟨⟨G.hb, hStruct4,
    ⟨hm4.1.trans G.hspec.1, hm4.2.1.trans G.hspec.2.1, hm4.2.2.2.1.trans G.hspec.2.2.1,
     hm4.2.2.2.2.1.trans G.hspec.2.2.2.1, hm4.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
     hm4.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
    fun L' R' hfr' => G.hfr L' R' (hm4.2.2.1 ▸ hfr'),
    ⟨fun _ => hw_mem,
     fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
     fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
     fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩,
    ?_, ?_, ?_, ?_⟩, hm4⟩
  · intro u hu
    rcases (hs4_hv u).mp hu with rfl | hu0
    · exact ⟨wStarPt B, hw_mem, by simp [canonicalEmb]⟩
    · rw [hm4.2.2.1]; exact G.verts_mem u hu0
  · intro u v huv
    rcases (hs4_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
    · exact Or.inl ⟨wStarPt B, B.rPt 3, by simp [canonicalEmb], by simp [canonicalEmb], hdists.2.1⟩
    · exact Or.inl ⟨B.rPt 3, wStarPt B, by simp [canonicalEmb], by simp [canonicalEmb], by rw [dist_comm]; exact hdists.2.1⟩
    · exact Or.inl ⟨wStarPt B, B.sPt 2, by simp [canonicalEmb], by simp [canonicalEmb], hdists.1⟩
    · exact Or.inl ⟨B.sPt 2, wStarPt B, by simp [canonicalEmb], by simp [canonicalEmb], by rw [dist_comm]; exact hdists.1⟩
    · rcases G.edge_spec u v h0 with hd | hsp
      · exact Or.inl (by rw [hm4.2.2.1]; exact hd)
      · right
        have lift : ∀ (a b : VId),
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef s4.h i = true ∧ (canonicalEmb B s4.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B s4.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, s4.flatRun = some (L', R') ∧ isLat a = true ∧ s4.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
          intro a b h1'
          rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl ⟨i, h1', by rw [hm4.1]; exact h2', by rw [hm4.2.2.1]; exact h3'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm4.2.2.1.trans h1', h2', (hs4_gc a).trans h3', h4', h5'⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
        exact hsp.elim (fun h1' => Or.inl (lift u v h1')) (fun h1' => Or.inr (lift v u h1'))
  · intro u x husel huemb
    have huv := hB4.sel_sub u husel
    rw [hs4_ge u huv]
    rcases (hs4_sel u).mp husel with rfl | husel0
    · rw [ite_eq_left rfl]
      have hx : x = wStarPt B := by simp [canonicalEmb] at huemb; exact huemb.symm
      subst hx
      have hne_sr : B.sPt 2 ≠ B.rPt 3 := fun h => by
        have := hF.1.2.2.2.1; rw [h, dist_self] at this; linarith
      have hsub : ({B.sPt 2, B.rPt 3} : Finset Plane) ⊆
          unitNbs M.X (wStarPt B) ∩ embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors (.d2 0)) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_inter, mem_embedVOf]
        rcases hy with rfl | rfl
        · exact ⟨Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), hdists.1⟩,
            ⟨.s 2, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩⟩
        · exact ⟨Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega), hdists.2.1⟩,
            ⟨.r 3, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))), by simp [canonicalEmb]⟩⟩
      have hcard2 : 2 ≤ (unitNbs M.X (wStarPt B) ∩ embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors (.d2 0))).card := by
        calc 2 = ({B.sPt 2, B.rPt 3} : Finset Plane).card := (Finset.card_pair hne_sr).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hdeg6 := M.deg_le_six hw_mem
      have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X (wStarPt B))
        (embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors (.d2 0)))
      omega
    · have hne : u ≠ .d2 0 := fun h => by have hv := G.hstruct.sel_sub u husel0; rw [h, hnot_d20] at hv; cases hv
      rw [ite_eq_right hne]
      have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors u) ⊆
          unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
        refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun y hy => ?_
        rw [mem_embedVOf] at hy ⊢
        obtain ⟨w, hw, hwe⟩ := hy
        exact ⟨w, (mem_neighbors_iff s4 u w).mpr (hs4_he_mono u w ((mem_neighbors_iff st u w).mp hw)), by rw [hm4.2.2.1]; exact hwe⟩
      exact (Finset.card_le_card hsub).trans (G.ext_bound u x husel0 (hm4.2.2.1 ▸ huemb))
  · have he := G.hess
    refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
    · have hq := he.q_nbs i h1 h5
      exact ⟨hs4_he_mono _ _ hq.1, hs4_he_mono _ _ hq.2.1,
        fun hz => hs4_he_mono _ _ (hq.2.2.1 (hm4.2.1 ▸ hz)),
        fun hz => hs4_he_mono _ _ (hq.2.2.2.1 (hm4.2.1 ▸ hz)),
        (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩),
        (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩)⟩
    · have hq6 := he.q6_nbs
      exact ⟨hs4_he_mono _ _ hq6.1, hs4_he_mono _ _ hq6.2.1,
        fun hz => hs4_he_mono _ _ (hq6.2.2.1 (hm4.2.1 ▸ hz)),
        fun hz => hs4_he_mono _ _ (hq6.2.2.2 (hm4.2.1 ▸ hz))⟩
    · have ht := he.t_nbs i (hm4.1 ▸ htd)
      exact ⟨hs4_he_mono _ _ ht.1, hs4_he_mono _ _ ht.2.1,
        fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1]; exact h2)⟩),
        fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1]; exact h2)⟩)⟩
    · have hb' := he.brk_nbs h0 (hm4.1 ▸ hh') h23
      refine ⟨?_, ?_⟩
      · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
        exact ⟨ws, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1]; exact h2), hs4_he_mono _ _ h3,
          fun hd => hs4_he_mono _ _ (h4 hd),
          fun hd => (let ⟨wr, e1, e2⟩ := h5 hd; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩)⟩
      · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
        exact ⟨wr, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1]; exact h2), hs4_he_mono _ _ h3,
          fun hd => hs4_he_mono _ _ (h4 hd),
          fun hd => (let ⟨ws, e1, e2⟩ := h5 hd; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩)⟩
    · refine ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
        fun _ => ⟨(hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))), (hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩,
        fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
        fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩

/-- Helper: updating one unused slot of `ActiveD2Pts` leaves `canonicalEmb` unchanged on all vertices of `st`. -/
private lemma canonicalEmb_eq_of_d2_unused {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 d2' : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (hx1 : st.hasX1 = true → d2'.x1Pt = d2.x1Pt)
    (hy1nt : st.hasY1nt = true → d2'.y1Pt = d2.y1Pt)
    (hy1 : st.hasY1 = true → d2'.yPt = d2.yPt)
    {u : VId} (hu : st.hasVert u = true) :
    canonicalEmb B st.flatRun d2' u = canonicalEmb B st.flatRun d2 u := by
  have hv := G.hstruct.valid_vid u hu
  cases u with
  | d2 k =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => simp only [canonicalEmb]; congr 1; exact hx1 hv
      | succ k'' =>
        cases k'' with
        | zero => simp only [canonicalEmb]; congr 1; exact hy1nt hv
        | succ k''' =>
          cases k''' with
          | zero => simp only [canonicalEmb]; congr 1; exact hy1 hv
          | succ _ => rfl
  | _ => rfl

/-- **Master Lemma D2 Step Soundness Theorem (`applyD2Step_sound`):**
Every guarded D2 forcing step (`.d2Y1`, `.d2Wstar`, `.d2X1`, `.d2Z`) preserves `ExistsPostMergeInv B b`! -/
theorem applyD2Step_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st st' : StripState} (P : PostMergeInv B b d2 st)
    {step : TraceStep}
    (hguard : (match step with
      | .d2Z _ true _ _ _ _ => (st.getAtCoord (0, 3)).isSome
      | .d2X1 _ _ _ => st.rigidSub != .Znt
      | _ => true) = true)
    (happ : st.applyD2Step step = some st') :
    ExistsPostMergeInv B b st' := by
  classical
  have G := P.hgeo
  cases step with
  | lattice _ _ _ _ _ => simp [StripState.applyD2Step] at happ
  | d2Y1 rd wS wN =>
    dsimp only [StripState.applyD2Step] at happ
    split_ifs at happ with hc
    injection happ with hst'_eq; subst hst'_eq
    simp only [Bool.and_eq_true, beq_iff_eq, rigidSub_beq_iff] at hc
    rcases hc with ⟨⟨⟨hrigY1, hLm_some⟩, hext_r3⟩, hchk⟩
    have hrig_ne : st.rigidSub ≠ .none := by rw [hrigY1]; decide
    obtain ⟨hF, hh2, hsr, heL, heR, ⟨R, hR5, hR7, hfr3⟩, hr3_v, hs2_v, hr3_c, hr3_cov, _⟩ :=
      postMerge_rigid_base_cov P hrig_ne
    have hws_f : st.hasWstar = false := by cases h : st.hasWstar; rfl; have := G.hstruct.d2_flags_ok.2.1 h; rw [hrigY1] at this; simp at this
    have hx1_f : st.hasX1 = false := by cases h : st.hasX1; rfl; have := (G.hstruct.d2_flags_ok.2.2.1 h).1; rw [hws_f] at this; cases this
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; have := (G.hstruct.d2_flags_ok.2.2.2.1 h).1; rw [hws_f] at this; cases this
    obtain ⟨L', R', hfr', hLm_v, hLm_c, hLm_mem'⟩ := geoInv_atCoord_ge3 G (c := (-1, 3)) (by omega) hLm_some
    rw [hfr3] at hfr'; injection hfr' with hp; injection hp with hL3 _; subst hL3
    have hLm_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X := hLm_mem'
    have hLm_edge : st.hasEdge (.r 3) (.lat (-1) 3) = true :=
      P.hlattice_nb (.r 3) (-1, 2) (.lat (-1) 3) (-1, 3) hr3_c hLm_c (by decide)
    have hLm_cov : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
      (mem_embedVOf ..).mpr ⟨.lat (-1) 3, (mem_neighbors_iff st _ _).mpr hLm_edge, by rw [hfr3]; simp [canonicalEmb]⟩
    -- Extract the forced neighbor `y ∈ M.extSet (.r 3)` via `detailed_force_exact_cover`
    have hforce := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk
    have hext_eq := postMerge_extSet_eq_base P (u := .r 3) (x := B.rPt 3)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hext_card : (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card = 1 := by
      rw [← hext_eq, hforce.2.2.2.1, hext_r3]
    obtain ⟨y, hy_mem_ext⟩ := Finset.card_pos.mp (by omega : 0 < (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card)
    have hy_sdiff : y ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} := by
      rw [Finset.mem_sdiff] at hy_mem_ext ⊢
      refine ⟨hy_mem_ext.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hy_mem_ext.2 (h ▸ hr3_cov (by simp)),
        fun h => hy_mem_ext.2 (h ▸ hr3_cov (by simp)),
        fun h => hy_mem_ext.2 (h ▸ hr3_cov (by simp)),
        fun h => hy_mem_ext.2 (h ▸ hLm_cov)⟩
    -- Automatic `st.hasY1 = false`! (If `true`, `Lm13`, `d2.yPt`, and `y` would give 3 points in `unitNbs r_3 \ {q_3, t_3, s_2}`, contradicting `≤ 2`!)
    have hy1_f : st.hasY1 = false := by
      cases hy1_t : st.hasY1
      · rfl
      · exfalso
        have hy_old := G.hd2.hy1_ok hy1_t
        have hed := (hasEdge_symm st _ _).trans (G.hess.d2_edges.1 hy1_t).1
        have hy_old_cov : d2.yPt ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
          (mem_embedVOf ..).mpr ⟨.d2 3, (mem_neighbors_iff st _ _).mpr hed, by simp [canonicalEmb]⟩
        have hy_ne_old : y ≠ d2.yPt := fun h => (Finset.mem_sdiff.mp hy_mem_ext).2 (h ▸ hy_old_cov)
        have hLm_nb_r3 : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
          have hdist_Lm : dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) = 1 := by
            have hr3_lat := (rigid_h2_pin_tau3 B hF.1).2.1
            rw [hr3_lat, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hLm_mem, hdist_Lm⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by have hj : j = 4 := (by omega); rw [hj]; exact hF.1.2.2.1⟩
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hq3 := isFlatRun_qPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
            rw [hq3] at h; have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · have ht3 := isFlatRun_tPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
            rw [ht3] at h; have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · obtain ⟨_, _, _, _, _, _, _, _, _, hs2, _, _⟩ := rigid_h2_core_coords B hF.1
            have := congrArg (toFrame (B.pPt 3) (B.eVec 3)) h
            rw [toFrame_latPt_eq_rLat, hs2] at this
            have hd : 1 < dist rS2 (rLat (-1) 3) := dist_rS2_rLm13_gt_one
            rw [this, dist_self] at hd; linarith
        have hy_old_ne_Lm : d2.yPt ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := by
          have h := (Finset.mem_sdiff.mp hy_old.2.1).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
        have hy_ne_Lm : y ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := by
          have h := (Finset.mem_sdiff.mp hy_sdiff).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
        have hsub3 : ({y, d2.yPt, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane) ⊆
            unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy_sdiff).1, fun hm => (Finset.mem_sdiff.mp hy_sdiff).2 (by simp at hm ⊢; tauto)⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy_old.2.1).1, fun hm => (Finset.mem_sdiff.mp hy_old.2.1).2 (by simp at hm ⊢; tauto)⟩
          · exact hLm_nb_r3
        have hcard3 : ({y, d2.yPt, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy_ne_old, hy_ne_Lm]), Finset.card_pair hy_old_ne_Lm]
        have hle2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card ≤ 2 :=
          lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
        have := Finset.card_le_card hsub3; omega
    -- Enclose angle `αy` via `d2_y_angle_enclosure` and deduce `dist y s_2 ≠ 1` (since `wStarPt B ∉ M.X`)
    obtain ⟨αy, hα_lo, hα_hi, hα_iv, hy_f, hy_s2_iff⟩ := d2_y_angle_enclosure B hF.1 hLm_mem hy_sdiff
    have hy_memX : y ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sdiff).1).1
    have hy_ns2 : dist y (B.sPt 2) ≠ 1 := fun hd =>
      G.hb.hD2_Y1 (G.hspec.2.2.2.2.2.symm.trans hrigY1) (hy_s2_iff.mp hd ▸ hy_memX)
    have hnot_d23 : st.hasVert (.d2 3) = false := by
      cases hv : st.hasVert (.d2 3); rfl; have := G.hstruct.valid_vid (.d2 3) hv; simp [ValidVId, hy1_f] at this
    -- Build `GeoInv B b d2' s4` (before `refreshAll`) with `d2' := { d2 with yPt := y }`
    set d2' : ActiveD2Pts := { d2 with yPt := y }
    set s0 : StripState := { st with hasY1 := true }
    set s1 := s0.addVert (.d2 3) 4
    set s2 := s1.addEdge (.d2 3) (.r 3)
    set s3 := s2.addEdge (.d2 3) (.lat (-1) 3)
    set s4 := s3.addSel (.d2 3)
    rcases addVert_fields s0 (.d2 3) 4 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
      hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
    rcases addEdge_fields s1 (.d2 3) (.r 3) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
      hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
    rcases addEdge_fields s2 (.d2 3) (.lat (-1) 3) with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
      hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_ext, hf3_v2c⟩
    rcases addSel_fields s3 (.d2 3) with ⟨hf4_h, hf4_z, hf4_fr, hf4_sr, hf4_eL, hf4_eR, hf4_rig,
      hf4_y1, hf4_ws, hf4_x1, hf4_ynt, hf4_v, hf4_edg, hf4_ext, hf4_v2c⟩
    let hB0 := StructInv.toBasic G.hstruct
    have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
      hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
    have hs1_v_d3 : s1.hasVert (.d2 3) = true := (hasVert_addVert s0 (.d2 3) 4 (.d2 3)).mpr (Or.inl rfl)
    have hs1_v_r3 : s1.hasVert (.r 3) = true := (hasVert_addVert s0 (.d2 3) 4 (.r 3)).mpr (Or.inr hr3_v)
    have hs1_v_Lm : s1.hasVert (.lat (-1) 3) = true := (hasVert_addVert s0 (.d2 3) 4 (.lat (-1) 3)).mpr (Or.inr hLm_v)
    have hs2_v_eq : s2.verts = s1.verts := hf2_v
    have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
    have hs4_v_eq : s4.verts = s1.verts := hf4_v.trans hs3_v_eq
    have hs4_ext_eq : s4.ext = s1.ext := hf4_ext.trans (hf3_ext.trans hf2_ext)
    have hs3_sel_eq : s3.sel = st.sel := hf3_sel.trans (hf2_sel.trans hf1_sel)
    have hs4_v2c_eq : s4.v2c = st.v2c := hf4_v2c.trans (hf3_v2c.trans (hf2_v2c.trans hf1_v2c))
    have hs1_edg_eq : s1.edges = st.edges := hf1_edg
    have hs4_edg_eq : s4.edges = s3.edges := hf4_edg
    have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 3) 4
    have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d3 hs1_v_r3
    have hB3 : BasicInv s3 := basicInv_addEdge hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d3)
      (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_Lm)
    have hB4 : BasicInv s4 := basicInv_addSel hB3 (by simpa only [StripState.hasVert, hs3_v_eq] using hs1_v_d3)
    have hm4 : s4.h = st.h ∧ s4.z = st.z ∧ s4.flatRun = st.flatRun ∧ s4.srAdj = st.srAdj ∧
        s4.eL = st.eL ∧ s4.eR = st.eR ∧ s4.rigidSub = st.rigidSub ∧
        s4.hasY1 = true ∧ s4.hasWstar = false ∧ s4.hasX1 = false ∧ s4.hasY1nt = false ∧
        s4.v2c = st.v2c :=
      ⟨hf4_h.trans (hf3_h.trans (hf2_h.trans hf1_h)),
       hf4_z.trans (hf3_z.trans (hf2_z.trans hf1_z)),
       hf4_fr.trans (hf3_fr.trans (hf2_fr.trans hf1_fr)),
       hf4_sr.trans (hf3_sr.trans (hf2_sr.trans hf1_sr)),
       hf4_eL.trans (hf3_eL.trans (hf2_eL.trans hf1_eL)),
       hf4_eR.trans (hf3_eR.trans (hf2_eR.trans hf1_eR)),
       hf4_rig.trans (hf3_rig.trans (hf2_rig.trans hf1_rig)),
       hf4_y1.trans (hf3_y1.trans (hf2_y1.trans hf1_y1)),
       hf4_ws.trans (hf3_ws.trans (hf2_ws.trans (hf1_ws.trans hws_f))),
       hf4_x1.trans (hf3_x1.trans (hf2_x1.trans (hf1_x1.trans hx1_f))),
       hf4_ynt.trans (hf3_ynt.trans (hf2_ynt.trans (hf1_ynt.trans hy1nt_f))),
       hs4_v2c_eq⟩
    have hs4_hv : ∀ u, s4.hasVert u = true ↔ u = .d2 3 ∨ st.hasVert u = true := fun u => by
      have : s4.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs4_v_eq]
      rw [this, hasVert_addVert]; rfl
    have hs4_sel : ∀ u, s4.isSel u = true ↔ u = .d2 3 ∨ st.isSel u = true := fun u => by
      rw [isSel_addSel]; simp only [StripState.isSel, hs3_sel_eq]
    have hs4_he : ∀ u v, s4.hasEdge u v = true ↔
        ((u = .d2 3 ∧ v = .lat (-1) 3) ∨ (u = .lat (-1) 3 ∧ v = .d2 3)) ∨
        ((u = .d2 3 ∧ v = .r 3) ∨ (u = .r 3 ∧ v = .d2 3)) ∨
        st.hasEdge u v = true := fun u v => by
      have : s4.hasEdge u v = s3.hasEdge u v := by simp only [StripState.hasEdge, hs4_edg_eq]
      rw [this, hasEdge_addEdge, hasEdge_addEdge]
      have h1e : s1.hasEdge u v = st.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
      rw [h1e]
      constructor
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr h0)
      · rintro (hp | hp | h0)
        · exact Or.inl ⟨fun h => VId.noConfusion h, hp⟩
        · exact Or.inr (Or.inl ⟨fun h => VId.noConfusion h, hp⟩)
        · exact Or.inr (Or.inr h0)
    have hs4_he_mono : ∀ u v, st.hasEdge u v = true → s4.hasEdge u v = true := fun u v h =>
      (hs4_he u v).mpr (Or.inr (Or.inr h))
    have hs4_ge : ∀ u, s4.hasVert u = true → s4.getExt u = if u = .d2 3 then 4 else st.getExt u := fun u hu => by
      have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs4_v_eq] using hu
      have hge1 : s4.getExt u = s1.getExt u := by simp only [StripState.getExt, hs4_ext_eq]
      rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 3) 4 u hu1]
      by_cases hu3 : u = .d2 3
      · rw [ite_eq_left hu3, ite_eq_left hu3, ite_eq_right (by show ¬st.hasVert (.d2 3) = true; rw [hnot_d23]; decide)]
      · rw [ite_eq_right hu3, ite_eq_right hu3]; rfl
    have hs4_gc : ∀ w, s4.getCoord w = st.getCoord w := fun w => by simp only [StripState.getCoord, hs4_v2c_eq]
    have hs4_ga : ∀ c, s4.getAtCoord c = st.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs4_v2c_eq]
    have hemb_old : ∀ u, st.hasVert u = true → canonicalEmb B st.flatRun d2' u = canonicalEmb B st.flatRun d2 u :=
      fun u hu => canonicalEmb_eq_of_d2_unused (d2 := d2) (d2' := d2') G (fun _ => rfl) (fun _ => rfl) (fun h => (by cases hy1_f.symm.trans h)) hu
    have hStruct4 : StructInv s4 := by
      refine ⟨hB4.verts_nodup, hB4.sel_nodup, hB4.sel_sub, hB4.edges_sub, hB4.edges_irrefl,
        hB4.ext_nodup, hB4.ext_keys, hB4.v2c_nodup_fst, hB4.v2c_nodup_snd, hB4.v2c_sub,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h; rw [hs4_gc]; exact G.hstruct.lat_in_v2c r s hv0
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h
        obtain ⟨d, hd, hs⟩ := G.hstruct.lat_has_occ r s hv0; exact ⟨d, hd, by rw [hs4_ga]; exact hs⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact hm4.2.2.2.2.2.2.2.1
        · have hv0 := G.hstruct.valid_vid u hu0
          cases u with
          | d2 k =>
            cases k with
            | zero => simp [ValidVId, hws_f] at hv0
            | succ k' => cases k' with
              | zero => simp [ValidVId, hx1_f] at hv0
              | succ k'' => cases k'' with
                | zero => simp [ValidVId, hy1nt_f] at hv0
                | succ k''' => cases k''' with
                  | zero => simp [ValidVId, hy1_f] at hv0
                  | succ _ => exact hv0
          | _ => simp only [ValidVId, allowedS2Bool, hm4.1, hm4.2.2.1, hm4.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
      · intro u hu
        rcases (hs4_sel u).mp hu with rfl | hu0
        · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · have hsv := G.hstruct.sel_valid u hu0
          exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm4.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm4.1]; exact hsv.2.2.2 i hi⟩
      · intro w c hm hnl; rw [hs4_v2c_eq] at hm
        obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm hnl
        refine ⟨L', R', hm4.2.2.1.trans hfr', hLR', hR7', ?_⟩
        cases w <;> simp only [hm4.1, hm4.2.2.2.2.1, hm4.2.2.2.2.2.1] at hok ⊢ <;> exact hok
      · intro r s c hm; rw [hs4_v2c_eq] at hm; exact G.hstruct.v2c_lat_self r s c hm
      · exact ⟨fun _ => hm4.2.2.2.2.2.2.1.trans hrigY1,
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun hr => let ⟨R', h5, h7, hf'⟩ := G.hstruct.d2_flags_ok.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨R', h5, h7, hm4.2.2.1.trans hf'⟩⟩
      · have hbp := G.hstruct.base_present
        exact ⟨fun k h1 h8 => (hs4_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
          fun j hj => (hs4_hv _).mpr (Or.inr (hbp.2.1 j hj)),
          fun i htd => (hs4_hv _).mpr (Or.inr (hbp.2.2.1 i (hm4.1 ▸ htd))),
          fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).1 L' R' (hm4.2.2.1 ▸ hfr') hR)),
            fun L' R' hfr' hL => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).2 L' R' (hm4.2.2.1 ▸ hfr') hL))⟩,
          fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨by rw [hs4_gc]; exact h1, (hs4_hv _).mpr (Or.inr h2)⟩⟩
      · intro L' R' hfr'
        have hfp := G.hstruct.flat_v2c_present L' R' (hm4.2.2.1 ▸ hfr')
        exact ⟨fun k h1 h2 => by rw [hs4_gc]; exact hfp.1 k h1 h2,
          fun j h1 h2 => by rw [hs4_gc]; exact hfp.2.1 j h1 h2,
          fun i htd h1 h2 => by rw [hs4_gc]; exact hfp.2.2 i (hm4.1 ▸ htd) h1 h2⟩
      · intro u i huv huRS hnone
        rcases (hs4_he u (.t i)).mp huv with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) | h0
        · cases h
        · cases h
        · cases h
        · cases h
        · exact G.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs4_gc])
    have hGeo4 : GeoInv B b d2' s4 := by
      refine ⟨G.hb, hStruct4,
        ⟨hm4.1.trans G.hspec.1, hm4.2.1.trans G.hspec.2.1, hm4.2.2.2.1.trans G.hspec.2.2.1,
         hm4.2.2.2.2.1.trans G.hspec.2.2.2.1, hm4.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
         hm4.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
        fun L' R' hfr' => G.hfr L' R' (hm4.2.2.1 ▸ hfr'),
        ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.2.1.symm.trans h),
         fun _ => ⟨hLm_mem, hy_sdiff, hy_ns2, ⟨αy, hα_lo, hα_hi, hα_iv, hy_f⟩⟩,
         fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
         fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩,
        ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact ⟨y, hy_memX, by simp [d2', canonicalEmb]⟩
        · rw [hm4.2.2.1, hemb_old u hu0]; exact G.verts_mem u hu0
      · intro u v huv
        rcases (hs4_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
        · exact Or.inl ⟨y, B.rPt 3, by simp [d2', canonicalEmb], by simp [canonicalEmb],
            by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sdiff).1).2⟩
        · exact Or.inl ⟨B.rPt 3, y, by simp [canonicalEmb], by simp [d2', canonicalEmb],
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sdiff).1).2⟩
        · have hu_v0 : st.hasVert u = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).1; exact (G.hstruct.edges_sub e he).2
          have hv_v0 : st.hasVert v = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).2; exact (G.hstruct.edges_sub e he).1
          rcases G.edge_spec u v h0 with ⟨x1, x2, hx1, hx2, hd⟩ | hsp
          · exact Or.inl ⟨x1, x2, by rw [hm4.2.2.1, hemb_old u hu_v0]; exact hx1,
              by rw [hm4.2.2.1, hemb_old v hv_v0]; exact hx2, hd⟩
          · right
            have lift : ∀ (a b : VId), st.hasVert a = true →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef s4.h i = true ∧ (canonicalEmb B s4.flatRun d2' a = some (B.rPt i) ∨ canonicalEmb B s4.flatRun d2' a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, s4.flatRun = some (L', R') ∧ isLat a = true ∧ s4.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
              intro a b ha h1'
              rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
              · exact Or.inl h1'
              · exact Or.inr (Or.inl ⟨i, h1', by rw [hm4.1]; exact h2', by rw [hm4.2.2.1, hemb_old a ha]; exact h3'⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm4.2.2.1.trans h1', h2', (hs4_gc a).trans h3', h4', h5'⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
            exact hsp.elim (fun h1' => Or.inl (lift u v hu_v0 h1')) (fun h1' => Or.inr (lift v u hv_v0 h1'))
      · intro u x husel huemb
        have huv := hB4.sel_sub u husel
        rw [hs4_ge u huv]
        rcases (hs4_sel u).mp husel with rfl | husel0
        · rw [ite_eq_left rfl]
          have hx : x = y := by simp [d2', canonicalEmb] at huemb; exact huemb.symm
          subst x
          have hsub : unitNbs M.X y \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 3)) ⊆
              unitNbs M.X y \ {B.rPt 3, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} := by
            refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_embedVOf]
            rcases hw with rfl | rfl
            · exact ⟨.r 3, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩
            · exact ⟨.lat (-1) 3, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))),
                by rw [hm4.2.2.1, hfr3]; simp [canonicalEmb]⟩
          exact (Finset.card_le_card hsub).trans (d2Y1_init_ext_le_four B hF.1 hLm_mem hy_sdiff)
        · have huv0 := G.hstruct.sel_sub u husel0
          have hne : u ≠ .d2 3 := fun h => by rw [h, hnot_d23] at huv0; cases huv0
          rw [ite_eq_right hne]
          have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors u) ⊆
              unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
            refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
            rw [mem_embedVOf] at hw ⊢
            obtain ⟨z, hz, hze⟩ := hw
            have hz_v0 : st.hasVert z = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) ((mem_neighbors_iff st u z).mp hz)
            exact ⟨z, (mem_neighbors_iff s4 u z).mpr (hs4_he_mono u z ((mem_neighbors_iff st u z).mp hz)),
              by rw [hm4.2.2.1, hemb_old z hz_v0]; exact hze⟩
          exact (Finset.card_le_card hsub).trans (G.ext_bound u x husel0 (by rw [← hemb_old u huv0, ← hm4.2.2.1]; exact huemb))
      · have he := G.hess
        refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
        · have hq := he.q_nbs i h1 h5
          have hve : ∀ w, st.hasEdge (.q i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ hq.1, hs4_he_mono _ _ hq.2.1,
            fun hz => hs4_he_mono _ _ (hq.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq.2.2.2.1 (hm4.2.1 ▸ hz)),
            (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws (hve ws e1)]; exact e2)⟩),
            (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr (hve wr e1)]; exact e2)⟩)⟩
        · have hq6 := he.q6_nbs
          exact ⟨hs4_he_mono _ _ hq6.1, hs4_he_mono _ _ hq6.2.1,
            fun hz => hs4_he_mono _ _ (hq6.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq6.2.2.2 (hm4.2.1 ▸ hz))⟩
        · have ht := he.t_nbs i (hm4.1 ▸ htd)
          have hve : ∀ w, st.hasEdge (.t i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ ht.1, hs4_he_mono _ _ ht.2.1,
            fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old wr (hve wr h1)]; exact h2)⟩),
            fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old ws (hve ws h1)]; exact h2)⟩)⟩
        · have hb' := he.brk_nbs h0 (hm4.1 ▸ hh') h23
          refine ⟨?_, ?_⟩
          · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
            exact ⟨ws, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old ws h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨wr, e1, e2⟩ := h5 hd
                have hwr_v : st.hasVert wr = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr hwr_v]; exact e2)⟩)⟩
          · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
            exact ⟨wr, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old wr h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨ws, e1, e2⟩ := h5 hd
                have hws_v : st.hasVert ws = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws hws_v]; exact e2)⟩)⟩
        · refine ⟨fun _ => ⟨(hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))),
              (hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩,
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.1.symm.trans h),
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩
    exact ⟨d2', refreshAll_sound hGeo4⟩
  | d2Wstar rd wS wN =>
    dsimp only [StripState.applyD2Step] at happ
    split_ifs at happ with hc
    injection happ with hst'_eq; subst hst'_eq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, rigidSub_beq_iff] at hc
    rcases hc with ⟨⟨⟨hrigY2, hLm_some⟩, hext_r3⟩, hchk⟩
    have hrig_ne : st.rigidSub ≠ .none := by rcases hrigY2 with h | h <;> (rw [h]; decide)
    obtain ⟨hF, _, _, _, _, ⟨R, hR5, hR7, hfr3⟩, _, _, hr3_c, hr3_cov, _⟩ := postMerge_rigid_base_cov P hrig_ne
    have hw_mem : wStarPt B ∈ M.X := by
      rcases hrigY2 with h | h
      · exact (G.hb.hD2_Y2a (G.hspec.2.2.2.2.2.symm.trans h)).1
      · exact (G.hb.hD2_Y2b (G.hspec.2.2.2.2.2.symm.trans h)).1
    have hy1_f : st.hasY1 = false := by
      cases h : st.hasY1; rfl; have := G.hstruct.d2_flags_ok.1 h; rcases hrigY2 with h' | h' <;> (rw [h'] at this; cases this)
    -- Automatic `st.hasWstar = false` via `lemma_3_2_rhp1_ext_le_two` + `detailed_force_exact_cover`!
    have hws_f : st.hasWstar = false := by
      cases hws_t : st.hasWstar
      · rfl
      · exfalso
        obtain ⟨L', _, hfr', _, hLm_c, hLm_mem'⟩ := geoInv_atCoord_ge3 G (c := (-1, 3)) (by omega) hLm_some
        rw [hfr3] at hfr'; injection hfr' with hp; injection hp with hL3 _; subst hL3
        have hLm_edge : st.hasEdge (.r 3) (.lat (-1) 3) = true :=
          P.hlattice_nb (.r 3) (-1, 2) (.lat (-1) 3) (-1, 3) hr3_c hLm_c (by decide)
        have hLm_cov : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
          (mem_embedVOf ..).mpr ⟨.lat (-1) 3, (mem_neighbors_iff st _ _).mpr hLm_edge, by rw [hfr3]; simp [canonicalEmb]⟩
        have hw_cov : wStarPt B ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
          (mem_embedVOf ..).mpr ⟨.d2 0, (mem_neighbors_iff st _ _).mpr ((hasEdge_symm st _ _).trans (G.hess.d2_edges.2.1 hws_t).2), by simp [canonicalEmb]⟩
        have hforce := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk
        have hext_eq := postMerge_extSet_eq_base P (u := .r 3) (x := B.rPt 3)
          (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
        have hext_card : (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card = 1 := by
          rw [← hext_eq, hforce.2.2.2.1, hext_r3]
        obtain ⟨y, hy_ext⟩ := Finset.card_pos.mp (by omega : 0 < (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card)
        have hy_ne_w : y ≠ wStarPt B := fun h => (Finset.mem_sdiff.mp hy_ext).2 (h ▸ hw_cov)
        have hy_ne_Lm : y ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := fun h => (Finset.mem_sdiff.mp hy_ext).2 (h ▸ hLm_cov)
        have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
        have hw_ne_Lm : wStarPt B ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := fun h => by
          have hsep := (d2_cert12_wstar_sep B hF).2 (-1, 3) (by decide)
          rw [h, dist_self] at hsep; linarith
        have hLm_nb : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          have hd1 : dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) = 1 := by
            rw [(rigid_h2_pin_tau3 B hF.1).2.1, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hLm_mem', hd1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by have hj : j = 4 := (by omega); rw [hj]; exact hF.1.2.2.1⟩
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · rw [isFlatRun_qPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)] at h
            have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · rw [isFlatRun_tPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)] at h
            have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · obtain ⟨_, _, _, _, _, _, _, _, _, hs2, _, _⟩ := rigid_h2_core_coords B hF.1
            have := congrArg (toFrame (B.pPt 3) (B.eVec 3)) h; rw [toFrame_latPt_eq_rLat, hs2] at this
            have hd : 1 < dist rS2 (rLat (-1) 3) := dist_rS2_rLm13_gt_one
            rw [this, dist_self] at hd; linarith
        have hw_nb : wStarPt B ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          have hdists := rigid_h2_wstar_x1_dists B hF.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hdists.2.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.qPt 3) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.tPt 3) (by simp); rw [h, dist_self] at hsep; linarith
          · have := hdists.1; rw [h, dist_self] at this; linarith
        have hsub3 : ({y, wStarPt B, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane) ⊆
            unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy_ext).1, fun hm => (Finset.mem_sdiff.mp hy_ext).2 (hr3_cov hm)⟩
          · exact hw_nb
          · exact hLm_nb
        have hcard3 : ({y, wStarPt B, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy_ne_w, hy_ne_Lm]), Finset.card_pair hw_ne_Lm]
        have hle2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card ≤ 2 :=
          lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
        have := Finset.card_le_card hsub3; omega
    have hx1_f : st.hasX1 = false := by cases h : st.hasX1; rfl; have := (G.hstruct.d2_flags_ok.2.2.1 h).1; rw [hws_f] at this; cases this
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; have := (G.hstruct.d2_flags_ok.2.2.2.1 h).1; rw [hws_f] at this; cases this
    have hrig_in : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Znt, RigidSub.Zta, RigidSub.Ztb] := by
      rcases hrigY2 with h | h <;> simp [h]
    exact ⟨d2, refreshAll_sound (installWstar_geoInv G hws_f hy1_f hx1_f hy1nt_f hrig_in hw_mem).1⟩
  | d2X1 rd wS wN =>
    dsimp only [StripState.applyD2Step] at happ
    split_ifs at happ with hc
    injection happ with hst'_eq; subst hst'_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨hws_t, hx1_f⟩, hext_s2⟩, hchk⟩
    have hnot_Znt : st.rigidSub ≠ .Znt := (rigidSub_bne_iff _ _).mp hguard
    have hrig_in5 := G.hstruct.d2_flags_ok.2.1 hws_t
    have hrig_in4 : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Zta, RigidSub.Ztb] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrig_in5 ⊢
      rcases hrig_in5 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hnot_Znt h).elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hrig_ne : st.rigidSub ≠ .none := by intro h; rw [h] at hrig_in4; simp at hrig_in4
    have hy1_f : st.hasY1 = false := by cases h : st.hasY1; rfl; have := G.hstruct.d2_flags_ok.1 h; rw [this] at hrig_in4; simp at hrig_in4
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; exact (hnot_Znt (G.hstruct.d2_flags_ok.2.2.2.1 h).2.1).elim
    obtain ⟨hF, hh2, _, _, _, ⟨R, _, _, hfr3⟩, _, hs2_v, _, _, hs2_cov⟩ := postMerge_rigid_base_cov P hrig_ne
    have hw_mem : wStarPt B ∈ M.X := G.hd2.hwstar hws_t
    have hdists := rigid_h2_wstar_x1_dists B hF.1
    have hw_cov : wStarPt B ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2)) :=
      (mem_embedVOf ..).mpr ⟨.d2 0, (mem_neighbors_iff st _ _).mpr ((hasEdge_symm st _ _).trans (G.hess.d2_edges.2.1 hws_t).1), by simp [canonicalEmb]⟩
    -- Extract the forced neighbor `x1 ∈ M.extSet (.s 2)` via `detailed_force_exact_cover`
    have hforce := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk
    have hext_eq := postMerge_extSet_eq_base P (u := .s 2) (x := B.sPt 2)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hext_card : (unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2))).card = 1 := by
      rw [← hext_eq, hforce.2.2.2.1, hext_s2]
    obtain ⟨x1, hx1_ext⟩ := Finset.card_pos.mp (by omega : 0 < (unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2))).card)
    have hx1_sdiff : x1 ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B} := by
      rw [Finset.mem_sdiff] at hx1_ext ⊢
      refine ⟨hx1_ext.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hx1_ext.2 (h ▸ hs2_cov (by simp)),
        fun h => hx1_ext.2 (h ▸ hs2_cov (by simp)),
        fun h => hx1_ext.2 (h ▸ hs2_cov (by simp)),
        fun h => hx1_ext.2 (h ▸ hw_cov)⟩
    have hx1_memX : x1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sdiff).1).1
    obtain ⟨αx, hα_lo, hα_hi, hα_iv, hx1_f_eq, hx1_w_iff⟩ := d2_x1_angle_enclosure B hF.1 hw_mem hx1_sdiff
    set adjW := (st.rigidSub == RigidSub.Y2b || st.rigidSub == RigidSub.Ztb)
    -- Pin `x1 = x1PinPt B` if `adjW = true`, else `dist x1 (wStarPt B) ≠ 1`!
    have hx1_branch : if adjW = true then x1 = x1PinPt B else dist x1 (wStarPt B) ≠ 1 := by
      by_cases hadj : adjW = true
      · rw [ite_eq_left hadj]
        have hxpin_mem : x1PinPt B ∈ M.X := by
          simp only [adjW, Bool.or_eq_true, rigidSub_beq_iff] at hadj
          rcases hadj with h | h
          · exact (G.hb.hD2_Y2b (G.hspec.2.2.2.2.2.symm.trans h)).2
          · exact (G.hb.hD2_Ztb (G.hspec.2.2.2.2.2.symm.trans h)).2.2
        -- `{wStarPt B, x1PinPt B, x1} ⊆ unitNbs s_2 \ {q_2, t_1, r_3}` (`card ≤ 2`), and `x1 ≠ w*`, `x1PinPt ≠ w*` ⇒ `x1 = x1PinPt B`!
        by_contra hne_pin
        have hx1_ne_w : x1 ≠ wStarPt B := by
          have h := (Finset.mem_sdiff.mp hx1_sdiff).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
        have hpin_ne_w : x1PinPt B ≠ wStarPt B := fun h => by have := hdists.2.2.2; rw [h, dist_self] at this; linarith
        have hw_in : wStarPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hdists.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.qPt 2) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.tPt 1) (by simp); rw [h, dist_self] at hsep; linarith
          · have := hdists.2.1; rw [h, dist_self] at this; linarith
        have hpin_in : x1PinPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxpin_mem, by rw [dist_comm]; exact hdists.2.2.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hsep := (d2_cert12_x1pin_sep B hF).1 (B.qPt 2) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_x1pin_sep B hF).1 (B.tPt 1) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_x1pin_sep B hF).1 (B.rPt 3) (by simp); rw [h, dist_self] at hsep; linarith
        have hsub3 : ({x1, x1PinPt B, wStarPt B} : Finset Plane) ⊆ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1_sdiff).1, fun hm => (Finset.mem_sdiff.mp hx1_sdiff).2 (by simp at hm ⊢; tauto)⟩
          · exact hpin_in
          · exact hw_in
        have hcard3 : ({x1, x1PinPt B, wStarPt B} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne_pin, hx1_ne_w]), Finset.card_pair hpin_ne_w]
        have hle2 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card ≤ 2 :=
          lemma_3_2_sh_ext_le_two B (Or.inl rfl) hF.1.1
        have := Finset.card_le_card hsub3; omega
      · rw [ite_eq_right hadj]
        have hxpin_out : x1PinPt B ∉ M.X := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrig_in4
          rcases hrig_in4 with h | h | h | h
          · exact (G.hb.hD2_Y2a (G.hspec.2.2.2.2.2.symm.trans h)).2
          · exact (hadj (by dsimp only [adjW]; rw [h]; decide)).elim
          · exact (G.hb.hD2_Zta (G.hspec.2.2.2.2.2.symm.trans h)).2.2
          · exact (hadj (by dsimp only [adjW]; rw [h]; decide)).elim
        exact fun hd => hxpin_out (hx1_w_iff.mp hd ▸ hx1_memX)
    -- Build `GeoInv B b d2' (st.installX1 adjW)` with `d2' := { d2 with x1Pt := x1 }`
    have hnot_d21 : st.hasVert (.d2 1) = false := by
      cases hv : st.hasVert (.d2 1); rfl; have := G.hstruct.valid_vid (.d2 1) hv; simp [ValidVId, hx1_f] at this
    have hd20_v : st.hasVert (.d2 0) = true :=
      edge_snd_hasVert (StructInv.toBasic G.hstruct) ((hasEdge_symm st _ _).trans (G.hess.d2_edges.2.1 hws_t).1)
    have ht1_v : st.hasVert (.t 1) = true := G.hstruct.base_present.2.2.1 1 (by rw [hh2]; decide)
    set d2' : ActiveD2Pts := { d2 with x1Pt := x1 }
    set s0 : StripState := { st with hasX1 := true }
    set s1 := s0.addVert (.d2 1) 4
    set s2 := s1.addEdge (.d2 1) (.s 2)
    set v2 := if adjW then VId.d2 0 else VId.t 1
    set s3 := s2.addEdge (.d2 1) v2
    set s4 := s3.addSel (.d2 1)
    have hinst_eq : st.installX1 adjW = s4 := by
      dsimp only [StripState.installX1, s4, s3, v2, s2, s1, s0]; cases adjW <;> rfl
    rw [hinst_eq]
    rcases addVert_fields s0 (.d2 1) 4 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
      hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
    rcases addEdge_fields s1 (.d2 1) (.s 2) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
      hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
    rcases addEdge_fields s2 (.d2 1) v2 with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
      hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_ext, hf3_v2c⟩
    rcases addSel_fields s3 (.d2 1) with ⟨hf4_h, hf4_z, hf4_fr, hf4_sr, hf4_eL, hf4_eR, hf4_rig,
      hf4_y1, hf4_ws, hf4_x1, hf4_ynt, hf4_v, hf4_edg, hf4_ext, hf4_v2c⟩
    let hB0 := StructInv.toBasic G.hstruct
    have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
      hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
    have hs1_v_d1 : s1.hasVert (.d2 1) = true := (hasVert_addVert s0 (.d2 1) 4 (.d2 1)).mpr (Or.inl rfl)
    have hs1_v_s2 : s1.hasVert (.s 2) = true := (hasVert_addVert s0 (.d2 1) 4 (.s 2)).mpr (Or.inr hs2_v)
    have hs1_v_v2 : s1.hasVert v2 = true := (hasVert_addVert s0 (.d2 1) 4 v2).mpr (Or.inr (by dsimp only [v2]; split_ifs; exact hd20_v; exact ht1_v))
    have hs2_v_eq : s2.verts = s1.verts := hf2_v
    have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
    have hs4_v_eq : s4.verts = s1.verts := hf4_v.trans hs3_v_eq
    have hs4_ext_eq : s4.ext = s1.ext := hf4_ext.trans (hf3_ext.trans hf2_ext)
    have hs3_sel_eq : s3.sel = st.sel := hf3_sel.trans (hf2_sel.trans hf1_sel)
    have hs4_v2c_eq : s4.v2c = st.v2c := hf4_v2c.trans (hf3_v2c.trans (hf2_v2c.trans hf1_v2c))
    have hs1_edg_eq : s1.edges = st.edges := hf1_edg
    have hs4_edg_eq : s4.edges = s3.edges := hf4_edg
    have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 1) 4
    have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d1 hs1_v_s2
    have hB3 : BasicInv s3 := basicInv_addEdge hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d1)
      (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_v2)
    have hB4 : BasicInv s4 := basicInv_addSel hB3 (by simpa only [StripState.hasVert, hs3_v_eq] using hs1_v_d1)
    have hm4 : s4.h = st.h ∧ s4.z = st.z ∧ s4.flatRun = st.flatRun ∧ s4.srAdj = st.srAdj ∧
        s4.eL = st.eL ∧ s4.eR = st.eR ∧ s4.rigidSub = st.rigidSub ∧
        s4.hasY1 = false ∧ s4.hasWstar = true ∧ s4.hasX1 = true ∧ s4.hasY1nt = false ∧
        s4.v2c = st.v2c :=
      ⟨hf4_h.trans (hf3_h.trans (hf2_h.trans hf1_h)),
       hf4_z.trans (hf3_z.trans (hf2_z.trans hf1_z)),
       hf4_fr.trans (hf3_fr.trans (hf2_fr.trans hf1_fr)),
       hf4_sr.trans (hf3_sr.trans (hf2_sr.trans hf1_sr)),
       hf4_eL.trans (hf3_eL.trans (hf2_eL.trans hf1_eL)),
       hf4_eR.trans (hf3_eR.trans (hf2_eR.trans hf1_eR)),
       hf4_rig.trans (hf3_rig.trans (hf2_rig.trans hf1_rig)),
       hf4_y1.trans (hf3_y1.trans (hf2_y1.trans (hf1_y1.trans hy1_f))),
       hf4_ws.trans (hf3_ws.trans (hf2_ws.trans (hf1_ws.trans hws_t))),
       hf4_x1.trans (hf3_x1.trans (hf2_x1.trans hf1_x1)),
       hf4_ynt.trans (hf3_ynt.trans (hf2_ynt.trans (hf1_ynt.trans hy1nt_f))),
       hs4_v2c_eq⟩
    have hs4_hv : ∀ u, s4.hasVert u = true ↔ u = .d2 1 ∨ st.hasVert u = true := fun u => by
      have : s4.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs4_v_eq]
      rw [this, hasVert_addVert]; rfl
    have hs4_sel : ∀ u, s4.isSel u = true ↔ u = .d2 1 ∨ st.isSel u = true := fun u => by
      rw [isSel_addSel]; simp only [StripState.isSel, hs3_sel_eq]
    have hd1_ne_v2 : VId.d2 1 ≠ v2 := by dsimp only [v2]; split_ifs <;> decide
    have hs4_he : ∀ u v, s4.hasEdge u v = true ↔
        ((u = .d2 1 ∧ v = v2) ∨ (u = v2 ∧ v = .d2 1)) ∨
        ((u = .d2 1 ∧ v = .s 2) ∨ (u = .s 2 ∧ v = .d2 1)) ∨
        st.hasEdge u v = true := fun u v => by
      have : s4.hasEdge u v = s3.hasEdge u v := by simp only [StripState.hasEdge, hs4_edg_eq]
      rw [this, hasEdge_addEdge, hasEdge_addEdge]
      have h1e : s1.hasEdge u v = st.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
      rw [h1e]
      constructor
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr h0)
      · rintro (hp | hp | h0)
        · exact Or.inl ⟨hd1_ne_v2, hp⟩
        · exact Or.inr (Or.inl ⟨fun h => VId.noConfusion h, hp⟩)
        · exact Or.inr (Or.inr h0)
    have hs4_he_mono : ∀ u v, st.hasEdge u v = true → s4.hasEdge u v = true := fun u v h =>
      (hs4_he u v).mpr (Or.inr (Or.inr h))
    have hs4_ge : ∀ u, s4.hasVert u = true → s4.getExt u = if u = .d2 1 then 4 else st.getExt u := fun u hu => by
      have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs4_v_eq] using hu
      have hge1 : s4.getExt u = s1.getExt u := by simp only [StripState.getExt, hs4_ext_eq]
      rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 1) 4 u hu1]
      by_cases hu1' : u = .d2 1
      · rw [ite_eq_left hu1', ite_eq_left hu1', ite_eq_right (by show ¬st.hasVert (.d2 1) = true; rw [hnot_d21]; decide)]
      · rw [ite_eq_right hu1', ite_eq_right hu1']; rfl
    have hs4_gc : ∀ w, s4.getCoord w = st.getCoord w := fun w => by simp only [StripState.getCoord, hs4_v2c_eq]
    have hs4_ga : ∀ c, s4.getAtCoord c = st.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs4_v2c_eq]
    have hemb_old : ∀ u, st.hasVert u = true → canonicalEmb B st.flatRun d2' u = canonicalEmb B st.flatRun d2 u :=
      fun u hu => canonicalEmb_eq_of_d2_unused (d2 := d2) (d2' := d2') G (fun h => (by cases hx1_f.symm.trans h)) (fun _ => rfl) (fun _ => rfl) hu
    have hStruct4 : StructInv s4 := by
      refine ⟨hB4.verts_nodup, hB4.sel_nodup, hB4.sel_sub, hB4.edges_sub, hB4.edges_irrefl,
        hB4.ext_nodup, hB4.ext_keys, hB4.v2c_nodup_fst, hB4.v2c_nodup_snd, hB4.v2c_sub,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h; rw [hs4_gc]; exact G.hstruct.lat_in_v2c r s hv0
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h
        obtain ⟨d, hd, hs⟩ := G.hstruct.lat_has_occ r s hv0; exact ⟨d, hd, by rw [hs4_ga]; exact hs⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact hm4.2.2.2.2.2.2.2.2.2.1
        · have hv0 := G.hstruct.valid_vid u hu0
          cases u with
          | d2 k =>
            cases k with
            | zero => exact hm4.2.2.2.2.2.2.2.2.1
            | succ k' => cases k' with
              | zero => simp [ValidVId, hx1_f] at hv0
              | succ k'' => cases k'' with
                | zero => simp [ValidVId, hy1nt_f] at hv0
                | succ k''' => cases k''' with
                  | zero => simp [ValidVId, hy1_f] at hv0
                  | succ _ => exact hv0
          | _ => simp only [ValidVId, allowedS2Bool, hm4.1, hm4.2.2.1, hm4.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
      · intro u hu
        rcases (hs4_sel u).mp hu with rfl | hu0
        · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · have hsv := G.hstruct.sel_valid u hu0
          exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm4.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm4.1]; exact hsv.2.2.2 i hi⟩
      · intro w c hm hnl; rw [hs4_v2c_eq] at hm
        obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm hnl
        refine ⟨L', R', hm4.2.2.1.trans hfr', hLR', hR7', ?_⟩
        cases w <;> simp only [hm4.1, hm4.2.2.2.2.1, hm4.2.2.2.2.2.1] at hok ⊢ <;> exact hok
      · intro r s c hm; rw [hs4_v2c_eq] at hm; exact G.hstruct.v2c_lat_self r s c hm
      · exact ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
          fun _ => hm4.2.2.2.2.2.2.1 ▸ hrig_in5,
          fun _ => ⟨hm4.2.2.2.2.2.2.2.2.1, hm4.2.2.2.2.2.2.1 ▸ hrig_in4⟩,
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun hr => let ⟨R', h5, h7, hf'⟩ := G.hstruct.d2_flags_ok.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨R', h5, h7, hm4.2.2.1.trans hf'⟩⟩
      · have hbp := G.hstruct.base_present
        exact ⟨fun k h1 h8 => (hs4_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
          fun j hj => (hs4_hv _).mpr (Or.inr (hbp.2.1 j hj)),
          fun i htd => (hs4_hv _).mpr (Or.inr (hbp.2.2.1 i (hm4.1 ▸ htd))),
          fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).1 L' R' (hm4.2.2.1 ▸ hfr') hR)),
            fun L' R' hfr' hL => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).2 L' R' (hm4.2.2.1 ▸ hfr') hL))⟩,
          fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨by rw [hs4_gc]; exact h1, (hs4_hv _).mpr (Or.inr h2)⟩⟩
      · intro L' R' hfr'
        have hfp := G.hstruct.flat_v2c_present L' R' (hm4.2.2.1 ▸ hfr')
        exact ⟨fun k h1 h2 => by rw [hs4_gc]; exact hfp.1 k h1 h2,
          fun j h1 h2 => by rw [hs4_gc]; exact hfp.2.1 j h1 h2,
          fun i htd h1 h2 => by rw [hs4_gc]; exact hfp.2.2 i (hm4.1 ▸ htd) h1 h2⟩
      · intro u i huv huRS hnone
        rcases (hs4_he u (.t i)).mp huv with (⟨rfl, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) | h0
        · dsimp only [v2] at h
          by_cases hadj : adjW = true
          · rw [ite_eq_left hadj] at h; cases h
          · rw [ite_eq_right hadj] at h; injection h with hi; subst hi; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · cases h
        · cases h
        · cases h
        · exact G.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs4_gc])
    have hGeo4 : GeoInv B b d2' s4 := by
      refine ⟨G.hb, hStruct4,
        ⟨hm4.1.trans G.hspec.1, hm4.2.1.trans G.hspec.2.1, hm4.2.2.2.1.trans G.hspec.2.2.1,
         hm4.2.2.2.2.1.trans G.hspec.2.2.2.1, hm4.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
         hm4.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
        fun L' R' hfr' => G.hfr L' R' (hm4.2.2.1 ▸ hfr'),
        ⟨fun _ => hw_mem,
         fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
         fun _ => ⟨hw_mem, hx1_sdiff, by rw [hm4.2.2.2.2.2.2.1]; exact hx1_branch, ⟨αx, hα_lo, hα_hi, hα_iv, hx1_f_eq⟩⟩,
         fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩,
        ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact ⟨x1, hx1_memX, by simp [d2', canonicalEmb]⟩
        · rw [hm4.2.2.1, hemb_old u hu0]; exact G.verts_mem u hu0
      · intro u v huv
        rcases (hs4_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
        · by_cases hadj : adjW = true
          · have hxpin : x1 = x1PinPt B := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .d2 0 := by simp [v2, hadj]
            rw [hv2]; exact Or.inl ⟨x1, wStarPt B, by simp [d2', canonicalEmb], by simp [canonicalEmb], hxpin ▸ hdists.2.2.2⟩
          · have hv2 : v2 = .t 1 := by simp [v2, hadj]
            rw [hv2]; exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · by_cases hadj : adjW = true
          · have hxpin : x1 = x1PinPt B := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .d2 0 := by simp [v2, hadj]
            rw [hv2]; exact Or.inl ⟨wStarPt B, x1, by simp [canonicalEmb], by simp [d2', canonicalEmb], by rw [dist_comm]; exact hxpin ▸ hdists.2.2.2⟩
          · have hv2 : v2 = .t 1 := by simp [v2, hadj]
            rw [hv2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · exact Or.inl ⟨x1, B.sPt 2, by simp [d2', canonicalEmb], by simp [canonicalEmb],
            by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sdiff).1).2⟩
        · exact Or.inl ⟨B.sPt 2, x1, by simp [canonicalEmb], by simp [d2', canonicalEmb],
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sdiff).1).2⟩
        · have hu_v0 : st.hasVert u = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).1; exact (G.hstruct.edges_sub e he).2
          have hv_v0 : st.hasVert v = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).2; exact (G.hstruct.edges_sub e he).1
          rcases G.edge_spec u v h0 with ⟨x1', x2', hx1', hx2', hd⟩ | hsp
          · exact Or.inl ⟨x1', x2', by rw [hm4.2.2.1, hemb_old u hu_v0]; exact hx1',
              by rw [hm4.2.2.1, hemb_old v hv_v0]; exact hx2', hd⟩
          · right
            have lift : ∀ (a b : VId), st.hasVert a = true →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef s4.h i = true ∧ (canonicalEmb B s4.flatRun d2' a = some (B.rPt i) ∨ canonicalEmb B s4.flatRun d2' a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, s4.flatRun = some (L', R') ∧ isLat a = true ∧ s4.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
              intro a b ha h1'
              rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
              · exact Or.inl h1'
              · exact Or.inr (Or.inl ⟨i, h1', by rw [hm4.1]; exact h2', by rw [hm4.2.2.1, hemb_old a ha]; exact h3'⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm4.2.2.1.trans h1', h2', (hs4_gc a).trans h3', h4', h5'⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
            exact hsp.elim (fun h1' => Or.inl (lift u v hu_v0 h1')) (fun h1' => Or.inr (lift v u hv_v0 h1'))
      · intro u x husel huemb
        have huv := hB4.sel_sub u husel
        rw [hs4_ge u huv]
        rcases (hs4_sel u).mp husel with rfl | husel0
        · rw [ite_eq_left rfl]
          have hx : x = x1 := by simp [d2', canonicalEmb] at huemb; exact huemb.symm
          subst x
          by_cases hadj : adjW = true
          · have hxpin : x1 = x1PinPt B := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .d2 0 := by simp [v2, hadj]
            have hne_sw : B.sPt 2 ≠ wStarPt B := fun h => by have := hdists.1; rw [h, dist_self] at this; linarith
            have hsub : ({B.sPt 2, wStarPt B} : Finset Plane) ⊆
                unitNbs M.X x1 ∩ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1)) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [Finset.mem_inter, mem_embedVOf]
              rcases hw with rfl | rfl
              · exact ⟨Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), hxpin ▸ hdists.2.2.1⟩,
                  ⟨.s 2, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩⟩
              · exact ⟨Finset.mem_filter.mpr ⟨hw_mem, hxpin ▸ hdists.2.2.2⟩,
                  ⟨.d2 0, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, hv2.symm⟩))), by simp [canonicalEmb]⟩⟩
            have hcard2 : 2 ≤ (unitNbs M.X x1 ∩ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1))).card := by
              calc 2 = ({B.sPt 2, wStarPt B} : Finset Plane).card := (Finset.card_pair hne_sw).symm
                _ ≤ _ := Finset.card_le_card hsub
            have hdeg6 := M.deg_le_six hx1_memX
            have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X x1)
              (embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1)))
            omega
          · have hxw : dist x1 (wStarPt B) ≠ 1 := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .t 1 := by simp [v2, hadj]
            have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
            have hsub : unitNbs M.X x1 \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1)) ⊆
                unitNbs M.X x1 \ {B.sPt 2, B.tPt 1} := by
              refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_embedVOf]
              rcases hw with rfl | rfl
              · exact ⟨.s 2, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩
              · exact ⟨.t 1, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, hv2.symm⟩))), by simp [canonicalEmb, htd1]⟩
            exact (Finset.card_le_card hsub).trans (d2X1_init_ext_le_four B hF.1 hw_mem hx1_sdiff hxw)
        · have huv0 := G.hstruct.sel_sub u husel0
          have hne : u ≠ .d2 1 := fun h => by rw [h, hnot_d21] at huv0; cases huv0
          rw [ite_eq_right hne]
          have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors u) ⊆
              unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
            refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
            rw [mem_embedVOf] at hw ⊢
            obtain ⟨z, hz, hze⟩ := hw
            have hz_v0 : st.hasVert z = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) ((mem_neighbors_iff st u z).mp hz)
            exact ⟨z, (mem_neighbors_iff s4 u z).mpr (hs4_he_mono u z ((mem_neighbors_iff st u z).mp hz)),
              by rw [hm4.2.2.1, hemb_old z hz_v0]; exact hze⟩
          exact (Finset.card_le_card hsub).trans (G.ext_bound u x husel0 (by rw [← hemb_old u huv0, ← hm4.2.2.1]; exact huemb))
      · have he := G.hess
        refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
        · have hq := he.q_nbs i h1 h5
          have hve : ∀ w, st.hasEdge (.q i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ hq.1, hs4_he_mono _ _ hq.2.1,
            fun hz => hs4_he_mono _ _ (hq.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq.2.2.2.1 (hm4.2.1 ▸ hz)),
            (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws (hve ws e1)]; exact e2)⟩),
            (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr (hve wr e1)]; exact e2)⟩)⟩
        · have hq6 := he.q6_nbs
          exact ⟨hs4_he_mono _ _ hq6.1, hs4_he_mono _ _ hq6.2.1,
            fun hz => hs4_he_mono _ _ (hq6.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq6.2.2.2 (hm4.2.1 ▸ hz))⟩
        · have ht := he.t_nbs i (hm4.1 ▸ htd)
          have hve : ∀ w, st.hasEdge (.t i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ ht.1, hs4_he_mono _ _ ht.2.1,
            fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old wr (hve wr h1)]; exact h2)⟩),
            fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old ws (hve ws h1)]; exact h2)⟩)⟩
        · have hb' := he.brk_nbs h0 (hm4.1 ▸ hh') h23
          refine ⟨?_, ?_⟩
          · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
            exact ⟨ws, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old ws h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨wr, e1, e2⟩ := h5 hd
                have hwr_v : st.hasVert wr = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr hwr_v]; exact e2)⟩)⟩
          · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
            exact ⟨wr, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old wr h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨ws, e1, e2⟩ := h5 hd
                have hws_v : st.hasVert ws = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws hws_v]; exact e2)⟩)⟩
        · refine ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
            fun _ => ⟨hs4_he_mono _ _ (he.d2_edges.2.1 hws_t).1, hs4_he_mono _ _ (he.d2_edges.2.1 hws_t).2⟩,
            fun _ => ⟨(hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))), ?_⟩,
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩
          rw [hm4.2.2.2.2.2.2.1]
          by_cases hadj : adjW = true
          · rw [ite_eq_left hadj]; exact (hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, by simp [v2, hadj]⟩))
          · rw [ite_eq_right hadj]
            refine ⟨(hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, by simp [v2, hadj]⟩)), ?_⟩
            cases hed : s4.hasEdge (.d2 1) (.d2 0)
            · rfl
            · exfalso
              have hv2 : v2 = .t 1 := by simp [v2, hadj]
              rcases (hs4_he (.d2 1) (.d2 0)).mp hed with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) | h0
              · rw [hv2] at h; cases h
              · rw [hv2] at h; cases h
              · cases h
              · cases h
              · have hv1 := edge_snd_hasVert (StructInv.toBasic G.hstruct) ((hasEdge_symm st _ _).trans h0)
                rw [hnot_d21] at hv1; cases hv1
    exact ⟨d2', refreshAll_sound hGeo4⟩
  | d2Z rd notouch wS_s2 wN_s2 wS_r3 wN_r3 =>
    dsimp only [StripState.applyD2Step] at happ
    have hc : (!st.hasWstar && st.getExt (VId.s 2) == 2 && st.getExt (VId.r 3) == 2 &&
        st.checkWitness wS_s2 wN_s2 false (some (VId.s 2)) &&
        st.checkWitness wS_r3 wN_r3 false (some (VId.r 3))) = true := by
      by_contra hnc; rw [ite_eq_right hnc] at happ; cases happ
    rw [ite_eq_left hc] at happ
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨hws_f, hext_s2⟩, hext_r3⟩, hchk_s2⟩, hchk_r3⟩
    have hx1_f : st.hasX1 = false := by cases h : st.hasX1; rfl; have := (G.hstruct.d2_flags_ok.2.2.1 h).1; rw [hws_f] at this; cases this
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; have := (G.hstruct.d2_flags_ok.2.2.2.1 h).1; rw [hws_f] at this; cases this
    -- Determine `st.rigidSub` from `notouch`
    have hrig_eq_W : st.installWstar.rigidSub = st.rigidSub := by
      dsimp only [StripState.installWstar]
      have hf1 := addVert_fields { st with hasWstar := true } (.d2 0) 4
      have hf2 := addEdge_fields ({ st with hasWstar := true }.addVert (.d2 0) 4) (.d2 0) (.s 2)
      have hf3 := addEdge_fields (({ st with hasWstar := true }.addVert (.d2 0) 4).addEdge (.d2 0) (.s 2)) (.d2 0) (.r 3)
      have hf4 := addSel_fields ((({ st with hasWstar := true }.addVert (.d2 0) 4).addEdge (.d2 0) (.s 2)).addEdge (.d2 0) (.r 3)) (.d2 0)
      exact hf4.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1))
    have hrig_case : if notouch then st.rigidSub = .Znt else st.rigidSub = .Zta ∨ st.rigidSub = .Ztb := by
      cases notouch
      · simp only [Bool.false_eq_true, ↓reduceIte] at happ ⊢
        by_cases hnt : (st.installWstar.rigidSub != RigidSub.Zta && st.installWstar.rigidSub != RigidSub.Ztb) = true
        · rw [ite_eq_left hnt] at happ; cases happ
        · rw [hrig_eq_W] at hnt
          simp only [Bool.and_eq_true, rigidSub_bne_iff, not_and_or, not_not] at hnt; exact hnt
      · simp only [↓reduceIte] at happ ⊢
        by_cases hnt : (st.installWstar.rigidSub != RigidSub.Znt) = true
        · rw [ite_eq_left hnt] at happ; cases happ
        · rw [hrig_eq_W] at hnt
          by_contra hne; exact hnt ((rigidSub_bne_iff _ _).mpr hne)
    have hrig_in5 : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Znt, RigidSub.Zta, RigidSub.Ztb] := by
      cases notouch
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrig_case; rcases hrig_case with h | h <;> simp [h]
      · simp only [↓reduceIte] at hrig_case; simp [hrig_case]
    have hrig_ne : st.rigidSub ≠ .none := by intro h; rw [h] at hrig_in5; simp at hrig_in5
    have hy1_f : st.hasY1 = false := by cases h : st.hasY1; rfl; have := G.hstruct.d2_flags_ok.1 h; rw [this] at hrig_in5; simp at hrig_in5
    obtain ⟨hF, hh2, _, _, _, ⟨R, hR5, hR7, hfr3⟩, hr3_v, hs2_v, hr3_c, hr3_cov, hs2_cov⟩ := postMerge_rigid_base_cov P hrig_ne
    -- Apply `detailed_force_exact_cover` to BOTH `s_2` and `r_3`, then `d2_Z_forces_wstar_and_y1`!
    have hforce_s2 := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk_s2
    have hforce_r3 := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk_r3
    have hext_s2_eq := postMerge_extSet_eq_base P (u := .s 2) (x := B.sPt 2)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hext_r3_eq := postMerge_extSet_eq_base P (u := .r 3) (x := B.rPt 3)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hcard_s2 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card = 2 := by
      have hge2 : 2 ≤ (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card := by
        have hsub := Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.sPt 2))) hs2_cov
        have hc := Finset.card_le_card hsub
        rw [← hext_s2_eq, hforce_s2.2.2.2.1, hext_s2] at hc; exact hc
      have hle2 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card ≤ 2 :=
        lemma_3_2_sh_ext_le_two B (Or.inl rfl) hF.1.1
      omega
    have hcard_r3 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card = 2 := by
      have hge2 : 2 ≤ (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card := by
        have hsub := Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.rPt 3))) hr3_cov
        have hc := Finset.card_le_card hsub
        rw [← hext_r3_eq, hforce_r3.2.2.2.1, hext_r3] at hc; exact hc
      have hle2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card ≤ 2 :=
        lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
      omega
    obtain ⟨hw_in_s2, _, y1, hy1_sdiff, αy1, hα_lo, hα_hi, _, hy1_f_eq, hy1_touch_iff, hy1_gt⟩ :=
      d2_Z_forces_wstar_and_y1 B hF.1 hcard_s2 hcard_r3
    have hw_mem : wStarPt B ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_in_s2).1).1
    obtain ⟨GW, hmW⟩ := installWstar_geoInv G hws_f hy1_f hx1_f hy1nt_f hrig_in5 hw_mem
    generalize st.installWstar = stW at happ GW hmW
    cases notouch with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at happ hrig_case
      have hcond_f : (stW.rigidSub != RigidSub.Zta && stW.rigidSub != RigidSub.Ztb) = false := by
        rw [hmW.2.2.2.2.2.2.1]; rcases hrig_case with h | h <;> rw [h] <;> decide
      rw [ite_eq_right (by rw [hcond_f]; decide)] at happ
      injection happ with hst'_eq; subst hst'_eq
      have hLm_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X := by
        rcases hrig_case with h | h
        · exact (G.hb.hD2_Zta (G.hspec.2.2.2.2.2.symm.trans h)).2.1
        · exact (G.hb.hD2_Ztb (G.hspec.2.2.2.2.2.symm.trans h)).2.1
      have hocc_Lm : ∃ d ∈ eisDirs, (stW.getAtCoord (-1 + d.1, 3 + d.2)).isSome = true := by
        refine ⟨(0, -1), by decide, ?_⟩
        have hr3_cW : stW.getCoord (.r 3) = some (-1, 2) := by
          simp only [StripState.getCoord, hmW.2.2.2.2.2.2.2.2.2.2.2]; exact hr3_c
        have hga := (getCoord_iff_getAtCoord GW.hstruct.v2c_nodup_fst GW.hstruct.v2c_nodup_snd (.r 3) (-1, 2)).mp hr3_cW
        change (stW.getAtCoord (-1, 2)).isSome = true; rw [hga]; rfl
      have hadd := addLatSite_geoInv GW (hmW.2.2.1.trans hfr3) (-1, 3) hocc_Lm hLm_mem (Or.inr (by omega))
        (fun _ => by decide)
      exact ⟨d2, refreshAll_sound hadd.1⟩
    | true =>
      simp only [↓reduceIte] at happ hrig_case
      dsimp only at hguard
      have hrigZnt : st.rigidSub = .Znt := hrig_case
      have hcond_f : (stW.rigidSub != RigidSub.Znt) = false := by rw [hmW.2.2.2.2.2.2.1, hrigZnt]; decide
      rw [ite_eq_right (by rw [hcond_f]; decide)] at happ
      injection happ with hst'_eq; subst hst'_eq
      obtain ⟨L0, _, hfr0, _, _, hL03_mem'⟩ := geoInv_atCoord_ge3 G (c := (0, 3)) (by omega) hguard
      rw [hfr3] at hfr0; injection hfr0 with hp; injection hp with hL3 _; subst hL3
      have hL03_mem : latPt (B.pPt 3) (B.eVec 3) (0, 3) ∈ M.X := hL03_mem'
      have hLm_out : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∉ M.X :=
        (G.hb.hD2_Znt (G.hspec.2.2.2.2.2.symm.trans hrigZnt)).2
      have hy1_memX : y1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).1
      have hy1_nt3 : dist y1 (B.tPt 3) ≠ 1 := fun hd => hLm_out (hy1_touch_iff.mp hd ▸ hy1_memX)
      have hα_gt : Real.pi / 3 < αy1 := hy1_gt hy1_nt3
      have hy1_ne_w : y1 ≠ wStarPt B := by
        have h := (Finset.mem_sdiff.mp hy1_sdiff).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
      have hnot_d22 : stW.hasVert (.d2 2) = false := by
        cases hv : stW.hasVert (.d2 2); rfl; have := GW.hstruct.valid_vid (.d2 2) hv; simp [ValidVId, hmW.2.2.2.2.2.2.2.2.2.2.1] at this
      have hr3_vW : stW.hasVert (.r 3) = true := GW.hstruct.v2c_sub (.r 3) (-1, 2)
        ((getCoord_eq_some_iff GW.hstruct.v2c_nodup_fst _ _).mp (by simp only [StripState.getCoord, hmW.2.2.2.2.2.2.2.2.2.2.2]; exact hr3_c))
      -- Build `GeoInv B b d2' s3` with `d2' := { d2 with y1Pt := y1 }`
      set d2' : ActiveD2Pts := { d2 with y1Pt := y1 }
      set s0 : StripState := { stW with hasY1nt := true }
      set s1 := s0.addVert (.d2 2) 5
      set s2 := s1.addEdge (.d2 2) (.r 3)
      set s3 := s2.addSel (.d2 2)
      rcases addVert_fields s0 (.d2 2) 5 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
        hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
      rcases addEdge_fields s1 (.d2 2) (.r 3) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
        hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
      rcases addSel_fields s2 (.d2 2) with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
        hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_edg, hf3_ext, hf3_v2c⟩
      let hB0 := StructInv.toBasic GW.hstruct
      have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
        hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
      have hs1_v_d2 : s1.hasVert (.d2 2) = true := (hasVert_addVert s0 (.d2 2) 5 (.d2 2)).mpr (Or.inl rfl)
      have hs1_v_r3 : s1.hasVert (.r 3) = true := (hasVert_addVert s0 (.d2 2) 5 (.r 3)).mpr (Or.inr hr3_vW)
      have hs2_v_eq : s2.verts = s1.verts := hf2_v
      have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
      have hs3_ext_eq : s3.ext = s1.ext := hf3_ext.trans hf2_ext
      have hs2_sel_eq : s2.sel = stW.sel := hf2_sel.trans hf1_sel
      have hs3_v2c_eq : s3.v2c = stW.v2c := hf3_v2c.trans (hf2_v2c.trans hf1_v2c)
      have hs1_edg_eq : s1.edges = stW.edges := hf1_edg
      have hs3_edg_eq : s3.edges = s2.edges := hf3_edg
      have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 2) 5
      have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d2 hs1_v_r3
      have hB3 : BasicInv s3 := basicInv_addSel hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d2)
      have hm3 : s3.h = stW.h ∧ s3.z = stW.z ∧ s3.flatRun = stW.flatRun ∧ s3.srAdj = stW.srAdj ∧
          s3.eL = stW.eL ∧ s3.eR = stW.eR ∧ s3.rigidSub = stW.rigidSub ∧
          s3.hasY1 = false ∧ s3.hasWstar = true ∧ s3.hasX1 = false ∧ s3.hasY1nt = true ∧
          s3.v2c = stW.v2c :=
        ⟨hf3_h.trans (hf2_h.trans hf1_h), hf3_z.trans (hf2_z.trans hf1_z), hf3_fr.trans (hf2_fr.trans hf1_fr),
         hf3_sr.trans (hf2_sr.trans hf1_sr), hf3_eL.trans (hf2_eL.trans hf1_eL), hf3_eR.trans (hf2_eR.trans hf1_eR),
         hf3_rig.trans (hf2_rig.trans hf1_rig),
         hf3_y1.trans (hf2_y1.trans (hf1_y1.trans hmW.2.2.2.2.2.2.2.1)),
         hf3_ws.trans (hf2_ws.trans (hf1_ws.trans hmW.2.2.2.2.2.2.2.2.1)),
         hf3_x1.trans (hf2_x1.trans (hf1_x1.trans hmW.2.2.2.2.2.2.2.2.2.1)),
         hf3_ynt.trans (hf2_ynt.trans hf1_ynt), hs3_v2c_eq⟩
      have hs3_hv : ∀ u, s3.hasVert u = true ↔ u = .d2 2 ∨ stW.hasVert u = true := fun u => by
        have : s3.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs3_v_eq]
        rw [this, hasVert_addVert]; rfl
      have hs3_sel : ∀ u, s3.isSel u = true ↔ u = .d2 2 ∨ stW.isSel u = true := fun u => by
        rw [isSel_addSel]; simp only [StripState.isSel, hs2_sel_eq]
      have hs3_he : ∀ u v, s3.hasEdge u v = true ↔
          ((u = .d2 2 ∧ v = .r 3) ∨ (u = .r 3 ∧ v = .d2 2)) ∨ stW.hasEdge u v = true := fun u v => by
        have : s3.hasEdge u v = s2.hasEdge u v := by simp only [StripState.hasEdge, hs3_edg_eq]
        rw [this, hasEdge_addEdge]
        have h1e : s1.hasEdge u v = stW.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
        rw [h1e]
        constructor
        · rintro (⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr h0
        · rintro (hp | h0); exact Or.inl ⟨fun h => VId.noConfusion h, hp⟩; exact Or.inr h0
      have hs3_he_mono : ∀ u v, stW.hasEdge u v = true → s3.hasEdge u v = true := fun u v h => (hs3_he u v).mpr (Or.inr h)
      have hs3_ge : ∀ u, s3.hasVert u = true → s3.getExt u = if u = .d2 2 then 5 else stW.getExt u := fun u hu => by
        have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs3_v_eq] using hu
        have hge1 : s3.getExt u = s1.getExt u := by simp only [StripState.getExt, hs3_ext_eq]
        rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 2) 5 u hu1]
        by_cases hu2 : u = .d2 2
        · rw [ite_eq_left hu2, ite_eq_left hu2, ite_eq_right (by show ¬stW.hasVert (.d2 2) = true; rw [hnot_d22]; decide)]
        · rw [ite_eq_right hu2, ite_eq_right hu2]; rfl
      have hs3_gc : ∀ w, s3.getCoord w = stW.getCoord w := fun w => by simp only [StripState.getCoord, hs3_v2c_eq]
      have hs3_ga : ∀ c, s3.getAtCoord c = stW.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs3_v2c_eq]
      have hemb_old : ∀ u, stW.hasVert u = true → canonicalEmb B stW.flatRun d2' u = canonicalEmb B stW.flatRun d2 u :=
        fun u hu => canonicalEmb_eq_of_d2_unused (d2 := d2) (d2' := d2') GW (fun _ => rfl) (fun h => (by cases hmW.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)) (fun _ => rfl) hu
      have hStruct3 : StructInv s3 := by
        refine ⟨hB3.verts_nodup, hB3.sel_nodup, hB3.sel_sub, hB3.edges_sub, hB3.edges_irrefl,
          hB3.ext_nodup, hB3.ext_keys, hB3.v2c_nodup_fst, hB3.v2c_nodup_snd, hB3.v2c_sub,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r s hv; rcases (hs3_hv (.lat r s)).mp hv with h | hv0; cases h; rw [hs3_gc]; exact GW.hstruct.lat_in_v2c r s hv0
        · intro r s hv; rcases (hs3_hv (.lat r s)).mp hv with h | hv0; cases h
          obtain ⟨d, hd, hs⟩ := GW.hstruct.lat_has_occ r s hv0; exact ⟨d, hd, by rw [hs3_ga]; exact hs⟩
        · intro u hu
          rcases (hs3_hv u).mp hu with rfl | hu0
          · exact hm3.2.2.2.2.2.2.2.2.2.2.1
          · have hv0 := GW.hstruct.valid_vid u hu0
            cases u with
            | d2 k =>
              cases k with
              | zero => exact hm3.2.2.2.2.2.2.2.2.1
              | succ k' => cases k' with
                | zero => simp [ValidVId, hmW.2.2.2.2.2.2.2.2.2.1] at hv0
                | succ k'' => cases k'' with
                  | zero => simp [ValidVId, hmW.2.2.2.2.2.2.2.2.2.2.1] at hv0
                  | succ k''' => cases k''' with
                    | zero => simp [ValidVId, hmW.2.2.2.2.2.2.2.1] at hv0
                    | succ _ => exact hv0
            | _ => simp only [ValidVId, allowedS2Bool, hm3.1, hm3.2.2.1, hm3.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
        · intro u hu
          rcases (hs3_sel u).mp hu with rfl | hu0
          · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · have hsv := GW.hstruct.sel_valid u hu0
            exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm3.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm3.1]; exact hsv.2.2.2 i hi⟩
        · intro w c hm hnl; rw [hs3_v2c_eq] at hm
          obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := GW.hstruct.v2c_base w c hm hnl
          refine ⟨L', R', hm3.2.2.1.trans hfr', hLR', hR7', ?_⟩
          cases w <;> simp only [hm3.1, hm3.2.2.2.2.1, hm3.2.2.2.2.2.1] at hok ⊢ <;> exact hok
        · intro r s c hm; rw [hs3_v2c_eq] at hm; exact GW.hstruct.v2c_lat_self r s c hm
        · exact ⟨fun h => (by cases hm3.2.2.2.2.2.2.2.1.symm.trans h),
            fun _ => by rw [hm3.2.2.2.2.2.2.1, hmW.2.2.2.2.2.2.1, hrigZnt]; simp,
            fun h => (by cases hm3.2.2.2.2.2.2.2.2.2.1.symm.trans h),
            fun _ => ⟨hm3.2.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.1.trans (hmW.2.2.2.2.2.2.1.trans hrigZnt),
              by rw [hs3_ga]; simp only [StripState.getAtCoord, hmW.2.2.2.2.2.2.2.2.2.2.2]; exact hguard⟩,
            fun hr => let ⟨R', h5, h7, hf'⟩ := GW.hstruct.d2_flags_ok.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
              ⟨R', h5, h7, hm3.2.2.1.trans hf'⟩⟩
        · have hbp := GW.hstruct.base_present
          exact ⟨fun k h1 h8 => (hs3_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
            fun j hj => (hs3_hv _).mpr (Or.inr (hbp.2.1 j hj)),
            fun i htd => (hs3_hv _).mpr (Or.inr (hbp.2.2.1 i (hm3.1 ▸ htd))),
            fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).1 L' R' (hm3.2.2.1 ▸ hfr') hR)),
              fun L' R' hfr' hL => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).2 L' R' (hm3.2.2.1 ▸ hfr') hL))⟩,
            fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
              ⟨by rw [hs3_gc]; exact h1, (hs3_hv _).mpr (Or.inr h2)⟩⟩
        · intro L' R' hfr'
          have hfp := GW.hstruct.flat_v2c_present L' R' (hm3.2.2.1 ▸ hfr')
          exact ⟨fun k h1 h2 => by rw [hs3_gc]; exact hfp.1 k h1 h2,
            fun j h1 h2 => by rw [hs3_gc]; exact hfp.2.1 j h1 h2,
            fun i htd h1 h2 => by rw [hs3_gc]; exact hfp.2.2 i (hm3.1 ▸ htd) h1 h2⟩
        · intro u i huv huRS hnone
          rcases (hs3_he u (.t i)).mp huv with (⟨_, h⟩ | ⟨_, h⟩) | h0
          · cases h
          · cases h
          · exact GW.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs3_gc])
      have hGeo3 : GeoInv B b d2' s3 := by
        refine ⟨GW.hb, hStruct3,
          ⟨hm3.1.trans GW.hspec.1, hm3.2.1.trans GW.hspec.2.1, hm3.2.2.2.1.trans GW.hspec.2.2.1,
           hm3.2.2.2.2.1.trans GW.hspec.2.2.2.1, hm3.2.2.2.2.2.1.trans GW.hspec.2.2.2.2.1,
           hm3.2.2.2.2.2.2.1.trans GW.hspec.2.2.2.2.2⟩,
          fun L' R' hfr' => GW.hfr L' R' (hm3.2.2.1 ▸ hfr'),
          ⟨fun _ => hw_mem,
           fun h => (by cases hm3.2.2.2.2.2.2.2.1.symm.trans h),
           fun h => (by cases hm3.2.2.2.2.2.2.2.2.2.1.symm.trans h),
           fun _ => ⟨hw_mem, hL03_mem, hy1_sdiff, hy1_nt3, hy1_ne_w, ⟨αy1, hα_gt, hα_hi, hy1_f_eq⟩⟩⟩,
          ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases (hs3_hv u).mp hu with rfl | hu0
          · exact ⟨y1, hy1_memX, by simp [d2', canonicalEmb]⟩
          · rw [hm3.2.2.1, hemb_old u hu0]; exact GW.verts_mem u hu0
        · intro u v huv
          rcases (hs3_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
          · exact Or.inl ⟨y1, B.rPt 3, by simp [d2', canonicalEmb], by simp [canonicalEmb],
              by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).2⟩
          · exact Or.inl ⟨B.rPt 3, y1, by simp [canonicalEmb], by simp [d2', canonicalEmb],
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).2⟩
          · have hu_v0 : stW.hasVert u = true := by
              obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff stW u v).mp h0
              exact (GW.hstruct.edges_sub e he).1; exact (GW.hstruct.edges_sub e he).2
            have hv_v0 : stW.hasVert v = true := by
              obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff stW u v).mp h0
              exact (GW.hstruct.edges_sub e he).2; exact (GW.hstruct.edges_sub e he).1
            rcases GW.edge_spec u v h0 with ⟨x1', x2', hx1', hx2', hd⟩ | hsp
            · exact Or.inl ⟨x1', x2', by rw [hm3.2.2.1, hemb_old u hu_v0]; exact hx1',
                by rw [hm3.2.2.1, hemb_old v hv_v0]; exact hx2', hd⟩
            · right
              have lift : ∀ (a b : VId), stW.hasVert a = true →
                  ((a = .p (-1) ∧ b = .q 0) ∨
                   (∃ i, b = .t i ∧ isTDef stW.h i = true ∧ (canonicalEmb B stW.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B stW.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                   (∃ L' R' cw k, stW.flatRun = some (L', R') ∧ isLat a = true ∧ stW.getCoord a = some cw ∧ b = .q k ∧
                     ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                      (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                   (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
                  ((a = .p (-1) ∧ b = .q 0) ∨
                   (∃ i, b = .t i ∧ isTDef s3.h i = true ∧ (canonicalEmb B s3.flatRun d2' a = some (B.rPt i) ∨ canonicalEmb B s3.flatRun d2' a = some (B.sPt (i + 1)))) ∨
                   (∃ L' R' cw k, s3.flatRun = some (L', R') ∧ isLat a = true ∧ s3.getCoord a = some cw ∧ b = .q k ∧
                     ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                      (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                   (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
                intro a b ha h1'
                rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
                · exact Or.inl h1'
                · exact Or.inr (Or.inl ⟨i, h1', by rw [hm3.1]; exact h2', by rw [hm3.2.2.1, hemb_old a ha]; exact h3'⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm3.2.2.1.trans h1', h2', (hs3_gc a).trans h3', h4', h5'⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
              exact hsp.elim (fun h1' => Or.inl (lift u v hu_v0 h1')) (fun h1' => Or.inr (lift v u hv_v0 h1'))
        · intro u x husel huemb
          have huv := hB3.sel_sub u husel
          rw [hs3_ge u huv]
          rcases (hs3_sel u).mp husel with rfl | husel0
          · rw [ite_eq_left rfl]
            have hx : x = y1 := by simp [d2', canonicalEmb] at huemb; exact huemb.symm
            subst x
            have hr3_in : B.rPt 3 ∈ unitNbs M.X y1 ∩ embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors (.d2 2)) :=
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega),
                  by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).2⟩,
                (mem_embedVOf ..).mpr ⟨.r 3, (mem_neighbors_iff s3 _ _).mpr ((hs3_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))), by simp [canonicalEmb]⟩⟩
            have hcard1 : 1 ≤ (unitNbs M.X y1 ∩ embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors (.d2 2))).card :=
              Finset.card_pos.mpr ⟨B.rPt 3, hr3_in⟩
            have hdeg6 := M.deg_le_six hy1_memX
            have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X y1)
              (embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors (.d2 2)))
            omega
          · have huv0 := GW.hstruct.sel_sub u husel0
            have hne : u ≠ .d2 2 := fun h => by rw [h, hnot_d22] at huv0; cases huv0
            rw [ite_eq_right hne]
            have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors u) ⊆
                unitNbs M.X x \ embedVOf (canonicalEmb B stW.flatRun d2) (stW.neighbors u) := by
              refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
              rw [mem_embedVOf] at hw ⊢
              obtain ⟨z, hz, hze⟩ := hw
              have hz_v0 : stW.hasVert z = true := edge_snd_hasVert (StructInv.toBasic GW.hstruct) ((mem_neighbors_iff stW u z).mp hz)
              exact ⟨z, (mem_neighbors_iff s3 u z).mpr (hs3_he_mono u z ((mem_neighbors_iff stW u z).mp hz)),
                by rw [hm3.2.2.1, hemb_old z hz_v0]; exact hze⟩
            exact (Finset.card_le_card hsub).trans (GW.ext_bound u x husel0 (by rw [← hemb_old u huv0, ← hm3.2.2.1]; exact huemb))
        · have he := GW.hess
          refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
          · have hq := he.q_nbs i h1 h5
            have hve : ∀ w, stW.hasEdge (.q i) w = true → stW.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic GW.hstruct) hw
            exact ⟨hs3_he_mono _ _ hq.1, hs3_he_mono _ _ hq.2.1,
              fun hz => hs3_he_mono _ _ (hq.2.2.1 (hm3.2.1 ▸ hz)),
              fun hz => hs3_he_mono _ _ (hq.2.2.2.1 (hm3.2.1 ▸ hz)),
              (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old ws (hve ws e1)]; exact e2)⟩),
              (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old wr (hve wr e1)]; exact e2)⟩)⟩
          · have hq6 := he.q6_nbs
            exact ⟨hs3_he_mono _ _ hq6.1, hs3_he_mono _ _ hq6.2.1,
              fun hz => hs3_he_mono _ _ (hq6.2.2.1 (hm3.2.1 ▸ hz)),
              fun hz => hs3_he_mono _ _ (hq6.2.2.2 (hm3.2.1 ▸ hz))⟩
          · have ht := he.t_nbs i (hm3.1 ▸ htd)
            have hve : ∀ w, stW.hasEdge (.t i) w = true → stW.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic GW.hstruct) hw
            exact ⟨hs3_he_mono _ _ ht.1, hs3_he_mono _ _ ht.2.1,
              fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs3_he_mono _ _ h1, (by rw [hm3.2.2.1, hemb_old wr (hve wr h1)]; exact h2)⟩),
              fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs3_he_mono _ _ h1, (by rw [hm3.2.2.1, hemb_old ws (hve ws h1)]; exact h2)⟩)⟩
          · have hb' := he.brk_nbs h0 (hm3.1 ▸ hh') h23
            refine ⟨?_, ?_⟩
            · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
              exact ⟨ws, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1, hemb_old ws h1]; exact h2), hs3_he_mono _ _ h3,
                fun hd => hs3_he_mono _ _ (h4 hd),
                fun hd => (let ⟨wr, e1, e2⟩ := h5 hd
                  have hwr_v : stW.hasVert wr = true := edge_snd_hasVert (StructInv.toBasic GW.hstruct) e1
                  ⟨wr, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old wr hwr_v]; exact e2)⟩)⟩
            · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
              exact ⟨wr, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1, hemb_old wr h1]; exact h2), hs3_he_mono _ _ h3,
                fun hd => hs3_he_mono _ _ (h4 hd),
                fun hd => (let ⟨ws, e1, e2⟩ := h5 hd
                  have hws_v : stW.hasVert ws = true := edge_snd_hasVert (StructInv.toBasic GW.hstruct) e1
                  ⟨ws, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old ws hws_v]; exact e2)⟩)⟩
          · refine ⟨fun h => (by cases hm3.2.2.2.2.2.2.2.1.symm.trans h),
              fun _ => ⟨hs3_he_mono _ _ (he.d2_edges.2.1 hmW.2.2.2.2.2.2.2.2.1).1,
                hs3_he_mono _ _ (he.d2_edges.2.1 hmW.2.2.2.2.2.2.2.2.1).2⟩,
              fun h => (by cases hm3.2.2.2.2.2.2.2.2.2.1.symm.trans h),
              fun _ => (hs3_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
      exact ⟨d2', refreshAll_sound hGeo3⟩

/-! ## Section 5: Round Replay, Trace Replay, & Master Leaf Contradiction -/

/-- **Master One-Round Soundness Theorem:**
If `ExistsPostMergeInv B b st` and `checkRoundWellFormed st rdSteps = some st'`, then
`replayRound st rdSteps = some st'` AND `ExistsPostMergeInv B b st'`! -/
theorem checkRoundWellFormed_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {st st' : StripState} (hinv : ExistsPostMergeInv B b st) (rdSteps : List TraceStep)
    (hwf : checkRoundWellFormed st rdSteps = some st') :
    replayRound st rdSteps = some st' ∧ ExistsPostMergeInv B b st' := by
  obtain ⟨d2, P⟩ := hinv
  dsimp only [checkRoundWellFormed] at hwf
  dsimp only [replayRound]
  set latSteps := rdSteps.filter isLatticeStep
  set d2Steps := rdSteps.filter (fun s => !isLatticeStep s)
  split at hwf
  · cases hwf
  · rename_i acts hlat
    split at hwf
    · cases hwf
    · rename_i s1 hphaseB
      obtain ⟨hlat_rep, P1⟩ := round_latSteps_sound P latSteps hlat hphaseB
      -- Induction over `d2Steps`
      let d2g : StripState → TraceStep → Bool := fun s step =>
        match step with
        | .d2Z _ true _ _ _ _ => (s.getAtCoord (0, 3)).isSome
        | .d2X1 _ _ _ => s.rigidSub != .Znt
        | _ => true
      have hnone_d2 : ∀ (steps : List TraceStep),
          steps.foldl (fun (acc : Option StripState) step =>
            match acc with
            | none => none
            | some s => if d2g s step then s.applyD2Step step else none) none = none := by
        intro steps; induction steps with
        | nil => rfl
        | cons _ rest ih => simp only [List.foldl_cons]; exact ih
      have hfold_d2 : ∀ (steps : List TraceStep) (s s_out : StripState),
          ExistsPostMergeInv B b s →
          steps.foldl (fun (acc : Option StripState) step =>
            match acc with
            | none => none
            | some s => if d2g s step then s.applyD2Step step else none) (some s) = some s_out →
          steps.foldl (fun (acc : Option StripState) step =>
            match acc with | some s => s.applyD2Step step | none => none) (some s) = some s_out ∧
          ExistsPostMergeInv B b s_out := by
        intro steps; induction steps with
        | nil =>
          intro s s_out hs heq
          simp only [List.foldl_nil, Option.some.injEq] at heq ⊢
          subst heq; exact ⟨rfl, hs⟩
        | cons step rest ih =>
          intro s s_out hs heq
          simp only [List.foldl_cons] at heq ⊢
          by_cases hg : d2g s step = true
          · rw [ite_eq_left hg] at heq
            cases happ : s.applyD2Step step with
            | none => rw [happ] at heq; rw [hnone_d2] at heq; cases heq
            | some s_next =>
              rw [happ] at heq
              obtain ⟨d2s, Ps⟩ := hs
              exact ih s_next s_out (applyD2Step_sound Ps hg happ) heq
          · rw [ite_eq_right hg] at heq; rw [hnone_d2] at heq; cases heq
      split
      · rename_i hnone; exact absurd (hnone.symm.trans hlat_rep) (by simp)
      · rename_i acts' hsome
        have hacts_eq : acts' = acts := Option.some.inj (hsome.symm.trans hlat_rep)
        subst hacts_eq
        split
        · rename_i hnone2; exact absurd (hnone2.symm.trans hphaseB) (by simp)
        · rename_i s1' hsome2
          have hs1_eq : s1' = s1 := Option.some.inj (hsome2.symm.trans hphaseB)
          subst s1'
          exact hfold_d2 d2Steps s1 st' ⟨d2, P1⟩ hwf

/-- **Master Leaf Contradiction Theorem:**
Every well-formed, certificate-verified leaf `(b, leaf)` matching `BucketHyp B b` and `leaf.z = B.zMask`
yields an immediate `False` contradiction against `M.hmin_openNb`! -/
theorem leaf_wf_contradiction {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {leaf : LeafCert} (hb : BucketHyp B b) (hz : leaf.z = B.zMask)
    (hwf : verifyLeafWellFormed b leaf = true)
    (hver : verifyLeaf b leaf = true) : False := by
  unfold verifyLeafWellFormed at hwf
  set rigidOk : Bool :=
    if (bucketSpec b).2.2.2.2 == .none then true
    else match leaf.fr with
      | some (3, R) => decide (5 ≤ R) && decide (R ≤ 7)
      | _ => false
  have hrig_t : rigidOk = true := by
    cases hr : rigidOk
    · dsimp only at hwf; change (if !rigidOk then false else _) = true at hwf; rw [hr] at hwf; cases hwf
    · rfl
  dsimp only at hwf
  change (if !rigidOk then false else _) = true at hwf
  rw [hrig_t, Bool.not_true, ite_eq_right (by decide)] at hwf
  have hrigid : (bucketSpec b).2.2.2.2 ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ leaf.fr = some (3, R) := by
    intro hne
    have hneq_f : ((bucketSpec b).2.2.2.2 == .none) = false := by
      cases h : ((bucketSpec b).2.2.2.2 == .none); rfl; exact (hne ((rigidSub_beq_iff _ _).mp h)).elim
    dsimp only [rigidOk] at hrig_t
    rw [ite_eq_right (by rw [hneq_f]; decide)] at hrig_t
    cases hfr_c : leaf.fr with
    | none => rw [hfr_c] at hrig_t; cases hrig_t
    | some p =>
      rcases p with ⟨L, R⟩
      rw [hfr_c] at hrig_t
      cases L with
      | zero => cases hrig_t
      | succ L1 => cases L1 with
        | zero => cases hrig_t
        | succ L2 => cases L2 with
          | zero => cases hrig_t
          | succ L3 => cases L3 with
            | zero =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrig_t
              exact ⟨R, hrig_t.1, hrig_t.2, rfl⟩
            | succ _ => cases hrig_t
  cases hinit : StripState.initState b leaf.z leaf.fr with
  | none => rw [hinit] at hwf; cases hwf
  | some st0 =>
    rw [hinit] at hwf
    dsimp only at hwf
    have hinv0 : ExistsPostMergeInv B b st0 := initState_sound hb hz hrigid hinit
    dsimp only [verifyLeaf] at hver
    rw [hinit] at hver
    dsimp only at hver
    -- Show `∃ stEnd, replayTrace st0 leaf.trace = some stEnd ∧ ExistsPostMergeInv B b stEnd`
    have htrace : ∃ stEnd, replayTrace st0 leaf.trace = some stEnd ∧ ExistsPostMergeInv B b stEnd := by
      dsimp only [replayTrace]
      by_cases hemp : leaf.trace.isEmpty = true
      · rw [ite_eq_left hemp]; exact ⟨st0, rfl, hinv0⟩
      · rw [ite_eq_right hemp] at hwf ⊢
        set maxRd := leaf.trace.foldl (fun m s => max m (stepRound s)) 0
        have hnone_rd : ∀ (rds : List Nat),
            rds.foldl (fun (acc : Option StripState) rd =>
              match acc with
              | none => none
              | some s =>
                let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                if rdSteps.isEmpty then some s else checkRoundWellFormed s rdSteps) none = none := by
          intro rds; induction rds with
          | nil => rfl
          | cons _ rest ih => simp only [List.foldl_cons]; exact ih
        have hfold_rd : ∀ (rds : List Nat) (s s_out : StripState),
            ExistsPostMergeInv B b s →
            rds.foldl (fun (acc : Option StripState) rd =>
              match acc with
              | none => none
              | some s =>
                let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                if rdSteps.isEmpty then some s else checkRoundWellFormed s rdSteps) (some s) = some s_out →
            rds.foldl (fun (acc : Option StripState) rd =>
              match acc with
              | none => none
              | some s =>
                let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                if rdSteps.isEmpty then some s else replayRound s rdSteps) (some s) = some s_out ∧
            ExistsPostMergeInv B b s_out := by
          intro rds; induction rds with
          | nil =>
            intro s s_out hs heq
            simp only [List.foldl_nil, Option.some.injEq] at heq ⊢
            subst heq; exact ⟨rfl, hs⟩
          | cons rd rest ih =>
            intro s s_out hs heq
            simp only [List.foldl_cons] at heq ⊢
            set rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
            by_cases hr_emp : rdSteps.isEmpty = true
            · rw [ite_eq_left hr_emp] at heq ⊢; exact ih s s_out hs heq
            · rw [ite_eq_right hr_emp] at heq ⊢
              cases hcr : checkRoundWellFormed s rdSteps with
              | none => rw [hcr] at heq; rw [hnone_rd] at heq; cases heq
              | some s_next =>
                rw [hcr] at heq
                obtain ⟨hrep, hinv_next⟩ := checkRoundWellFormed_sound hs rdSteps hcr
                rw [hrep]
                exact ih s_next s_out hinv_next heq
        obtain ⟨stEnd, hwf_end⟩ := Option.isSome_iff_exists.mp hwf
        obtain ⟨hrep_end, hinv_end⟩ := hfold_rd (List.range (maxRd + 1)) st0 stEnd hinv0 hwf_end
        exact ⟨stEnd, hrep_end, hinv_end⟩
    obtain ⟨stEnd, hrep_eq, d2End, PEnd⟩ := htrace
    rw [hrep_eq] at hver
    dsimp only at hver
    exact PEnd.toDetailedSoundModel.detailed_final_contradiction M.hmin_openNb hver

end Erdos1066.Lower5_19.Steps
