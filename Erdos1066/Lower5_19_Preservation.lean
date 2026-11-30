module

public import Erdos1066.Lower5_19_Invariant

@[expose] public section

/-!
# Pillar III (Part 3): Preservation of `GeoInv` / `PostMergeInv` across `initState`, `refreshAll`, `commitLatticeStep`, `applyD2Step`, & `replayRound`

This module establishes the full inductive preservation theorems for `PostMergeInv`
(`Lower5_19_Invariant.lean`) with **ZERO `sorry`**, **ZERO `native_decide`**, and
standard kernel axioms only:

- **Section 1:** Atomic `GeoInv` / `PostMergeInv` mutators (`addEdge`, `minExt`, `setExt`, `mergeVert`,
  and pinned-break `removeEdge`).
- **Section 2:** `refreshAll_sound` (`GeoInv B b d2 st → PostMergeInv B b d2 st.refreshAll`).
- **Section 3:** `initState_sound` (`initState b leaf.z leaf.fr = some st0 → PostMergeInv B b d2 st0`).
- **Section 4:** `commitLatticeStep_sound` (`tight_six_forces_eisenstein_sites` + Phase-B commit).
- **Section 5:** `applyD2Step_sound` & `replayRound_sound`.
-/

namespace Erdos1066.Lower5_19.Preservation

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.ClassII
open Erdos1066.Lower5_19.LatticeFlank
open Erdos1066.Lower5_19.Invariant

/-! ## Section 1: Atomic `GeoInv` & `PostMergeInv` Mutators -/

private lemma activeD2Ok_of_eq {M : MinimalCounterexample} {B : StripBreakData M} {d2 : ActiveD2Pts}
    {s₁ s₂ : StripState} (h : ActiveD2Ok B d2 s₁)
    (hr : s₂.rigidSub = s₁.rigidSub) (h1 : s₂.hasY1 = s₁.hasY1) (h2 : s₂.hasWstar = s₁.hasWstar)
    (h3 : s₂.hasX1 = s₁.hasX1) (h4 : s₂.hasY1nt = s₁.hasY1nt) : ActiveD2Ok B d2 s₂ :=
  { hy1_ok := fun hx => h.hy1_ok (h1 ▸ hx)
    hwstar := fun hx => h.hwstar (h2 ▸ hx)
    hx1_ok := fun hx => by rw [hr]; exact h.hx1_ok (h3 ▸ hx)
    hy1nt_ok := fun hx => h.hy1nt_ok (h4 ▸ hx) }

private lemma essentialEdges_of_eq {M : MinimalCounterexample} {B : StripBreakData M} {d2 : ActiveD2Pts}
    {s₁ s₂ : StripState} (h : EssentialEdges B d2 s₁)
    (hh : s₂.h = s₁.h) (hz : s₂.z = s₁.z) (hfr : s₂.flatRun = s₁.flatRun)
    (hr : s₂.rigidSub = s₁.rigidSub) (h1 : s₂.hasY1 = s₁.hasY1) (h2 : s₂.hasWstar = s₁.hasWstar)
    (h3 : s₂.hasX1 = s₁.hasX1) (h4 : s₂.hasY1nt = s₁.hasY1nt)
    (hv : s₂.verts = s₁.verts) (he : s₂.edges = s₁.edges) : EssentialEdges B d2 s₂ := by
  have hhv : ∀ v, s₂.hasVert v = s₁.hasVert v := fun v => by simp [StripState.hasVert, hv]
  have hhe : ∀ a c, s₂.hasEdge a c = s₁.hasEdge a c := fun a c => by simp [StripState.hasEdge, he]
  exact {
    q_nbs := fun i h1' h5' => by simpa [hz, hfr, hhe] using h.q_nbs i h1' h5'
    q6_nbs := by simpa [hz, hhe] using h.q6_nbs
    t_nbs := fun i htd => by simpa [hfr, hhe] using h.t_nbs i (hh ▸ htd)
    brk_nbs := fun h0 hh0 h23 => by simpa [hfr, hhv, hhe] using h.brk_nbs h0 (hh ▸ hh0) h23
    d2_edges := by simpa [hr, h1, h2, h3, h4, hhe] using h.d2_edges
  }

lemma addEdge_fields (st : StripState) (u v : VId) :
    let s := st.addEdge u v
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.sel = st.sel ∧ s.ext = st.ext ∧ s.v2c = st.v2c := by
  dsimp only [StripState.addEdge]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Adding a valid edge `(u, v)` preserves `GeoInv` (and monotonically preserves `NoFlankAlias` and `hlattice_nb`). -/
lemma geoInv_addEdge {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {u v : VId} (hu : st.hasVert u = true) (hv : st.hasVert v = true)
    (hedge_ok : u ≠ v →
      (∃ x y, canonicalEmb B st.flatRun d2 u = some x ∧
        canonicalEmb B st.flatRun d2 v = some y ∧ dist x y = 1) ∨
      SpeculativeEdge B st d2 u v)
    (hnot_x1w : st.hasX1 = true → ¬(st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true →
      ¬((u = .d2 1 ∧ v = .d2 0) ∨ (u = .d2 0 ∧ v = .d2 1)))
    (hrs_t : u ≠ v → ∀ a i, ((a = u ∧ VId.t i = v) ∨ (a = v ∧ VId.t i = u)) →
      isRS a = true → st.getCoord a = none → a = .r i ∨ a = .s (i + 1) ∨ (a = .d2 1 ∧ i = 1)) :
    GeoInv B b d2 (st.addEdge u v) := by
  have hf := addEdge_fields st u v
  have hmono : ∀ a c, st.hasEdge a c = true → (st.addEdge u v).hasEdge a c = true :=
    fun a c h => (hasEdge_addEdge st u v a c).mpr (Or.inr h)
  have hsame_v : ∀ w, (st.addEdge u v).hasVert w = st.hasVert w := fun w => by simp [StripState.hasVert, hf.2.2.2.2.2.2.2.2.2.2.2.1]
  have hsame_s : ∀ w, (st.addEdge u v).isSel w = st.isSel w := fun w => by simp [StripState.isSel, hf.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hsame_e : ∀ w, (st.addEdge u v).getExt w = st.getExt w := fun w => by simp [StripState.getExt, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hsame_c : ∀ w, (st.addEdge u v).getCoord w = st.getCoord w := fun w => by simp [StripState.getCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hsame_ac : ∀ c, (st.addEdge u v).getAtCoord c = st.getAtCoord c := fun c => by simp [StripState.getAtCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hspec_eq : ∀ a c, SpeculativeEdge B (st.addEdge u v) d2 a c ↔ SpeculativeEdge B st d2 a c := by
    intro a c
    simp only [SpeculativeEdge, hf.1, hf.2.2.1, hsame_c]
  refine {
    hb := G.hb
    hstruct := {
      verts_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.verts_nodup
      sel_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.sel_nodup
      sel_sub := fun w h => by rw [hsame_v]; exact G.hstruct.sel_sub w (hsame_s w ▸ h)
      edges_sub := by
        intro e he; dsimp only [StripState.addEdge] at he
        split_ifs at he
        · rw [hsame_v, hsame_v]; exact G.hstruct.edges_sub e he
        · rcases List.mem_cons.mp he with rfl | he'
          · rw [hsame_v, hsame_v]; exact ⟨hu, hv⟩
          · rw [hsame_v, hsame_v]; exact G.hstruct.edges_sub e he'
      edges_irrefl := by
        intro e he; dsimp only [StripState.addEdge] at he
        split_ifs at he with hc
        · exact G.hstruct.edges_irrefl e he
        · rcases List.mem_cons.mp he with rfl | he'
          · simp only [Bool.or_eq_true, vid_beq_iff, not_or] at hc; exact hc.1
          · exact G.hstruct.edges_irrefl e he'
      ext_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.ext_nodup
      ext_keys := fun w => by simp only [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsame_v]; exact G.hstruct.ext_keys w
      v2c_nodup_fst := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_snd
      v2c_sub := fun w c h => by rw [hsame_v]; exact G.hstruct.v2c_sub w c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h)
      lat_in_v2c := fun r s h => by rw [hsame_c]; exact G.hstruct.lat_in_v2c r s (hsame_v _ ▸ h)
      lat_has_occ := fun r s h => by simp only [hsame_ac]; exact G.hstruct.lat_has_occ r s (hsame_v _ ▸ h)
      valid_vid := fun w h => by
        have hv0 := G.hstruct.valid_vid w (hsame_v w ▸ h)
        cases w <;> simp only [ValidVId, allowedS2Bool, hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1] at hv0 ⊢ <;> exact hv0
      sel_valid := fun w h => by
        have hsv := G.hstruct.sel_valid w (hsame_s w ▸ h)
        simpa [hf.1] using hsv
      v2c_base := fun w c h hl => by
        have hvb := G.hstruct.v2c_base w c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h) hl
        simpa [BaseCoordOk, hf.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1] using hvb
      v2c_lat_self := fun r s c h => G.hstruct.v2c_lat_self r s c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h)
      d2_flags_ok := by
        simpa [hf.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hsame_ac] using G.hstruct.d2_flags_ok
      base_present := by
        simpa [hsame_v, hsame_c, hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1] using G.hstruct.base_present
      flat_v2c_present := by
        simpa [hsame_c, hf.1, hf.2.2.1] using G.hstruct.flat_v2c_present
      rs_t_edge_ok := by
        intro a i hae hars hac
        rw [hsame_c] at hac
        rcases (hasEdge_addEdge st u v a (.t i)).mp hae with ⟨hne, ⟨rfl, ht⟩ | ⟨ht, rfl⟩⟩ | hold
        · exact hrs_t hne a i (Or.inl ⟨rfl, ht⟩) hars hac
        · exact hrs_t hne a i (Or.inr ⟨ht, rfl⟩) hars hac
        · exact G.hstruct.rs_t_edge_ok a i hold hars hac
    }
    hspec := by
      simpa [hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1] using G.hspec
    hfr := by simpa [hf.2.2.1] using G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    verts_mem := fun w h => by rw [hf.2.2.1]; exact G.verts_mem w (hsame_v w ▸ h)
    edge_spec := by
      intro a c hac
      rw [hf.2.2.1, hspec_eq]
      rcases (hasEdge_addEdge st u v a c).mp hac with ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hold
      · exact hedge_ok hne
      · rcases hedge_ok hne with ⟨x, y, hx, hy, hd⟩ | hsp
        · exact Or.inl ⟨y, x, hy, hx, by rw [dist_comm]; exact hd⟩
        · exact Or.inr (Or.symm hsp)
      · exact G.edge_spec a c hold
    ext_bound := by
      intro w x hws hwx
      rw [hf.2.2.1] at hwx ⊢; rw [hsame_e]
      have hsub : embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors w) ⊆
          embedVOf (canonicalEmb B st.flatRun d2) ((st.addEdge u v).neighbors w) := by
        intro p hp; rw [mem_embedVOf] at hp ⊢
        obtain ⟨z, hz, hzp⟩ := hp
        exact ⟨z, (mem_neighbors_iff _ _ _).mpr (hmono w z ((mem_neighbors_iff _ _ _).mp hz)), hzp⟩
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)).trans
        (G.ext_bound w x (hsame_s w ▸ hws) hwx)
    hess := {
      q_nbs := fun i h1 h5 => by
        obtain ⟨h1', h2', h3', h4', ⟨ws, hws1, hws2⟩, ⟨wr, hwr1, hwr2⟩⟩ := G.hess.q_nbs i h1 h5
        rw [hf.2.1, hf.2.2.1]
        exact ⟨hmono _ _ h1', hmono _ _ h2', fun hz => hmono _ _ (h3' hz), fun hz => hmono _ _ (h4' hz),
          ⟨ws, hmono _ _ hws1, hws2⟩, ⟨wr, hmono _ _ hwr1, hwr2⟩⟩
      q6_nbs := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.q6_nbs
        rw [hf.2.1]
        exact ⟨hmono _ _ h1', hmono _ _ h2', fun hz => hmono _ _ (h3' hz), fun hz => hmono _ _ (h4' hz)⟩
      t_nbs := fun i htd => by
        rw [hf.1] at htd; rw [hf.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.t_nbs i htd
        exact ⟨hmono _ _ h1', hmono _ _ h2',
          fun hd => let ⟨wr, h1, h2⟩ := h3' hd; ⟨wr, hmono _ _ h1, h2⟩,
          fun hd => let ⟨ws, h1, h2⟩ := h4' hd; ⟨ws, hmono _ _ h1, h2⟩⟩
      brk_nbs := fun h0 hh0 h23 => by
        rw [hf.1] at hh0; rw [hf.2.2.1]
        obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := G.hess.brk_nbs h0 hh0 h23
        refine ⟨⟨ws, hsame_v ws ▸ hws1, hws2, hmono _ _ hws3, fun hd => hmono _ _ (hws4 hd),
          fun hd => let ⟨w, hw1, hw2⟩ := hws5 hd; ⟨w, hmono _ _ hw1, hw2⟩⟩,
          ⟨wr, hsame_v wr ▸ hwr1, hwr2, hmono _ _ hwr3, fun hd => hmono _ _ (hwr4 hd),
          fun hd => let ⟨w, hw1, hw2⟩ := hwr5 hd; ⟨w, hmono _ _ hw1, hw2⟩⟩⟩
      d2_edges := by
        rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.d2_edges
        refine ⟨fun h => ⟨hmono _ _ (h1' h).1, hmono _ _ (h1' h).2⟩,
          fun h => ⟨hmono _ _ (h2' h).1, hmono _ _ (h2' h).2⟩, fun hx1 => ?_, fun h => hmono _ _ (h4' h)⟩
        refine ⟨hmono _ _ (h3' hx1).1, ?_⟩
        have h3b := (h3' hx1).2
        by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin] at h3b ⊢; exact hmono _ _ h3b
        · rw [ite_eq_right hpin] at h3b ⊢
          refine ⟨hmono _ _ h3b.1, ?_⟩
          cases he : (st.addEdge u v).hasEdge (.d2 1) (.d2 0)
          · rfl
          · exfalso
            rcases (hasEdge_addEdge st u v (.d2 1) (.d2 0)).mp he with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | hold
            · exact hnot_x1w hx1 hpin (Or.inl ⟨h1.symm, h2.symm⟩)
            · exact hnot_x1w hx1 hpin (Or.inr ⟨h2.symm, h1.symm⟩)
            · rw [h3b.2] at hold; cases hold
    }
  }

/-- Lowering `ext v` via `minExt` preserves `GeoInv`. -/
lemma geoInv_minExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    GeoInv B b d2 (st.minExt v cap) := by
  refine {
    hb := G.hb
    hstruct := {
      verts_nodup := G.hstruct.verts_nodup
      sel_nodup := G.hstruct.sel_nodup
      sel_sub := G.hstruct.sel_sub
      edges_sub := G.hstruct.edges_sub
      edges_irrefl := G.hstruct.edges_irrefl
      ext_nodup := by rw [map_fst_minExt]; exact G.hstruct.ext_nodup
      ext_keys := by
        intro u; constructor
        · rintro ⟨p, hp, rfl⟩
          have hmem : p.1 ∈ (st.minExt v cap).ext.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [map_fst_minExt] at hmem
          obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
          exact (G.hstruct.ext_keys p.1).mp ⟨q, hq, hqf⟩
        · intro hu
          obtain ⟨q, hq, hqf⟩ := (G.hstruct.ext_keys u).mpr hu
          have hmem : u ∈ st.ext.map Prod.fst := List.mem_map.mpr ⟨q, hq, hqf⟩
          rw [← map_fst_minExt st v cap] at hmem
          exact List.mem_map.mp hmem
      v2c_nodup_fst := G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := G.hstruct.v2c_nodup_snd
      v2c_sub := G.hstruct.v2c_sub
      lat_in_v2c := G.hstruct.lat_in_v2c
      lat_has_occ := G.hstruct.lat_has_occ
      valid_vid := G.hstruct.valid_vid
      sel_valid := G.hstruct.sel_valid
      v2c_base := G.hstruct.v2c_base
      v2c_lat_self := G.hstruct.v2c_lat_self
      d2_flags_ok := G.hstruct.d2_flags_ok
      base_present := G.hstruct.base_present
      flat_v2c_present := G.hstruct.flat_v2c_present
      rs_t_edge_ok := G.hstruct.rs_t_edge_ok
    }
    hspec := G.hspec
    hfr := G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 rfl rfl rfl rfl rfl
    verts_mem := G.verts_mem
    edge_spec := G.edge_spec
    ext_bound := by
      intro u x hus hux
      rw [getExt_minExt G.hstruct.ext_nodup G.hstruct.ext_keys v cap u (G.hstruct.sel_sub u hus)]
      split_ifs with huv
      · subst huv; exact le_min (G.ext_bound u x hus hux) (hcap hus x hux)
      · exact G.ext_bound u x hus hux
    hess := essentialEdges_of_eq G.hess rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  }

/-- Setting `ext v` via `setExt` preserves `GeoInv`. -/
lemma geoInv_setExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    GeoInv B b d2 (st.setExt v cap) := by
  refine {
    hb := G.hb
    hstruct := {
      verts_nodup := G.hstruct.verts_nodup
      sel_nodup := G.hstruct.sel_nodup
      sel_sub := G.hstruct.sel_sub
      edges_sub := G.hstruct.edges_sub
      edges_irrefl := G.hstruct.edges_irrefl
      ext_nodup := by rw [map_fst_setExt]; exact G.hstruct.ext_nodup
      ext_keys := by
        intro u; constructor
        · rintro ⟨p, hp, rfl⟩
          have hmem : p.1 ∈ (st.setExt v cap).ext.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [map_fst_setExt] at hmem
          obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
          exact (G.hstruct.ext_keys p.1).mp ⟨q, hq, hqf⟩
        · intro hu
          obtain ⟨q, hq, hqf⟩ := (G.hstruct.ext_keys u).mpr hu
          have hmem : u ∈ st.ext.map Prod.fst := List.mem_map.mpr ⟨q, hq, hqf⟩
          rw [← map_fst_setExt st v cap] at hmem
          exact List.mem_map.mp hmem
      v2c_nodup_fst := G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := G.hstruct.v2c_nodup_snd
      v2c_sub := G.hstruct.v2c_sub
      lat_in_v2c := G.hstruct.lat_in_v2c
      lat_has_occ := G.hstruct.lat_has_occ
      valid_vid := G.hstruct.valid_vid
      sel_valid := G.hstruct.sel_valid
      v2c_base := G.hstruct.v2c_base
      v2c_lat_self := G.hstruct.v2c_lat_self
      d2_flags_ok := G.hstruct.d2_flags_ok
      base_present := G.hstruct.base_present
      flat_v2c_present := G.hstruct.flat_v2c_present
      rs_t_edge_ok := G.hstruct.rs_t_edge_ok
    }
    hspec := G.hspec
    hfr := G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 rfl rfl rfl rfl rfl
    verts_mem := G.verts_mem
    edge_spec := G.edge_spec
    ext_bound := by
      intro u x hus hux
      rw [getExt_setExt G.hstruct.ext_nodup G.hstruct.ext_keys v cap u (G.hstruct.sel_sub u hus)]
      split_ifs with huv
      · subst huv; exact hcap hus x hux
      · exact G.ext_bound u x hus hux
    hess := essentialEdges_of_eq G.hess rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  }

lemma postMerge_minExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    PostMergeInv B b d2 (st.minExt v cap) :=
  ⟨geoInv_minExt P.hgeo v cap hcap, P.hno_alias, P.hlattice_nb⟩

lemma postMerge_setExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    PostMergeInv B b d2 (st.setExt v cap) :=
  ⟨geoInv_setExt P.hgeo v cap hcap, P.hno_alias, P.hlattice_nb⟩

/-- Merging an uncoordinated symbolic flank `oldV ∈ {.r _, .s _}` into its coincident forced lattice
vertex `newV = .lat r 2` preserves `GeoInv` and `hlattice_nb`, removes `oldV` from `verts`,
and keeps all other vertices' membership unchanged. -/
lemma geoInv_mergeVert {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (hlattice : ∀ u c₁ w c₂, st.getCoord u = some c₁ → st.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st.hasEdge u w = true)
    {oldV newV : VId} (hne : oldV ≠ newV) (hold : st.hasVert oldV = true) (hnew : st.hasVert newV = true)
    (hno_v2c : st.getCoord oldV = none)
    (hnew_lat : isLat newV = true)
    (hrs_old : isRS oldV = true ∧ !isD2 oldV = true)
    (hkeep_brk : ∀ h0, st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
      (∀ L R, st.flatRun = some (L, R) → R = h0 → oldV ≠ .r (h0 + 1)) ∧
      (∀ L R, st.flatRun = some (L, R) → L = h0 + 1 → oldV ≠ .s h0))
    (hkeep_d2 : st.rigidSub ≠ .none → oldV ≠ .s 2 ∧ oldV ≠ .r 3)
    (hemb_eq : canonicalEmb B st.flatRun d2 oldV = canonicalEmb B st.flatRun d2 newV) :
    GeoInv B b d2 (st.mergeVert oldV newV) ∧
    (∀ u c₁ w c₂, (st.mergeVert oldV newV).getCoord u = some c₁ →
      (st.mergeVert oldV newV).getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 →
      (st.mergeVert oldV newV).hasEdge u w = true) ∧
    (st.mergeVert oldV newV).hasVert oldV = false ∧
    (∀ v, v ≠ oldV → (st.mergeVert oldV newV).hasVert v = st.hasVert v) := by
  have hf := mergeVert_fields st oldV newV hne hold
  set s := st.mergeVert oldV newV
  have hhv : ∀ v, s.hasVert v = true ↔ st.hasVert v = true ∧ v ≠ oldV := by
    intro v; simp only [hasVert_iff, hf.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter, vid_bne_iff]
  have hsel : ∀ v, s.isSel v = true ↔ st.isSel v = true ∧ v ≠ oldV := by
    intro v; simp only [isSel_iff, hf.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter, vid_bne_iff]
  have hsame_c : ∀ v, s.getCoord v = st.getCoord v := fun v => by simp [StripState.getCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hsame_ac : ∀ c, s.getAtCoord c = st.getAtCoord c := fun c => by simp [StripState.getAtCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hold_false : s.hasVert oldV = false := by
    cases h : s.hasVert oldV; rfl; exfalso; exact ((hhv oldV).mp h).2 rfl
  have hother_v : ∀ v, v ≠ oldV → s.hasVert v = st.hasVert v := by
    intro v hvne; apply Bool.eq_iff_iff.mpr; rw [hhv]; exact ⟨fun h => h.1, fun h => ⟨h, hvne⟩⟩
  have hnew_isLat : ∃ r' s', newV = .lat r' s' := by
    cases newV <;> simp [isLat] at hnew_lat; exact ⟨_, _, rfl⟩
  have hnew_c : (st.getCoord newV).isSome = true := by
    rcases hnew_isLat with ⟨r', s', rfl⟩
    rw [G.hstruct.lat_in_v2c r' s' hnew]; rfl
  have hold_ne_p : ∀ k, oldV ≠ .p k := by intro k h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_q : ∀ j, oldV ≠ .q j := by intro j h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_t : ∀ i, oldV ≠ .t i := by intro i h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_lat : ∀ r s', oldV ≠ .lat r s' := by intro r s' h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_d2 : ∀ k, oldV ≠ .d2 k := by intro k h; rw [h] at hrs_old; simp [isD2] at hrs_old
  -- `st.hasEdge oldV newV = false` (identical Plane point and no speculative clause between `r/s` and `lat`!)
  have hno_self_e : st.hasEdge oldV newV = false := by
    cases h : st.hasEdge oldV newV
    · rfl
    · exfalso
      rcases G.edge_spec oldV newV h with ⟨x, y, hx, hy, hd⟩ | hsp
      · rw [hemb_eq, hy] at hx; have hxy := Option.some.inj hx; subst hxy; rw [dist_self] at hd; norm_num at hd
      · rcases hnew_isLat with ⟨r', s', hnew_eq⟩
        rcases hsp with (⟨h1, _⟩ | ⟨i, h2, _, _⟩ | ⟨_, _, _, _, _, _, _, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) |
                        (⟨h1, _⟩ | ⟨i, h2, _, _⟩ | ⟨_, _, _, _, _, h1, _, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hold_ne_p (-1) h1
        · rw [hnew_eq] at h2; cases h2
        · rw [hnew_eq] at h2; cases h2
        · exact hold_ne_d2 1 h1
        · exact hold_ne_d2 3 h1
        · rw [hnew_eq] at h1; cases h1
        · exact hold_ne_t i h2
        · exact hold_ne_q _ h2
        · rw [hnew_eq] at h1; cases h1
        · rw [hnew_eq] at h1; cases h1
  -- `ext` lookup preserved for every `v ≠ oldV`
  have hext_nd : (s.ext.map Prod.fst).Nodup := by
    rw [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact G.hstruct.ext_nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist)
  have hsame_ext : ∀ v, st.hasVert v = true → v ≠ oldV → s.getExt v = st.getExt v := by
    intro v hv hvne
    have hm := mem_ext_of_hasVert G.hstruct.ext_nodup G.hstruct.ext_keys hv
    have hm' : (v, st.getExt v) ∈ s.ext := by
      rw [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter]
      exact ⟨hm, (vid_bne_iff v oldV).mpr hvne⟩
    exact getExt_of_mem hext_nd hm'
  -- Helper: any `st`-edge `(oldV, w)` transferred to `(newV, w)` preserves `edge_spec`!
  have htrans_spec : ∀ w, w ≠ newV → st.hasEdge oldV w = true →
      (∃ x y, canonicalEmb B st.flatRun d2 newV = some x ∧
        canonicalEmb B st.flatRun d2 w = some y ∧ dist x y = 1) ∨
      SpeculativeEdge B s d2 newV w := by
    intro w _ hw
    rcases G.edge_spec oldV w hw with ⟨x, y, hx, hy, hd⟩ | hsp
    · exact Or.inl ⟨x, y, hemb_eq ▸ hx, hy, hd⟩
    · right
      rcases hsp with (⟨h1, _⟩ | ⟨i, h2, htd, hemb⟩ | ⟨_, _, _, _, _, h1, _, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) |
                      (⟨_, h2⟩ | ⟨i, h2, _, _⟩ | ⟨_, _, _, _, _, _, _, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
      · exact (hold_ne_p (-1) h1).elim
      · left; right; left; exact ⟨i, h2, hf.1 ▸ htd, by rw [hf.2.2.1, ← hemb_eq]; exact hemb⟩
      · cases oldV <;> simp [isLat] at h1; simp [isRS] at hrs_old
      · exact (hold_ne_d2 1 h1).elim
      · exact (hold_ne_d2 3 h1).elim
      · exact (hold_ne_q 0 h2).elim
      · exact (hold_ne_t i h2).elim
      · exact (hold_ne_q _ h2).elim
      · exact (hold_ne_t 1 h2).elim
      · exact (hold_ne_lat (-1) 3 h2).elim
  have hspec_eq : ∀ a c, SpeculativeEdge B s d2 a c ↔ SpeculativeEdge B st d2 a c := by
    intro a c; simp only [SpeculativeEdge, hf.1, hf.2.2.1, hsame_c]
  have hhe_iff : ∀ x y, s.hasEdge x y = true ↔
      x ≠ oldV ∧ y ≠ oldV ∧
        (st.hasEdge x y = true ∨
         (x ≠ newV ∧ y = newV ∧ st.hasEdge oldV x = true) ∨
         (x = newV ∧ y ≠ newV ∧ st.hasEdge oldV y = true)) :=
    fun x y => hasEdge_mergeVert st oldV newV x y hne hold G.hstruct.edges_irrefl
  have hhlattice' : ∀ u c₁ w c₂, s.getCoord u = some c₁ → s.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → s.hasEdge u w = true := by
    intro u c₁ w c₂ h1 h2 hnorm
    rw [hsame_c] at h1 h2
    have hu_ne : u ≠ oldV := fun heq => by rw [heq, hno_v2c] at h1; cases h1
    have hw_ne : w ≠ oldV := fun heq => by rw [heq, hno_v2c] at h2; cases h2
    exact (hhe_iff u w).mpr ⟨hu_ne, hw_ne, Or.inl (hlattice u c₁ w c₂ h1 h2 hnorm)⟩
  -- Transfer helper for any edge `(a, w)` where `a ≠ oldV`
  have hedge_lift : ∀ a w, a ≠ oldV → st.hasEdge a w = true →
      ∃ w', s.hasEdge a w' = true ∧ canonicalEmb B st.flatRun d2 w' = canonicalEmb B st.flatRun d2 w := by
    intro a w hane haw
    by_cases hw : w = oldV
    · subst hw
      have ha_ne_new : a ≠ newV := fun h => by
        rw [h, hasEdge_symm, hno_self_e] at haw; cases haw
      refine ⟨newV, (hhe_iff a newV).mpr ⟨hane, hne.symm, Or.inr (Or.inl ⟨ha_ne_new, rfl, by rw [hasEdge_symm]; exact haw⟩)⟩, hemb_eq.symm⟩
    · exact ⟨w, (hhe_iff a w).mpr ⟨hane, hw, Or.inl haw⟩, rfl⟩
  -- For `st.hasWstar = true` or `st.hasY1 = true`, `st.rigidSub ≠ .none`, so `oldV ≠ .s 2 ∧ oldV ≠ .r 3`!
  have hne_s2_r3_w : st.hasWstar = true → oldV ≠ .s 2 ∧ oldV ≠ .r 3 := fun hw =>
    hkeep_d2 (by have hm := G.hstruct.d2_flags_ok.2.1 hw; intro h; rw [h] at hm; simp at hm)
  have hne_r3_y1 : st.hasY1 = true → oldV ≠ .r 3 := fun hy =>
    (hkeep_d2 (by rw [G.hstruct.d2_flags_ok.1 hy]; simp)).2
  have hgeo' : GeoInv B b d2 s := {
    hb := G.hb
    hstruct := {
      verts_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.verts_nodup.filter _
      sel_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.sel_nodup.filter _
      sel_sub := fun v hv => by
        rcases (hsel v).mp hv with ⟨h1, h2⟩
        exact (hhv v).mpr ⟨G.hstruct.sel_sub v h1, h2⟩
      edges_sub := by
        intro e he
        have hae : s.hasEdge e.1 e.2 = true := (hasEdge_iff s e.1 e.2).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
        rcases (hhe_iff e.1 e.2).mp hae with ⟨h1, h2, h3 | ⟨_, rfl, hox⟩ | ⟨rfl, _, hoy⟩⟩
        · obtain ⟨e', he', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := (hasEdge_iff st e.1 e.2).mp h3
          · exact ⟨(hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h1⟩, (hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h2⟩⟩
          · exact ⟨(hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h1⟩, (hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h2⟩⟩
        · obtain ⟨e', he', ⟨_, h2'⟩ | ⟨h1', _⟩⟩ := (hasEdge_iff st oldV e.1).mp hox
          · exact ⟨(hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h1⟩, (hhv _).mpr ⟨hnew, h2⟩⟩
          · exact ⟨(hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h1⟩, (hhv _).mpr ⟨hnew, h2⟩⟩
        · obtain ⟨e', he', ⟨_, h2'⟩ | ⟨h1', _⟩⟩ := (hasEdge_iff st oldV e.2).mp hoy
          · exact ⟨(hhv _).mpr ⟨hnew, h1⟩, (hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h2⟩⟩
          · exact ⟨(hhv _).mpr ⟨hnew, h1⟩, (hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h2⟩⟩
      edges_irrefl := by
        intro e he heq
        have hae : s.hasEdge e.1 e.1 = true := (hasEdge_iff s e.1 e.1).mpr ⟨e, he, Or.inl ⟨rfl, heq.symm⟩⟩
        rcases (hhe_iff e.1 e.1).mp hae with ⟨_, _, h3 | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩
        · obtain ⟨e', he', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := (hasEdge_iff st e.1 e.1).mp h3
          · exact G.hstruct.edges_irrefl e' he' (h1'.trans h2'.symm)
          · exact G.hstruct.edges_irrefl e' he' (h1'.trans h2'.symm)
        · exact h1 h2
        · exact h2 h1
      ext_nodup := hext_nd
      ext_keys := by
        intro u
        simp only [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter, vid_bne_iff, hhv]
        constructor
        · rintro ⟨p, ⟨hp, hpne⟩, rfl⟩
          exact ⟨(G.hstruct.ext_keys p.1).mp ⟨p, hp, rfl⟩, hpne⟩
        · rintro ⟨hu, hune⟩
          obtain ⟨p, hp, rfl⟩ := (G.hstruct.ext_keys u).mpr hu
          exact ⟨p, ⟨hp, hune⟩, rfl⟩
      v2c_nodup_fst := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_snd
      v2c_sub := fun w c h => by
        rw [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
        have hne_o : w ≠ oldV := by
          intro heq; subst heq
          have := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w c).mpr h
          rw [hno_v2c] at this; cases this
        exact (hhv w).mpr ⟨G.hstruct.v2c_sub w c h, hne_o⟩
      lat_in_v2c := fun r s' h => by rw [hsame_c]; exact G.hstruct.lat_in_v2c r s' ((hhv _).mp h).1
      lat_has_occ := fun r s' h => by simp only [hsame_ac]; exact G.hstruct.lat_has_occ r s' ((hhv _).mp h).1
      valid_vid := fun w h => by
        have hv0 := G.hstruct.valid_vid w ((hhv w).mp h).1
        cases w <;> simp only [ValidVId, allowedS2Bool, hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1] at hv0 ⊢ <;> exact hv0
      sel_valid := fun w h => by simpa [hf.1] using G.hstruct.sel_valid w ((hsel w).mp h).1
      v2c_base := fun w c h hl => by
        simpa [BaseCoordOk, hf.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1] using
          G.hstruct.v2c_base w c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h) hl
      v2c_lat_self := fun r s' c h => G.hstruct.v2c_lat_self r s' c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h)
      d2_flags_ok := by
        simpa [hf.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hsame_ac] using G.hstruct.d2_flags_ok
      base_present := by
        obtain ⟨hp, hq, ht, hbrk, hd2⟩ := G.hstruct.base_present
        rw [hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1]
        refine ⟨fun k h1 h8 => (hhv _).mpr ⟨hp k h1 h8, (hold_ne_p k).symm⟩,
          fun j hj => (hhv _).mpr ⟨hq j hj, (hold_ne_q j).symm⟩,
          fun i hi => (hhv _).mpr ⟨ht i hi, (hold_ne_t i).symm⟩,
          fun h0 hh0 h23 => ⟨fun L R hfr hR => (hhv _).mpr ⟨(hbrk h0 hh0 h23).1 L R hfr hR, ((hkeep_brk h0 hh0 h23).1 L R hfr hR).symm⟩,
            fun L R hfr hL => (hhv _).mpr ⟨(hbrk h0 hh0 h23).2 L R hfr hL, ((hkeep_brk h0 hh0 h23).2 L R hfr hL).symm⟩⟩,
          fun hrne => ⟨hsame_c (.r 3) ▸ (hd2 hrne).1, (hhv _).mpr ⟨(hd2 hrne).2, (hkeep_d2 hrne).1.symm⟩⟩⟩
      flat_v2c_present := by simpa [hsame_c, hf.1, hf.2.2.1] using G.hstruct.flat_v2c_present
      rs_t_edge_ok := by
        intro a i hae hars hac
        rw [hsame_c] at hac
        rcases (hhe_iff a (.t i)).mp hae with ⟨_, _, h3 | ⟨_, hnew_t, _⟩ | ⟨rfl, _, _⟩⟩
        · exact G.hstruct.rs_t_edge_ok a i h3 hars hac
        · rcases hnew_isLat with ⟨_, _, hnew_eq⟩; rw [hnew_eq] at hnew_t; cases hnew_t
        · rw [hac] at hnew_c; simp at hnew_c
    }
    hspec := by
      simpa [hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1] using G.hspec
    hfr := by simpa [hf.2.2.1] using G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    verts_mem := fun w h => by rw [hf.2.2.1]; exact G.verts_mem w ((hhv w).mp h).1
    edge_spec := by
      intro x y hxy
      rw [hf.2.2.1]
      rcases (hhe_iff x y).mp hxy with ⟨_, _, h3 | ⟨hxne, rfl, hox⟩ | ⟨rfl, hyne, hoy⟩⟩
      · rcases G.edge_spec x y h3 with h | h
        · exact Or.inl h
        · exact Or.inr ((hspec_eq x y).mpr h)
      · rcases htrans_spec x hxne hox with ⟨a, c, ha, hc, hd⟩ | hsp
        · exact Or.inl ⟨c, a, hc, ha, by rw [dist_comm]; exact hd⟩
        · exact Or.inr (Or.symm hsp)
      · exact htrans_spec y hyne hoy
    ext_bound := by
      intro u x hus hux
      rcases (hsel u).mp hus with ⟨hus0, hune⟩
      rw [hf.2.2.1] at hux ⊢
      rw [hsame_ext u (G.hstruct.sel_sub u hus0) hune]
      have hsub : embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) ⊆
          embedVOf (canonicalEmb B st.flatRun d2) (s.neighbors u) := by
        intro p hp; rw [mem_embedVOf] at hp ⊢
        obtain ⟨w, hw, hwp⟩ := hp
        obtain ⟨w', hw', hweq⟩ := hedge_lift u w hune ((mem_neighbors_iff st u w).mp hw)
        exact ⟨w', (mem_neighbors_iff s u w').mpr hw', hweq.trans hwp⟩
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)).trans
        (G.ext_bound u x hus0 hux)
    hess := {
      q_nbs := fun i h1 h5 => by
        obtain ⟨h1', h2', h3', h4', ⟨ws, hws1, hws2⟩, ⟨wr, hwr1, hwr2⟩⟩ := G.hess.q_nbs i h1 h5
        rw [hf.2.1, hf.2.2.1]
        have hqne := (hold_ne_q i).symm
        obtain ⟨ws', hws1', hws2'⟩ := hedge_lift (.q i) ws hqne hws1
        obtain ⟨wr', hwr1', hwr2'⟩ := hedge_lift (.q i) wr hqne hwr1
        exact ⟨(hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h1'⟩,
          (hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h2'⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h3' hz)⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h4' hz)⟩,
          ⟨ws', hws1', hws2'.trans hws2⟩, ⟨wr', hwr1', hwr2'.trans hwr2⟩⟩
      q6_nbs := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.q6_nbs
        rw [hf.2.1]
        have hqne := (hold_ne_q 6).symm
        exact ⟨(hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h1'⟩,
          (hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h2'⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h3' hz)⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h4' hz)⟩⟩
      t_nbs := fun i htd => by
        rw [hf.1] at htd; rw [hf.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.t_nbs i htd
        have htne := (hold_ne_t i).symm
        exact ⟨(hhe_iff _ _).mpr ⟨htne, (hold_ne_q _).symm, Or.inl h1'⟩,
          (hhe_iff _ _).mpr ⟨htne, (hold_ne_q _).symm, Or.inl h2'⟩,
          fun hd => let ⟨wr, h1, h2⟩ := h3' hd; let ⟨wr', h1', h2'⟩ := hedge_lift (.t i) wr htne h1; ⟨wr', h1', h2'.trans h2⟩,
          fun hd => let ⟨ws, h1, h2⟩ := h4' hd; let ⟨ws', h1', h2'⟩ := hedge_lift (.t i) ws htne h1; ⟨ws', h1', h2'.trans h2⟩⟩
      brk_nbs := fun h0 hh0 h23 => by
        rw [hf.1] at hh0; rw [hf.2.2.1]
        obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := G.hess.brk_nbs h0 hh0 h23
        constructor
        · by_cases hws_eq : ws = oldV
          · rw [hws_eq] at hws2 hws3 hws4 hws5
            refine ⟨newV, (hhv newV).mpr ⟨hnew, hne.symm⟩, hemb_eq.symm.trans hws2, ?_, ?_, ?_⟩
            · exact (hhe_iff newV (.q h0)).mpr ⟨hne.symm, (hold_ne_q h0).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hws3⟩)⟩
            · intro hd
              exact (hhe_iff newV (.t (h0 - 1))).mpr ⟨hne.symm, (hold_ne_t _).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hws4 hd⟩)⟩
            · intro hd
              obtain ⟨w, hw1, hw2⟩ := hws5 hd
              have hw_ne_old : w ≠ oldV := fun h => by
                rw [h] at hw1
                obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hasEdge_iff st oldV oldV).mp hw1
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
              have hw_ne_new : w ≠ newV := fun h => by rw [h, hno_self_e] at hw1; cases hw1
              exact ⟨w, (hhe_iff newV w).mpr ⟨hne.symm, hw_ne_old, Or.inr (Or.inr ⟨rfl, hw_ne_new, hw1⟩)⟩, hw2⟩
          · refine ⟨ws, (hhv ws).mpr ⟨hws1, hws_eq⟩, hws2,
              (hhe_iff ws (.q h0)).mpr ⟨hws_eq, (hold_ne_q h0).symm, Or.inl hws3⟩,
              fun hd => (hhe_iff ws (.t (h0 - 1))).mpr ⟨hws_eq, (hold_ne_t _).symm, Or.inl (hws4 hd)⟩,
              fun hd => let ⟨w, hw1, hw2⟩ := hws5 hd; let ⟨w', hw1', hw2'⟩ := hedge_lift ws w hws_eq hw1; ⟨w', hw1', hw2'.trans hw2⟩⟩
        · by_cases hwr_eq : wr = oldV
          · rw [hwr_eq] at hwr2 hwr3 hwr4 hwr5
            refine ⟨newV, (hhv newV).mpr ⟨hnew, hne.symm⟩, hemb_eq.symm.trans hwr2, ?_, ?_, ?_⟩
            · exact (hhe_iff newV (.q (h0 + 1))).mpr ⟨hne.symm, (hold_ne_q _).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hwr3⟩)⟩
            · intro hd
              exact (hhe_iff newV (.t (h0 + 1))).mpr ⟨hne.symm, (hold_ne_t _).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hwr4 hd⟩)⟩
            · intro hd
              obtain ⟨w, hw1, hw2⟩ := hwr5 hd
              have hw_ne_old : w ≠ oldV := fun h => by
                rw [h] at hw1
                obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hasEdge_iff st oldV oldV).mp hw1
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
              have hw_ne_new : w ≠ newV := fun h => by rw [h, hno_self_e] at hw1; cases hw1
              exact ⟨w, (hhe_iff newV w).mpr ⟨hne.symm, hw_ne_old, Or.inr (Or.inr ⟨rfl, hw_ne_new, hw1⟩)⟩, hw2⟩
          · refine ⟨wr, (hhv wr).mpr ⟨hwr1, hwr_eq⟩, hwr2,
              (hhe_iff wr (.q (h0 + 1))).mpr ⟨hwr_eq, (hold_ne_q _).symm, Or.inl hwr3⟩,
              fun hd => (hhe_iff wr (.t (h0 + 1))).mpr ⟨hwr_eq, (hold_ne_t _).symm, Or.inl (hwr4 hd)⟩,
              fun hd => let ⟨w, hw1, hw2⟩ := hwr5 hd; let ⟨w', hw1', hw2'⟩ := hedge_lift wr w hwr_eq hw1; ⟨w', hw1', hw2'.trans hw2⟩⟩
      d2_edges := by
        rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.d2_edges
        refine ⟨fun hy => ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 3).symm, (hne_r3_y1 hy).symm, Or.inl (h1' hy).1⟩,
            (hhe_iff _ _).mpr ⟨(hold_ne_d2 3).symm, (hold_ne_lat (-1) 3).symm, Or.inl (h1' hy).2⟩⟩,
          fun hw => ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 0).symm, (hne_s2_r3_w hw).1.symm, Or.inl (h2' hw).1⟩,
            (hhe_iff _ _).mpr ⟨(hold_ne_d2 0).symm, (hne_s2_r3_w hw).2.symm, Or.inl (h2' hw).2⟩⟩,
          fun hx1 => ?_,
          fun hy1nt => (hhe_iff _ _).mpr ⟨(hold_ne_d2 2).symm, (hne_s2_r3_w (G.hstruct.d2_flags_ok.2.2.2.1 hy1nt).1).2.symm, Or.inl (h4' hy1nt)⟩⟩
        have hw := (G.hstruct.d2_flags_ok.2.2.1 hx1).1
        refine ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 1).symm, (hne_s2_r3_w hw).1.symm, Or.inl (h3' hx1).1⟩, ?_⟩
        have h3b := (h3' hx1).2
        by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin] at h3b ⊢
          exact (hhe_iff _ _).mpr ⟨(hold_ne_d2 1).symm, (hold_ne_d2 0).symm, Or.inl h3b⟩
        · rw [ite_eq_right hpin] at h3b ⊢
          refine ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 1).symm, (hold_ne_t 1).symm, Or.inl h3b.1⟩, ?_⟩
          cases he : s.hasEdge (.d2 1) (.d2 0)
          · rfl
          · exfalso
            rcases (hhe_iff (.d2 1) (.d2 0)).mp he with ⟨_, _, h3 | ⟨_, hnew0, _⟩ | ⟨hnew1, _, _⟩⟩
            · rw [h3b.2] at h3; cases h3
            · rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at hnew0; cases hnew0
            · rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at hnew1; cases hnew1
    }
  }
  exact ⟨hgeo', hhlattice', hold_false, hother_v⟩

/-- Removing a strictly non-unit edge `(w, qk)` (`dist (emb w) (B.qPt k) ≠ 1`, with `getCoord (.q k) = none`)
preserves `PostMergeInv` (used for pinned-break cleanup in `refreshAll` Pass 2c). -/
lemma postMerge_removeEdge_nonunit_q {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    {w : VId} {k : Nat} (hk7 : k ≤ 7)
    (hw_q : ∀ x, canonicalEmb B st.flatRun d2 w = some x → dist x (B.qPt k) ≠ 1)
    (hq_none : st.getCoord (.q k) = none)
    (hw_ne_pq : ∀ j : Int, w ≠ .p j) (hw_ne_q : ∀ j : Nat, w ≠ .q j)
    (hw_ne_t : ∀ i : Nat, w ≠ .t i) (hw_ne_d2 : ∀ i : Nat, w ≠ .d2 i)
    (hw_not_rk : canonicalEmb B st.flatRun d2 w ≠ some (B.rPt k))
    (hw_not_sk : canonicalEmb B st.flatRun d2 w ≠ some (B.sPt k))
    (hbrk_keep : ∀ h0, st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
      (canonicalEmb B st.flatRun d2 w = some (B.sPt h0) → k ≠ h0) ∧
      (canonicalEmb B st.flatRun d2 w = some (B.rPt (h0 + 1)) → k ≠ h0 + 1)) :
    PostMergeInv B b d2 (st.removeEdge w (.q k)) := by
  let G := P.hgeo
  set s := st.removeEdge w (.q k)
  have hkeep : ∀ a c, st.hasEdge a c = true → ¬((a = w ∧ c = .q k) ∨ (a = .q k ∧ c = w)) →
      s.hasEdge a c = true := fun a c h hne => (hasEdge_removeEdge st w (.q k) a c).mpr ⟨h, hne⟩
  have hqk_emb : canonicalEmb B st.flatRun d2 (.q k) = some (B.qPt k) := by simp [canonicalEmb, hk7]
  refine ⟨{
    hb := G.hb
    hstruct := {
      verts_nodup := G.hstruct.verts_nodup
      sel_nodup := G.hstruct.sel_nodup
      sel_sub := G.hstruct.sel_sub
      edges_sub := fun e he => G.hstruct.edges_sub e (List.mem_filter.mp he).1
      edges_irrefl := fun e he => G.hstruct.edges_irrefl e (List.mem_filter.mp he).1
      ext_nodup := G.hstruct.ext_nodup
      ext_keys := G.hstruct.ext_keys
      v2c_nodup_fst := G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := G.hstruct.v2c_nodup_snd
      v2c_sub := G.hstruct.v2c_sub
      lat_in_v2c := G.hstruct.lat_in_v2c
      lat_has_occ := G.hstruct.lat_has_occ
      valid_vid := G.hstruct.valid_vid
      sel_valid := G.hstruct.sel_valid
      v2c_base := G.hstruct.v2c_base
      v2c_lat_self := G.hstruct.v2c_lat_self
      d2_flags_ok := G.hstruct.d2_flags_ok
      base_present := G.hstruct.base_present
      flat_v2c_present := G.hstruct.flat_v2c_present
      rs_t_edge_ok := fun a i hae => G.hstruct.rs_t_edge_ok a i ((hasEdge_removeEdge st w (.q k) a (.t i)).mp hae).1
    }
    hspec := G.hspec
    hfr := G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 rfl rfl rfl rfl rfl
    verts_mem := G.verts_mem
    edge_spec := fun a c hac => G.edge_spec a c ((hasEdge_removeEdge st w (.q k) a c).mp hac).1
    ext_bound := by
      intro u x hus hux
      change canonicalEmb B st.flatRun d2 u = some x at hux
      -- Show `unitNbs M.X x \ embedVOf emb (s.neighbors u) ⊆ unitNbs M.X x \ embedVOf emb (st.neighbors u)`!
      have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (s.neighbors u) ⊆
          unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
        intro p hp
        rw [Finset.mem_sdiff] at hp ⊢
        refine ⟨hp.1, fun hpm => hp.2 ?_⟩
        rw [mem_embedVOf] at hpm ⊢
        obtain ⟨z, hz, hzp⟩ := hpm
        have hze := (mem_neighbors_iff st u z).mp hz
        by_cases hrm : (u = w ∧ z = .q k) ∨ (u = .q k ∧ z = w)
        · exfalso
          have hdist1 : dist x p = 1 := (Finset.mem_filter.mp hp.1).2
          rcases hrm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hqk_emb] at hzp; rw [← Option.some.inj hzp] at hdist1
            exact hw_q x hux hdist1
          · rw [hqk_emb] at hux; rw [← Option.some.inj hux, dist_comm] at hdist1
            exact hw_q p hzp hdist1
        · exact ⟨z, (mem_neighbors_iff s u z).mpr (hkeep u z hze hrm), hzp⟩
      exact (Finset.card_le_card hsub).trans (G.ext_bound u x hus hux)
    hess := {
      q_nbs := fun i h1 h5 => by
        obtain ⟨h1', h2', h3', h4', ⟨ws, hws1, hws2⟩, ⟨wr, hwr1, hwr2⟩⟩ := G.hess.q_nbs i h1 h5
        refine ⟨hkeep _ _ h1' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_pq _ h.symm),
          hkeep _ _ h2' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_pq _ h.symm),
          fun hz => hkeep _ _ (h3' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_q _ h.symm),
          fun hz => hkeep _ _ (h4' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_q _ h.symm),
          ⟨ws, hkeep _ _ hws1 (by rintro (⟨h, _⟩ | ⟨h1'', h2''⟩); exact hw_ne_q i h.symm; cases h1''; exact hw_not_sk (h2'' ▸ hws2)), hws2⟩,
          ⟨wr, hkeep _ _ hwr1 (by rintro (⟨h, _⟩ | ⟨h1'', h2''⟩); exact hw_ne_q i h.symm; cases h1''; exact hw_not_rk (h2'' ▸ hwr2)), hwr2⟩⟩
      q6_nbs := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.q6_nbs
        exact ⟨hkeep _ _ h1' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_pq _ h.symm),
          hkeep _ _ h2' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_pq _ h.symm),
          fun hz => hkeep _ _ (h3' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_q _ h.symm),
          fun hz => hkeep _ _ (h4' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_q _ h.symm)⟩
      t_nbs := fun i htd => by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.t_nbs i htd
        exact ⟨hkeep _ _ h1' (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h),
          hkeep _ _ h2' (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h),
          fun hd => let ⟨wr, h1, h2⟩ := h3' hd; ⟨wr, hkeep _ _ h1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h), h2⟩,
          fun hd => let ⟨ws, h1, h2⟩ := h4' hd; ⟨ws, hkeep _ _ h1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h), h2⟩⟩
      brk_nbs := fun h0 hh0 h23 => by
        obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := G.hess.brk_nbs h0 hh0 h23
        refine ⟨⟨ws, hws1, hws2,
            hkeep _ _ hws3 (by rintro (⟨rfl, hq⟩ | ⟨_, h⟩); exact (hbrk_keep h0 hh0 h23).1 hws2 (by cases hq; rfl); exact hw_ne_q h0 h.symm),
            fun hd => hkeep _ _ (hws4 hd) (by rintro (⟨_, h⟩ | ⟨_, h⟩); cases h; exact hw_ne_t _ h.symm),
            fun hd => let ⟨u, hu1, hu2⟩ := hws5 hd; ⟨u, hkeep _ _ hu1 (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rw [hqk_emb] at hu2; exact (rPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hu2).symm
              · rw [hqk_emb] at hws2; exact (sPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hws2).symm), hu2⟩⟩,
          ⟨wr, hwr1, hwr2,
            hkeep _ _ hwr3 (by rintro (⟨rfl, hq⟩ | ⟨_, h⟩); exact (hbrk_keep h0 hh0 h23).2 hwr2 (by cases hq; rfl); exact hw_ne_q _ h.symm),
            fun hd => hkeep _ _ (hwr4 hd) (by rintro (⟨_, h⟩ | ⟨_, h⟩); cases h; exact hw_ne_t _ h.symm),
            fun hd => let ⟨u, hu1, hu2⟩ := hwr5 hd; ⟨u, hkeep _ _ hu1 (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rw [hqk_emb] at hu2; exact (sPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hu2).symm
              · rw [hqk_emb] at hwr2; exact (rPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hwr2).symm), hu2⟩⟩⟩
      d2_edges := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.d2_edges
        refine ⟨fun hy => ⟨hkeep _ _ (h1' hy).1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 3 h.symm; cases h),
            hkeep _ _ (h1' hy).2 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 3 h.symm; cases h)⟩,
          fun hw => ⟨hkeep _ _ (h2' hw).1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 0 h.symm; cases h),
            hkeep _ _ (h2' hw).2 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 0 h.symm; cases h)⟩,
          fun hx1 => ⟨hkeep _ _ (h3' hx1).1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 1 h.symm; cases h), ?_⟩,
          fun hy1nt => hkeep _ _ (h4' hy1nt) (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 2 h.symm; cases h)⟩
        have h3b := (h3' hx1).2
        have hs_rs : s.rigidSub = st.rigidSub := rfl
        rw [hs_rs]
        by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin] at h3b ⊢
          exact hkeep _ _ h3b (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 1 h.symm; cases h)
        · rw [ite_eq_right hpin] at h3b ⊢
          refine ⟨hkeep _ _ h3b.1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 1 h.symm; cases h), ?_⟩
          cases he : s.hasEdge (.d2 1) (.d2 0)
          · rfl
          · have := ((hasEdge_removeEdge st w (.q k) (.d2 1) (.d2 0)).mp he).1
            rw [h3b.2] at this; cases this
    }
  }, P.hno_alias, fun u c₁ v c₂ h1 h2 hnorm => hkeep u v (P.hlattice_nb u c₁ v c₂ h1 h2 hnorm) (by
    rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
    · change st.getCoord (.q k) = some c₂ at h2; rw [hq_none] at h2; cases h2
    · change st.getCoord (.q k) = some c₁ at h1; rw [hq_none] at h1; cases h1)⟩

/-! ## Section 2: `refreshAll_sound` (`GeoInv → PostMergeInv`) -/

/-- Helper: cardinality of `embedVOf emb L` equals `L.length` under `PostMergeInv` for any `Nodup` list
of vertices in `st.verts`. -/
lemma card_embedVOf_eq_of_postMerge {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    {L : List VId} (hnd : L.Nodup) (hv : ∀ u ∈ L, st.hasVert u = true) :
    (embedVOf (canonicalEmb B st.flatRun d2) L).card = L.length := by
  induction L with
  | nil => simp [embedVOf]
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu := hv u (List.mem_cons_self ..)
    obtain ⟨x, _, hx⟩ := P.hgeo.verts_mem u hu
    have hrest : ∀ v ∈ rest, st.hasVert v = true := fun v h => hv v (List.mem_cons_of_mem u h)
    have hnot : x ∉ embedVOf (canonicalEmb B st.flatRun d2) rest := by
      rw [mem_embedVOf]
      rintro ⟨v, hvr, hvx⟩
      exact hnd.1 ((postMerge_verts_inj P u v x hu (hrest v hvr) hx hvx) ▸ hvr)
    have hcons : embedVOf (canonicalEmb B st.flatRun d2) (u :: rest) =
        insert x (embedVOf (canonicalEmb B st.flatRun d2) rest) := by
      ext y; simp only [mem_embedVOf, Finset.mem_insert, List.mem_cons]
      constructor
      · rintro ⟨w, rfl | hw, hy⟩
        · left; rw [hx] at hy; exact (Option.some.inj hy).symm
        · right; exact ⟨w, hw, hy⟩
      · rintro (rfl | ⟨w, hw, hy⟩)
        · exact ⟨u, Or.inl rfl, hx⟩
        · exact ⟨w, Or.inr hw, hy⟩
    rw [hcons, Finset.card_insert_of_notMem hnot, ih hnd.2 hrest, List.length_cons]

/-- Helper: every `d ∈ eisDirs` has `eisNorm2 cw (cw + d) = 1`. -/
lemma eisNorm2_add_eisDir (cw d : Int × Int) (hd : d ∈ eisDirs) :
    eisNorm2 cw (cw.1 + d.1, cw.2 + d.2) = 1 := by
  simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [eisNorm2]; ring)

/-- Helper: `eisDirs` is `Nodup`. -/
lemma eisDirs_nodup : eisDirs.Nodup := by decide

/-- Helper: `refreshAll` Stage 1 (Eisenstein `d² = 1` edges) preserves `GeoInv` and establishes `hlattice_nb`. -/
private lemma refreshAll_stage1 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) :
    let st1 := st.v2c.foldl (fun s1 (u, cu) =>
      s1.v2c.foldl (fun s2 (v, cv) =>
        if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s1) st
    GeoInv B b d2 st1 ∧ st1.v2c = st.v2c ∧ st1.flatRun = st.flatRun ∧ st1.h = st.h ∧
    (∀ u c₁ w c₂, st1.getCoord u = some c₁ → st1.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st1.hasEdge u w = true) := by
  -- Inner fold helper: preserves `GeoInv`, `v2c`, `flatRun`, `h`, monotonic in `hasEdge`, and adds all `d² = 1` edges from `(u, cu)` to `vs`!
  have hinner : ∀ (u : VId) (cu : Int × Int) (vs : List (VId × (Int × Int))) (s : StripState),
      GeoInv B b d2 s → (u, cu) ∈ s.v2c → (∀ p ∈ vs, p ∈ s.v2c) →
      let r := vs.foldl (fun s2 (v, cv) => if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s
      GeoInv B b d2 r ∧ r.v2c = s.v2c ∧ r.flatRun = s.flatRun ∧ r.h = s.h ∧
      (∀ a c, s.hasEdge a c = true → r.hasEdge a c = true) ∧
      (∀ v cv, (v, cv) ∈ vs → u ≠ v → eisNorm2 cu cv = 1 → r.hasEdge u v = true) := by
    intro u cu vs; induction vs with
    | nil =>
      intro s Gs _ _
      exact ⟨Gs, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => nomatch h⟩
    | cons p rest ih =>
      rcases p with ⟨v, cv⟩
      intro s Gs hu_m hvs_m
      have hv_m : (v, cv) ∈ s.v2c := hvs_m (v, cv) (List.mem_cons_self ..)
      have hrest_m : ∀ q ∈ rest, q ∈ s.v2c := fun q hq => hvs_m q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons]
      by_cases hcond : (u != v && eisNorm2 cu cv == 1) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, vid_bne_iff, beq_iff_eq] at hcond
        have hu_c : s.getCoord u = some cu := (getCoord_eq_some_iff Gs.hstruct.v2c_nodup_fst u cu).mpr hu_m
        have hv_c : s.getCoord v = some cv := (getCoord_eq_some_iff Gs.hstruct.v2c_nodup_fst v cv).mpr hv_m
        obtain ⟨L, R, hfr_eq, hfr, hu_v, hu_lat⟩ := geoInv_coord_emb Gs hu_c
        obtain ⟨L', R', hfr_eq', _, hv_v, hv_lat⟩ := geoInv_coord_emb Gs hv_c
        rw [hfr_eq] at hfr_eq'; rcases Prod.mk.inj (Option.some.inj hfr_eq') with ⟨rfl, rfl⟩
        have hLR := hfr.1; have hR7 := hfr.2.1
        have hdist1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) cu) (latPt (B.pPt (L : Int)) (B.eVec L) cv) = 1 :=
          (dist_latPt_eq_one_iff (B.pPt (L : Int)) (eVec_unit B.A (by omega)) cu cv).mpr hcond.2
        have hne_d2 : ∀ w cw, (w, cw) ∈ s.v2c → ∀ k, w ≠ .d2 k := by
          intro w cw hwm k heq; subst heq
          obtain ⟨_, _, _, _, _, hok⟩ := Gs.hstruct.v2c_base (.d2 k) cw hwm rfl; exact hok.elim
        have Gs1 : GeoInv B b d2 (s.addEdge u v) := geoInv_addEdge Gs hu_v hv_v
          (fun _ => Or.inl ⟨_, _, hu_lat, hv_lat, hdist1⟩)
          (fun _ _ h => by rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hne_d2 _ _ hu_m 1 rfl; exact hne_d2 _ _ hv_m 1 rfl)
          (fun _ a i h _ hac => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [hu_c] at hac; cases hac
            · rw [hv_c] at hac; cases hac)
        have hfa := addEdge_fields s u v
        obtain ⟨Gr, hv2c, hfr_r, hh_r, hmono, hadd⟩ :=
          ih (s.addEdge u v) Gs1 (hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hu_m)
            (fun q hq => hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hrest_m q hq)
        refine ⟨Gr, hv2c.trans hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hfr_r.trans hfa.2.2.1, hh_r.trans hfa.1,
          fun a c h => hmono a c ((hasEdge_addEdge s u v a c).mpr (Or.inr h)),
          fun w cw hwm hne hnorm => ?_⟩
        rcases List.mem_cons.mp hwm with heq | hrest
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hmono u w ((hasEdge_addEdge s u w u w).mpr (Or.inl ⟨hne, Or.inl ⟨rfl, rfl⟩⟩))
        · exact hadd w cw hrest hne hnorm
      · rw [ite_eq_right hcond]
        obtain ⟨Gr, hv2c, hfr_r, hh_r, hmono, hadd⟩ := ih s Gs hu_m hrest_m
        refine ⟨Gr, hv2c, hfr_r, hh_r, hmono, fun w cw hwm hne hnorm => ?_⟩
        rcases List.mem_cons.mp hwm with heq | hrest
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exfalso; exact hcond (by simp [vid_bne_iff, hne, hnorm])
        · exact hadd w cw hrest hne hnorm
  -- Outer fold helper
  have houter : ∀ (us : List (VId × (Int × Int))) (s : StripState),
      GeoInv B b d2 s → (∀ p ∈ us, p ∈ s.v2c) →
      let r := us.foldl (fun s1 (u, cu) =>
        s1.v2c.foldl (fun s2 (v, cv) =>
          if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s1) s
      GeoInv B b d2 r ∧ r.v2c = s.v2c ∧ r.flatRun = s.flatRun ∧ r.h = s.h ∧
      (∀ a c, s.hasEdge a c = true → r.hasEdge a c = true) ∧
      (∀ u cu v cv, (u, cu) ∈ us → (v, cv) ∈ s.v2c → u ≠ v → eisNorm2 cu cv = 1 → r.hasEdge u v = true) := by
    intro us; induction us with
    | nil =>
      intro s Gs _
      exact ⟨Gs, rfl, rfl, rfl, fun _ _ h => h, fun _ _ _ _ h => nomatch h⟩
    | cons p rest ih =>
      rcases p with ⟨u, cu⟩
      intro s Gs hus_m
      simp only [List.foldl_cons]
      have hu_m : (u, cu) ∈ s.v2c := hus_m (u, cu) (List.mem_cons_self ..)
      have hrest_m : ∀ q ∈ rest, q ∈ s.v2c := fun q hq => hus_m q (List.mem_cons_of_mem _ hq)
      obtain ⟨Gs1, hv2c1, hfr1, hh1, hmono1, hadd1⟩ := hinner u cu s.v2c s Gs hu_m (fun _ h => h)
      set s1 := s.v2c.foldl (fun s2 (v, cv) => if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s
      obtain ⟨Gr, hv2cr, hfrr, hhr, hmonor, haddr⟩ := ih s1 Gs1 (fun q hq => hv2c1.symm ▸ hrest_m q hq)
      refine ⟨Gr, hv2cr.trans hv2c1, hfrr.trans hfr1, hhr.trans hh1,
        fun a c h => hmonor a c (hmono1 a c h), fun x cx y cy hxm hym hne hnorm => ?_⟩
      rcases List.mem_cons.mp hxm with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hmonor x y (hadd1 y cy hym hne hnorm)
      · exact haddr x cx y cy hrest (hv2c1.symm ▸ hym) hne hnorm
  obtain ⟨G1, hv2c1, hfr1, hh1, _, hadd1⟩ := houter st.v2c st G (fun _ h => h)
  refine ⟨G1, hv2c1, hfr1, hh1, fun u c₁ w c₂ h1 h2 hnorm => ?_⟩
  have hm1 := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst u c₁).mp h1
  have hm2 := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst w c₂).mp h2
  rw [hv2c1] at hm1 hm2
  have hne : u ≠ w := by
    intro heq; subst heq
    have hc := G.hstruct.v2c_nodup_fst
    have h1' := (getCoord_eq_some_iff hc u c₁).mpr hm1
    have h2' := (getCoord_eq_some_iff hc u c₂).mpr hm2
    rw [h1'] at h2'; cases Option.some.inj h2'
    dsimp only [eisNorm2] at hnorm; omega
  exact hadd1 u c₁ w c₂ hm1 hm2 hne hnorm

/-- Helper: `refreshAll` Stage 2a (the 4 optional flank merges) establishes `PostMergeInv`
(i.e. `GeoInv` + `NoFlankAlias` + `hlattice_nb`)! -/
private lemma refreshAll_stage2a {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st1 : StripState} {L R : Nat}
    (G1 : GeoInv B b d2 st1)
    (hl1 : ∀ u c₁ w c₂, st1.getCoord u = some c₁ → st1.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st1.hasEdge u w = true)
    (hfr_eq : st1.flatRun = some (L, R)) :
    let Li : Int := Int.ofNat L
    let Ri : Int := Int.ofNat R
    let s1 := if decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1)) then
        match st1.getAtCoord (-1, 2) with | some w => st1.mergeVert (rName st1.h L) w | none => st1
      else st1
    let s2 := if L == 0 then
        match s1.getAtCoord (0, 2) with | some w => s1.mergeVert (VId.r 1) w | none => s1
      else s1
    let s3 := if decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s2.h R then
        match s2.getAtCoord (Ri - Li, 2) with | some w => s2.mergeVert (sName s2.h R) w | none => s2
      else s2
    let s4 := if decide (L ≤ 5) && decide (5 ≤ R) then
        match s3.getAtCoord (5 - Li, 2) with | some w => s3.mergeVert (VId.s 5) w | none => s3
      else s3
    PostMergeInv B b d2 s4 ∧ s4.flatRun = some (L, R) := by
  have hfr := G1.hfr L R hfr_eq
  have hLR := hfr.1; have hR7 := hfr.2.1
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  -- Pass 2a: merge `rName st1.h L` into `w` at `(-1, 2)`
  let s1 := if decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1)) then
      match st1.getAtCoord (-1, 2) with | some w => st1.mergeVert (rName st1.h L) w | none => st1
    else st1
  have hs1 : GeoInv B b d2 s1 ∧
      (∀ u c₁ w c₂, s1.getCoord u = some c₁ → s1.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s1.hasEdge u w = true) ∧
      s1.flatRun = some (L, R) ∧ s1.h = st1.h ∧ s1.v2c = st1.v2c ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s1.h = some (L - 1)) → s1.hasVert (.lat (-1) 2) = true → s1.hasVert (rName s1.h L) = false) := by
    dsimp only [s1]
    by_cases hc : (decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1))) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨hL1, hL5⟩, hLor⟩
      have hrname : rName st1.h L = .r L := by
        dsimp only [rName]; rcases hLor with rfl | hbrk
        · simp
        · by_cases h1 : L = 1; subst h1; simp; simp [h1, hbrk]
      cases hg : st1.getAtCoord (-1, 2) with
      | none =>
        refine ⟨G1, hl1, hfr_eq, rfl, rfl, fun _ _ _ hlat => ?_⟩
        have hgc := G1.hstruct.lat_in_v2c (-1) 2 hlat
        have := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd (.lat (-1) 2) (-1, 2)).mp hgc
        rw [hg] at this; cases this
      | some w =>
        dsimp only
        have hw_c := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd w (-1, 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst w (-1, 2)).mp hw_c
        have hw_v := G1.hstruct.v2c_sub w (-1, 2) hw_m
        by_cases hnoop : rName st1.h L = w ∨ st1.hasVert (rName st1.h L) = false
        · have heq_st : st1.mergeVert (rName st1.h L) w = st1 := by
            dsimp only [StripState.mergeVert]
            rcases hnoop with h1 | h2
            · rw [h1, vid_beq_self]; simp
            · rw [h2]; simp
          rw [heq_st]
          refine ⟨G1, hl1, hfr_eq, rfl, rfl, fun _ _ _ hlat => ?_⟩
          rcases hnoop with h1 | h2
          · exfalso
            have hgc := G1.hstruct.lat_in_v2c (-1) 2 hlat
            have hga := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd (.lat (-1) 2) (-1, 2)).mp hgc
            rw [hg] at hga; have := Option.some.inj hga; rw [hrname, this] at h1; cases h1
          · exact h2
        · push Not at hnoop
          have hold : st1.hasVert (rName st1.h L) = true := by cases h : st1.hasVert (rName st1.h L); exact (hnoop.2 h).elim; rfl
          have hno_v2c : st1.getCoord (rName st1.h L) = none := by
            cases hgc : st1.getCoord (rName st1.h L) with
            | none => rfl
            | some c =>
              exfalso; rw [hrname] at hgc
              have hm := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst (.r L) c).mp hgc
              obtain ⟨L', R', hfr', _, _, hok⟩ := G1.hstruct.v2c_base (.r L) c hm rfl
              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hc_eq : c = (-1, 2) := hok.2.2.2.2
              subst hc_eq
              have hga := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd (.r L) (-1, 2)).mp hgc
              rw [hg] at hga; exact hnoop.1 (hrname.trans (Option.some.inj hga).symm)
          have hw_lat : w = .lat (-1) 2 := by
            by_cases hl : isLat w = true
            · cases w with
              | lat r' s' => have := G1.hstruct.v2c_lat_self r' s' (-1, 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
              | _ => simp [isLat] at hl
            · exfalso
              have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
              obtain ⟨L', R', hfr', _, _, hok⟩ := G1.hstruct.v2c_base w (-1, 2) hw_m hbf
              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              cases w with
              | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | t i => rcases hok with ⟨_, hLi, _, hc'⟩; have := congrArg Prod.fst hc'; omega
              | s h0 => rcases hok with ⟨_, _, hRh0, _, hc'⟩; have := congrArg Prod.fst hc'; omega
              | r h1 =>
                rcases hok with ⟨_, _, hLh1, _, _⟩
                exact hnoop.1 (hrname.trans (congrArg VId.r hLh1))
              | _ => exact hok.elim
          have hemb_eq : canonicalEmb B st1.flatRun d2 (rName st1.h L) = canonicalEmb B st1.flatRun d2 w := by
            rw [hrname, hw_lat]; simp only [canonicalEmb, hfr_eq, ite_eq_left (And.intro hL1 hL5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := G1.verts_mem (.lat (-1) 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr_eq] at hxe
            exact (latPt_m1_2_eq_rPt B hL1 hL5 (Option.some.inj hxe ▸ hxX)).symm
          have hmf := mergeVert_fields st1 (rName st1.h L) w hnoop.1 hold
          obtain ⟨Gs1, hl1', hold_f, _⟩ := geoInv_mergeVert G1 hl1 hnoop.1 hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by rw [hrname]; simp [isRS, isD2])
            (fun h0 hh0 h23 => ⟨fun L' R' hfr' hR' hEq => by
                rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                rw [hrname] at hEq; cases hEq; omega,
              fun _ _ _ _ hEq => by rw [hrname] at hEq; cases hEq⟩)
            (fun hrne => by
              have hrc := (G1.hstruct.base_present.2.2.2.2 hrne).1
              refine ⟨(by rw [hrname]; intro h; cases h), fun hEq => by
                rw [hEq, hrc] at hno_v2c; cases hno_v2c⟩)
            hemb_eq
          exact ⟨Gs1, hl1', hmf.2.2.1.trans hfr_eq, hmf.1, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            fun _ _ _ _ => by rw [hmf.1]; exact hold_f⟩
    · rw [ite_eq_right hc]
      refine ⟨G1, hl1, hfr_eq, rfl, rfl, fun hL1 hL5 hLor _ => ?_⟩
      exfalso; exact hc (by simp [hL1, hL5, hLor])
  obtain ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1⟩ := hs1
  -- Pass 2b: merge `VId.r 1` into `w` at `(0, 2)` when `L = 0`
  let s2 := if L == 0 then
      match s1.getAtCoord (0, 2) with | some w => s1.mergeVert (VId.r 1) w | none => s1
    else s1
  have hs2 : GeoInv B b d2 s2 ∧
      (∀ u c₁ w c₂, s2.getCoord u = some c₁ → s2.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s2.hasEdge u w = true) ∧
      s2.flatRun = some (L, R) ∧ s2.h = st1.h ∧ s2.v2c = st1.v2c ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s2.h = some (L - 1)) → s2.hasVert (.lat (-1) 2) = true → s2.hasVert (rName s2.h L) = false) ∧
      (L = 0 → s2.hasVert (.lat 0 2) = true → s2.hasVert (.r 1) = false) := by
    dsimp only [s2]
    by_cases hc : (L == 0) = true
    · rw [ite_eq_left hc]
      have hL0 : L = 0 := beq_iff_eq.mp hc
      cases hg : s1.getAtCoord (0, 2) with
      | none =>
        refine ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1, fun _ hlat => ?_⟩
        have hgc := Gs1.hstruct.lat_in_v2c 0 2 hlat
        have := (getCoord_iff_getAtCoord Gs1.hstruct.v2c_nodup_fst Gs1.hstruct.v2c_nodup_snd (.lat 0 2) (0, 2)).mp hgc
        rw [hg] at this; cases this
      | some w =>
        dsimp only
        have hw_c := (getCoord_iff_getAtCoord Gs1.hstruct.v2c_nodup_fst Gs1.hstruct.v2c_nodup_snd w (0, 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff Gs1.hstruct.v2c_nodup_fst w (0, 2)).mp hw_c
        have hw_v := Gs1.hstruct.v2c_sub w (0, 2) hw_m
        have hw_lat : w = .lat 0 2 := by
          by_cases hl : isLat w = true
          · cases w with
            | lat r' s' => have := Gs1.hstruct.v2c_lat_self r' s' (0, 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
            | _ => simp [isLat] at hl
          · exfalso
            have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
            obtain ⟨L', R', hfr', _, _, hok⟩ := Gs1.hstruct.v2c_base w (0, 2) hw_m hbf
            rw [hfr1] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            cases w with
            | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | t i => rcases hok with ⟨htd, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd; omega
            | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | _ => exact hok.elim
        by_cases hold : s1.hasVert (.r 1) = true
        · have hne : (VId.r 1 : VId) ≠ w := by rw [hw_lat]; intro h; cases h
          have hno_v2c : s1.getCoord (.r 1) = none := by
            cases hgc : s1.getCoord (.r 1) with
            | none => rfl
            | some c =>
              exfalso
              have hm := (getCoord_eq_some_iff Gs1.hstruct.v2c_nodup_fst (.r 1) c).mp hgc
              obtain ⟨_, _, _, _, _, hok⟩ := Gs1.hstruct.v2c_base (.r 1) c hm rfl
              omega
          have hemb_eq : canonicalEmb B s1.flatRun d2 (.r 1) = canonicalEmb B s1.flatRun d2 w := by
            rw [hw_lat]; simp only [canonicalEmb, hfr1, ite_eq_left (by omega : 1 ≤ 1 ∧ 1 ≤ 5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := Gs1.verts_mem (.lat 0 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr1] at hxe
            have hfr0 := Gs1.hfr L R hfr1
            have hsh := isFlatRun_latPt_shift B (hL0 ▸ hfr0) (k := 1) (by omega) (by omega) (-1) 2
            have hsh' : latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) = latPt (B.pPt ((1 : Nat) : Int)) (B.eVec 1) (-1, 2) := by
              simpa using hsh
            have hx0 : latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) ∈ M.X := by
              have : x = latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) := by
                have := (Option.some.inj hxe).symm; simpa [hL0] using this
              exact this ▸ hxX
            have hEq := latPt_m1_2_eq_rPt B (i := 1) (by omega) (by omega) (hsh' ▸ hx0)
            simpa [hL0, hsh'] using hEq.symm
          have hmf := mergeVert_fields s1 (.r 1) w hne hold
          obtain ⟨Gs2, hl2', hold_f, _⟩ := geoInv_mergeVert Gs1 hls1 hne hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by simp [isRS, isD2])
            (fun h0 _ h23 => ⟨(fun _ _ _ _ hEq => by cases hEq; omega), (fun _ _ _ _ hEq => by cases hEq)⟩)
            (fun _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
            hemb_eq
          exact ⟨Gs2, hl2', hmf.2.2.1.trans hfr1, hmf.1.trans hh1, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv2c1,
            fun h1 _ _ _ => by omega, fun _ _ => hold_f⟩
        · have hold_f : s1.hasVert (.r 1) = false := by cases h : s1.hasVert (.r 1); rfl; exact (hold h).elim
          have heq_st : s1.mergeVert (.r 1) w = s1 := by simp [StripState.mergeVert, hold_f]
          rw [heq_st]
          exact ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1, fun _ _ => hold_f⟩
    · rw [ite_eq_right hc]
      exact ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1, fun h0 _ => by exfalso; exact hc (beq_iff_eq.mpr h0)⟩
  obtain ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b⟩ := hs2
  -- Pass 2c: merge `sName s2.h R` into `w` at `(R - L, 2)` when `1 ≤ R ≤ 5 ∧ !isTDef s2.h R`
  let s3 := if decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s2.h R then
      match s2.getAtCoord (Ri - Li, 2) with | some w => s2.mergeVert (sName s2.h R) w | none => s2
    else s2
  have hs3 : GeoInv B b d2 s3 ∧
      (∀ u c₁ w c₂, s3.getCoord u = some c₁ → s3.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s3.hasEdge u w = true) ∧
      s3.flatRun = some (L, R) ∧ s3.h = st1.h ∧ s3.v2c = st1.v2c ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s3.h = some (L - 1)) → s3.hasVert (.lat (-1) 2) = true → s3.hasVert (rName s3.h L) = false) ∧
      (L = 0 → s3.hasVert (.lat 0 2) = true → s3.hasVert (.r 1) = false) ∧
      (1 ≤ R → R ≤ 5 → isTDef s3.h R = false → s3.hasVert (.lat ((R : Int) - (L : Int)) 2) = true → s3.hasVert (sName s3.h R) = false) := by
    dsimp only [s3]
    by_cases hc : (decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s2.h R) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨hR1, hR5⟩, hntR⟩
      have hR_or : R = 5 ∨ s2.h = some R := by
        by_cases h5 : R = 5
        · exact Or.inl h5
        · simp only [isTDef, Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hntR
          rcases hntR with (h1 | h4) | hEq; omega; omega; exact Or.inr hEq
      have hsname : sName s2.h R = .s R := by
        dsimp only [sName]; rcases hR_or with rfl | hbrk
        · simp
        · by_cases h5 : R = 5; subst h5; simp; simp [h5, hbrk]
      cases hg : s2.getAtCoord (Ri - Li, 2) with
      | none =>
        refine ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b, fun _ _ _ hlat => ?_⟩
        have hgc := Gs2.hstruct.lat_in_v2c ((R : Int) - (L : Int)) 2 hlat
        have hga := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd (.lat ((R : Int) - (L : Int)) 2) ((R : Int) - (L : Int), 2)).mp hgc
        have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
        rw [hRiLi] at hg; rw [hg] at hga; cases hga
      | some w =>
        dsimp only
        have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
        rw [hRiLi] at hg
        have hw_c := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd w ((R : Int) - (L : Int), 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff Gs2.hstruct.v2c_nodup_fst w ((R : Int) - (L : Int), 2)).mp hw_c
        have hw_v := Gs2.hstruct.v2c_sub w ((R : Int) - (L : Int), 2) hw_m
        by_cases hnoop : sName s2.h R = w ∨ s2.hasVert (sName s2.h R) = false
        · have heq_st : s2.mergeVert (sName s2.h R) w = s2 := by
            dsimp only [StripState.mergeVert]
            rcases hnoop with h1 | h2
            · rw [h1, vid_beq_self]; simp
            · rw [h2]; simp
          rw [heq_st]
          refine ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b, fun _ _ _ hlat => ?_⟩
          rcases hnoop with h1 | h2
          · exfalso
            have hgc := Gs2.hstruct.lat_in_v2c ((R : Int) - (L : Int)) 2 hlat
            have hga := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd (.lat ((R : Int) - (L : Int)) 2) ((R : Int) - (L : Int), 2)).mp hgc
            rw [hg] at hga; have := Option.some.inj hga; rw [hsname, this] at h1; cases h1
          · exact h2
        · push Not at hnoop
          have hold : s2.hasVert (sName s2.h R) = true := by cases h : s2.hasVert (sName s2.h R); exact (hnoop.2 h).elim; rfl
          have hno_v2c : s2.getCoord (sName s2.h R) = none := by
            cases hgc : s2.getCoord (sName s2.h R) with
            | none => rfl
            | some c =>
              exfalso; rw [hsname] at hgc
              have hm := (getCoord_eq_some_iff Gs2.hstruct.v2c_nodup_fst (.s R) c).mp hgc
              obtain ⟨L', R', hfr', _, _, hok⟩ := Gs2.hstruct.v2c_base (.s R) c hm rfl
              rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hc_eq : c = ((R : Int) - (L : Int), 2) := hok.2.2.2.2
              subst hc_eq
              have hga := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd (.s R) ((R : Int) - (L : Int), 2)).mp hgc
              rw [hg] at hga; exact hnoop.1 (hsname.trans (Option.some.inj hga).symm)
          have hw_lat : w = .lat ((R : Int) - (L : Int)) 2 := by
            by_cases hl : isLat w = true
            · cases w with
              | lat r' s' => have := Gs2.hstruct.v2c_lat_self r' s' ((R : Int) - (L : Int), 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
              | _ => simp [isLat] at hl
            · exfalso
              have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
              obtain ⟨L', R', hfr', _, _, hok⟩ := Gs2.hstruct.v2c_base w ((R : Int) - (L : Int), 2) hw_m hbf
              rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              cases w with
              | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | t i => rcases hok with ⟨_, _, hiR, hc'⟩; have := congrArg Prod.fst hc'; omega
              | s h0 => rcases hok with ⟨_, _, hRh0, _, _⟩; exact hnoop.1 (hsname.trans (congrArg VId.s hRh0))
              | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
              | _ => exact hok.elim
          have hemb_eq : canonicalEmb B s2.flatRun d2 (sName s2.h R) = canonicalEmb B s2.flatRun d2 w := by
            rw [hsname, hw_lat]; simp only [canonicalEmb, hfr2, ite_eq_left (And.intro hR1 hR5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := Gs2.verts_mem (.lat ((R : Int) - (L : Int)) 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr2] at hxe
            have hsh := isFlatRun_latPt_shift B (Gs2.hfr L R hfr2) (k := R) (by omega) (le_refl R) 0 2
            have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) =
                latPt (B.pPt (R : Int)) (B.eVec R) (0, 2) := by simpa using hsh
            rw [hsh']; exact (latPt_0_2_eq_sPt B hR1 hR5 (hsh' ▸ (Option.some.inj hxe ▸ hxX))).symm
          have hmf := mergeVert_fields s2 (sName s2.h R) w hnoop.1 hold
          obtain ⟨Gs3, hl3', hold_f, hoth⟩ := geoInv_mergeVert Gs2 hls2 hnoop.1 hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by rw [hsname]; simp [isRS, isD2])
            (fun h0 hh0 h23 => ⟨(fun _ _ _ _ hEq => by rw [hsname] at hEq; cases hEq),
              (fun L' R' hfr' hL' hEq => by
                rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                rw [hsname] at hEq; cases hEq; omega)⟩)
            (fun hrne => by
              obtain ⟨R', hR'5, _, hfr3⟩ := Gs2.hstruct.d2_flags_ok.2.2.2.2 hrne
              rw [hfr2] at hfr3; rcases Prod.mk.inj (Option.some.inj hfr3) with ⟨rfl, rfl⟩
              rw [hsname]; refine ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩)
            hemb_eq
          refine ⟨Gs3, hl3', hmf.2.2.1.trans hfr2, hmf.1.trans hh2, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv2c2,
            fun hL1 hL5 hLor hlat => ?_, fun hL0 hlat => ?_, fun _ _ _ _ => by rw [hmf.1]; exact hold_f⟩
          · have hlat2 : s2.hasVert (.lat (-1) 2) = true := by
              rw [← hoth (.lat (-1) 2) (by rw [hsname]; intro h; cases h)]; exact hlat
            have hrne : rName s2.h L ≠ sName s2.h R := by
              rw [hsname]; dsimp only [rName]; split_ifs <;> (intro h; cases h)
            rw [hmf.1, hoth _ hrne]; exact hna2a hL1 hL5 (hmf.1 ▸ hLor) hlat2
          · have hlat2 : s2.hasVert (.lat 0 2) = true := by
              rw [← hoth (.lat 0 2) (by rw [hsname]; intro h; cases h)]; exact hlat
            rw [hoth (.r 1) (by rw [hsname]; intro h; cases h)]; exact hna2b hL0 hlat2
    · rw [ite_eq_right hc]
      refine ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b, fun hR1 hR5 hntR _ => ?_⟩
      exfalso; exact hc (by simp [hR1, hR5, hntR])
  obtain ⟨Gs3, hls3, hfr3, hh3, hv2c3, hna3a, hna3b, hna3c⟩ := hs3
  -- Pass 2d: merge `VId.s 5` into `w` at `(5 - L, 2)` when `L ≤ 5 ∧ 5 ≤ R`
  let s4 := if decide (L ≤ 5) && decide (5 ≤ R) then
      match s3.getAtCoord (5 - Li, 2) with | some w => s3.mergeVert (VId.s 5) w | none => s3
    else s3
  have hs4 : GeoInv B b d2 s4 ∧
      (∀ u c₁ w c₂, s4.getCoord u = some c₁ → s4.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s4.hasEdge u w = true) ∧
      s4.flatRun = some (L, R) ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s4.h = some (L - 1)) → s4.hasVert (.lat (-1) 2) = true → s4.hasVert (rName s4.h L) = false) ∧
      (L = 0 → s4.hasVert (.lat 0 2) = true → s4.hasVert (.r 1) = false) ∧
      (1 ≤ R → R ≤ 5 → isTDef s4.h R = false → s4.hasVert (.lat ((R : Int) - (L : Int)) 2) = true → s4.hasVert (sName s4.h R) = false) ∧
      (L ≤ 5 → 5 ≤ R → s4.hasVert (.lat (5 - (L : Int)) 2) = true → s4.hasVert (.s 5) = false) := by
    dsimp only [s4]
    by_cases hc : (decide (L ≤ 5) && decide (5 ≤ R)) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hL5, h5R⟩
      have hLi : 5 - Li = 5 - (L : Int) := by simp [Li]
      rw [hLi]
      cases hg : s3.getAtCoord (5 - (L : Int), 2) with
      | none =>
        refine ⟨Gs3, hls3, hfr3, hna3a, hna3b, hna3c, fun _ _ hlat => ?_⟩
        have hgc := Gs3.hstruct.lat_in_v2c (5 - (L : Int)) 2 hlat
        have hga := (getCoord_iff_getAtCoord Gs3.hstruct.v2c_nodup_fst Gs3.hstruct.v2c_nodup_snd (.lat (5 - (L : Int)) 2) (5 - (L : Int), 2)).mp hgc
        rw [hg] at hga; cases hga
      | some w =>
        dsimp only
        have hw_c := (getCoord_iff_getAtCoord Gs3.hstruct.v2c_nodup_fst Gs3.hstruct.v2c_nodup_snd w (5 - (L : Int), 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff Gs3.hstruct.v2c_nodup_fst w (5 - (L : Int), 2)).mp hw_c
        have hw_v := Gs3.hstruct.v2c_sub w (5 - (L : Int), 2) hw_m
        have hw_lat : w = .lat (5 - (L : Int)) 2 := by
          by_cases hl : isLat w = true
          · cases w with
            | lat r' s' => have := Gs3.hstruct.v2c_lat_self r' s' (5 - (L : Int), 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
            | _ => simp [isLat] at hl
          · exfalso
            have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
            obtain ⟨L', R', hfr', _, _, hok⟩ := Gs3.hstruct.v2c_base w (5 - (L : Int), 2) hw_m hbf
            rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            cases w with
            | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | t i => rcases hok with ⟨htd, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd; omega
            | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | _ => exact hok.elim
        by_cases hold : s3.hasVert (.s 5) = true
        · have hne : (VId.s 5 : VId) ≠ w := by rw [hw_lat]; intro h; cases h
          have hno_v2c : s3.getCoord (.s 5) = none := by
            cases hgc : s3.getCoord (.s 5) with
            | none => rfl
            | some c =>
              exfalso
              have hm := (getCoord_eq_some_iff Gs3.hstruct.v2c_nodup_fst (.s 5) c).mp hgc
              obtain ⟨_, _, _, _, _, hok⟩ := Gs3.hstruct.v2c_base (.s 5) c hm rfl
              omega
          have hemb_eq : canonicalEmb B s3.flatRun d2 (.s 5) = canonicalEmb B s3.flatRun d2 w := by
            rw [hw_lat]; simp only [canonicalEmb, hfr3, ite_eq_left (by omega : 1 ≤ 5 ∧ 5 ≤ 5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := Gs3.verts_mem (.lat (5 - (L : Int)) 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr3] at hxe
            have hsh := isFlatRun_latPt_shift B (Gs3.hfr L R hfr3) (k := 5) hL5 h5R 0 2
            have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) (5 - (L : Int), 2) =
                latPt (B.pPt ((5 : Nat) : Int)) (B.eVec 5) (0, 2) := by simpa using hsh
            rw [hsh']; exact (latPt_0_2_eq_sPt B (i := 5) (by omega) (by omega) (hsh' ▸ (Option.some.inj hxe ▸ hxX))).symm
          have hmf := mergeVert_fields s3 (.s 5) w hne hold
          obtain ⟨Gs4, hl4', hold_f, hoth⟩ := geoInv_mergeVert Gs3 hls3 hne hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by simp [isRS, isD2])
            (fun h0 _ h23 => ⟨(fun _ _ _ _ hEq => by cases hEq), (fun _ _ _ _ hEq => by cases hEq; omega)⟩)
            (fun _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
            hemb_eq
          refine ⟨Gs4, hl4', hmf.2.2.1.trans hfr3,
            fun hL1 hL5' hLor hlat => ?_, fun hL0 hlat => ?_, fun hR1 hR5 hntR hlat => ?_, fun _ _ _ => hold_f⟩
          · have hlat3 : s3.hasVert (.lat (-1) 2) = true := by rw [← hoth _ (by intro h; cases h)]; exact hlat
            have hrne : rName s3.h L ≠ .s 5 := by dsimp only [rName]; split_ifs <;> (intro h; cases h)
            rw [hmf.1, hoth _ hrne]; exact hna3a hL1 hL5' (hmf.1 ▸ hLor) hlat3
          · have hlat3 : s3.hasVert (.lat 0 2) = true := by rw [← hoth _ (by intro h; cases h)]; exact hlat
            rw [hoth (.r 1) (by intro h; cases h)]; exact hna3b hL0 hlat3
          · have hlat3 : s3.hasVert (.lat ((R : Int) - (L : Int)) 2) = true := by rw [← hoth _ (by intro h; cases h)]; exact hlat
            by_cases hs5 : sName s3.h R = .s 5
            · rw [hmf.1, hs5]; exact hold_f
            · rw [hmf.1, hoth _ hs5]; exact hna3c hR1 hR5 (hmf.1 ▸ hntR) hlat3
        · have hold_f : s3.hasVert (.s 5) = false := by cases h : s3.hasVert (.s 5); rfl; exact (hold h).elim
          have heq_st : s3.mergeVert (.s 5) w = s3 := by simp [StripState.mergeVert, hold_f]
          rw [heq_st]
          exact ⟨Gs3, hls3, hfr3, hna3a, hna3b, hna3c, fun _ _ _ => hold_f⟩
    · rw [ite_eq_right hc]
      refine ⟨Gs3, hls3, hfr3, hna3a, hna3b, hna3c, fun hL5 h5R _ => ?_⟩
      exfalso; exact hc (by simp [hL5, h5R])
  obtain ⟨Gs4, hls4, hfr4, hna4a, hna4b, hna4c, hna4d⟩ := hs4
  refine ⟨⟨Gs4, fun L' R' hfr' => ?_, hls4⟩, hfr4⟩
  rw [hfr4] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
  exact ⟨hna4a, hna4b, hna4c, hna4d⟩

/-- One step of the `v2c.foldl` loop in `refreshAll` (Stage 2b). -/
private def refreshV2cStep (L R : Nat) (acc : StripState) (p : VId × (Int × Int)) : StripState :=
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  let (w, cw) := p
  let occDirs := eisDirs.filter (fun (d : Int × Int) => (acc.getAtCoord (cw.1 + d.1, cw.2 + d.2)).isSome)
  let nOcc := occDirs.length
  if isLat w then
    let (acc', extraCap) := eisDirs.foldl (fun (stEc : StripState × Nat) (d : Int × Int) =>
      let (a, ec) := stEc
      let nc := (cw.1 + d.1, cw.2 + d.2)
      if (a.getAtCoord nc).isSome then (a, ec)
      else
        let (a1, ec1) :=
          if nc == (Ri - Li + 1, 1) && decide (R + 1 ≤ 7) && a.hasVert (VId.q (R + 1)) then
            (a.addEdge w (VId.q (R + 1)), ec + 1)
          else (a, ec)
        if nc == (-1, 1) && decide (L ≥ 1) && a1.hasVert (VId.q (L - 1)) then
          (a1.addEdge w (VId.q (L - 1)), ec1 + 1)
        else (a1, ec1)) (acc, 0)
    acc'.minExt w (6 - nOcc - extraCap)
  else if isT w then
    let nSf := ((acc.neighbors w).filter (fun u => isRS u && (acc.getCoord u).isNone)).length
    acc.minExt w (6 - nOcc - nSf)
  else if w == VId.q 6 then
    let outK := ((acc.neighbors w).filter (fun u => !isPQ u)).length
    acc.minExt w (2 - outK)
  else acc

/-- Helper: `refreshAll` Stage 2b (`v2c.foldl` degree caps for `isLat`, `isT`, and `q 6`) preserves `PostMergeInv`. -/
private lemma refreshAll_stage2b {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {s : StripState} {L R : Nat}
    (Ps : PostMergeInv B b d2 s) (hfr_eq : s.flatRun = some (L, R)) :
    let s' : StripState := s.v2c.foldl (refreshV2cStep L R) s
    PostMergeInv B b d2 s' ∧ s'.flatRun = some (L, R) ∧ s'.v2c = s.v2c := by
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
  -- Prove per-item step for any `(w, cw) ∈ acc.v2c`:
  have hstep : ∀ (acc : StripState) (w : VId) (cw : Int × Int),
      PostMergeInv B b d2 acc → acc.flatRun = some (L, R) → (w, cw) ∈ acc.v2c →
      let r := refreshV2cStep L R acc (w, cw)
      PostMergeInv B b d2 r ∧ r.flatRun = some (L, R) ∧ r.v2c = acc.v2c := by
    intro acc w cw Pacc hfr_a hwm
    dsimp only [refreshV2cStep]
    have G := Pacc.hgeo
    have hfr := G.hfr L R hfr_a
    have hLR := hfr.1; have hR7 := hfr.2.1
    have heL := eVec_unit B.A (by omega : L ≤ 7)
    have hw_c : acc.getCoord w = some cw := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w cw).mpr hwm
    have hw_v : acc.hasVert w = true := G.hstruct.v2c_sub w cw hwm
    obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb G hw_c
    rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
    let occDirs := eisDirs.filter (fun (d : Int × Int) => (acc.getAtCoord (cw.1 + d.1, cw.2 + d.2)).isSome)
    -- Case 1: `isLat w`
    by_cases hlat : isLat w = true
    · simp only [hlat, ↓reduceIte]
      have hlat_occ : ∃ d₀ ∈ eisDirs, (acc.getAtCoord (cw.1 + d₀.1, cw.2 + d₀.2)).isSome = true := by
        cases w with
        | lat r' s' =>
          have := G.hstruct.v2c_lat_self r' s' cw hwm; subst this
          exact G.hstruct.lat_has_occ r' s' hw_v
        | _ => simp [isLat] at hlat
      -- Characterize the `eisDirs.foldl` loop inductively!
      let dirStep := fun (stEc : StripState × Nat) (d : Int × Int) =>
        let (a, ec) := stEc
        let nc := (cw.1 + d.1, cw.2 + d.2)
        if (a.getAtCoord nc).isSome then (a, ec)
        else
          let (a1, ec1) :=
            if nc == (Ri - Li + 1, 1) && decide (R + 1 ≤ 7) && a.hasVert (VId.q (R + 1)) then
              (a.addEdge w (VId.q (R + 1)), ec + 1)
            else (a, ec)
          if nc == (-1, 1) && decide (L ≥ 1) && a1.hasVert (VId.q (L - 1)) then
            (a1.addEdge w (VId.q (L - 1)), ec1 + 1)
          else (a1, ec1)
      have hfold_lat : ∀ (ds : List (Int × Int)) (a : StripState) (ec : Nat),
          ds.Nodup → (∀ d ∈ ds, d ∈ eisDirs) →
          PostMergeInv B b d2 a → a.flatRun = some (L, R) → a.v2c = acc.v2c → a.verts = acc.verts →
          (ec = 0 ∨ (ec = 1 ∧ ∃ d_bad ∈ eisDirs, (a.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2)).isNone = true ∧
            ∃ k_bad : Nat, k_bad ≤ 7 ∧ a.hasEdge w (.q k_bad) = true ∧
            dist (B.qPt k_bad) (latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d_bad.1, cw.2 + d_bad.2)) < 1 ∧
            ((cw.1 + d_bad.1, cw.2 + d_bad.2) = ((R : Int) - (L : Int) + 1, 1) ∨
             (cw.1 + d_bad.1, cw.2 + d_bad.2) = (-1, 1)) ∧
            d_bad ∉ ds)) →
          let (a', ec') := ds.foldl dirStep (a, ec)
          PostMergeInv B b d2 a' ∧ a'.flatRun = some (L, R) ∧ a'.v2c = acc.v2c ∧ a'.verts = acc.verts ∧
          (ec' = 0 ∨ (ec' = 1 ∧ ∃ d_bad ∈ eisDirs, (a'.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2)).isNone = true ∧
            ∃ k_bad : Nat, k_bad ≤ 7 ∧ a'.hasEdge w (.q k_bad) = true ∧
            dist (B.qPt k_bad) (latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d_bad.1, cw.2 + d_bad.2)) < 1)) := by
        intro ds; induction ds with
        | nil =>
          intro a ec _ _ Pa hfra hv2ca hva hec
          refine ⟨Pa, hfra, hv2ca, hva, ?_⟩
          rcases hec with rfl | ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3⟩
        | cons d rest ih =>
          intro a ec hnd hsub Pa hfra hv2ca hva hec
          rw [List.nodup_cons] at hnd
          have hd_dir : d ∈ eisDirs := hsub d (List.mem_cons_self ..)
          have hrest_sub : ∀ d' ∈ rest, d' ∈ eisDirs := fun d' h => hsub d' (List.mem_cons_of_mem d h)
          simp only [List.foldl_cons, dirStep]
          set nc := (cw.1 + d.1, cw.2 + d.2)
          have hw_va : a.hasVert w = true := by dsimp only [StripState.hasVert]; rw [hva]; exact hw_v
          have hw_ca : a.getCoord w = some cw := by dsimp only [StripState.getCoord]; rw [hv2ca]; exact hw_c
          have hadd_q_pm : ∀ (k : Nat), a.hasVert (.q k) = true →
              ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
               (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1)) →
              PostMergeInv B b d2 (a.addEdge w (.q k)) ∧ (a.addEdge w (.q k)).flatRun = some (L, R) ∧
              (a.addEdge w (.q k)).v2c = acc.v2c ∧ (a.addEdge w (.q k)).verts = acc.verts := by
            intro k hqk hcl
            have hfa := addEdge_fields a w (.q k)
            have hw_isLat : ∃ r' s', w = .lat r' s' := by cases w <;> simp [isLat] at hlat; exact ⟨_, _, rfl⟩
            have Ga' : GeoInv B b d2 (a.addEdge w (.q k)) := geoInv_addEdge Pa.hgeo hw_va hqk
              (fun _ => Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨L, R, cw, k, hfra, hlat, hw_ca, rfl, hcl⟩)))))
              (fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; rcases hw_isLat with ⟨_, _, heq⟩; rw [heq] at h1; cases h1; cases h2)
              (fun _ x i h _ _ => by
                rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
                · cases h2
                · rcases hw_isLat with ⟨_, _, heq⟩; rw [heq] at h2; cases h2)
            exact ⟨⟨Ga', by simpa [NoFlankAlias, hfa.2.2.1, hfa.1, StripState.hasVert, hfa.2.2.2.2.2.2.2.2.2.2.2.1] using Pa.hno_alias,
              fun u c₁ v c₂ h1 h2 hn => (hasEdge_addEdge a w (.q k) u v).mpr
                (Or.inr (Pa.hlattice_nb u c₁ v c₂ (by simpa [StripState.getCoord, hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h1)
                  (by simpa [StripState.getCoord, hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h2) hn))⟩,
              hfa.2.2.1.trans hfra, hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv2ca, hfa.2.2.2.2.2.2.2.2.2.2.2.1.trans hva⟩
          have hno_prev : ∀ (hnc : nc = ((R : Int) - (L : Int) + 1, 1) ∨ nc = (-1, 1)), ec = 0 := by
            intro hnc
            rcases hec with rfl | ⟨_, d_bad, _, _, _, _, _, _, hbad_nc, hbad_not⟩
            · rfl
            · exfalso
              have hne_d : d ≠ d_bad := fun h => hbad_not (h ▸ List.mem_cons_self ..)
              have hnorm_d : eisNorm2 cw nc = 1 := eisNorm2_add_eisDir cw d hd_dir
              have hnorm_bad : eisNorm2 cw (cw.1 + d_bad.1, cw.2 + d_bad.2) = 1 := eisNorm2_add_eisDir cw d_bad ‹_›
              rcases hnc with h1 | h1 <;> rcases hbad_nc with h2 | h2
              · have heq := h1.trans h2.symm; dsimp only [nc] at heq
                exact hne_d (Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega))
              · rw [h1] at hnorm_d; rw [h2] at hnorm_bad; exact not_both_extraCap_dirs hLR cw ⟨hnorm_bad, hnorm_d⟩
              · rw [h1] at hnorm_d; rw [h2] at hnorm_bad; exact not_both_extraCap_dirs hLR cw ⟨hnorm_d, hnorm_bad⟩
              · have heq := h1.trans h2.symm; dsimp only [nc] at heq
                exact hne_d (Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega))
          by_cases hocc : (a.getAtCoord nc).isSome = true
          · rw [ite_eq_left hocc]
            refine ih a ec hnd.2 hrest_sub Pa hfra hv2ca hva ?_
            rcases hec with rfl | ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, hk5⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, fun h => hk5 (List.mem_cons_of_mem d h)⟩
          · rw [ite_eq_right hocc]
            have hnone : (a.getAtCoord nc).isNone = true := by cases h : a.getAtCoord nc; rfl; simp [h] at hocc
            by_cases hc1 : (nc == (Ri - Li + 1, 1) && decide (R + 1 ≤ 7) && a.hasVert (.q (R + 1))) = true
            · rw [ite_eq_left hc1]
              simp only [Bool.and_eq_true, coord_beq_iff, decide_eq_true_eq] at hc1
              rcases hc1 with ⟨⟨hnc1, hR6⟩, hqR⟩
              rw [hRiLi] at hnc1
              have hnorm1 : eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1 := hnc1 ▸ eisNorm2_add_eisDir cw d hd_dir
              have hc2_f : (nc == (-1, 1) && decide (L ≥ 1) && (a.addEdge w (.q (R + 1))).hasVert (.q (L - 1))) = false := by
                have hne_nc : nc ≠ (-1, 1) := by rw [hnc1]; intro h; have := congrArg Prod.fst h; omega
                have : (nc == (-1, 1)) = false := by cases h : (nc == (-1, 1)); rfl; exact (hne_nc (coord_beq_iff _ _ |>.mp h)).elim
                simp [this]
              rw [hc2_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hec0 : ec = 0 := hno_prev (Or.inl hnc1)
              obtain ⟨Pa1, hfr1, hv2c1, hva1⟩ := hadd_q_pm (R + 1) hqR (Or.inr ⟨hR6, rfl, hnorm1⟩)
              refine ih _ (ec + 1) hnd.2 hrest_sub Pa1 hfr1 hv2c1 hva1 ?_
              right; refine ⟨by omega, d, hd_dir, ?_, R + 1, hR6, ?_, ?_, Or.inl hnc1, hnd.1⟩
              · dsimp only [StripState.getAtCoord]; rw [hv2c1, ← hv2ca]; exact hnone
              · exact (hasEdge_addEdge a w (.q (R + 1)) w (.q (R + 1))).mpr
                  (Or.inl ⟨(by intro h; cases h; simp [isLat] at hlat), Or.inl ⟨rfl, rfl⟩⟩)
              · change dist (B.qPt (R + 1)) (latPt (B.pPt (L : Int)) (B.eVec L) nc) < 1
                rw [hnc1]; exact dist_qRp1_latPt_RLp1_1_lt_one B hfr hR6
            · rw [ite_eq_right hc1]
              by_cases hc2 : (nc == (-1, 1) && decide (L ≥ 1) && a.hasVert (.q (L - 1))) = true
              · rw [ite_eq_left hc2]
                simp only [Bool.and_eq_true, coord_beq_iff, decide_eq_true_eq] at hc2
                rcases hc2 with ⟨⟨hnc2, hL1⟩, hqL⟩
                have hnorm2 : eisNorm2 cw (-1, 1) = 1 := hnc2 ▸ eisNorm2_add_eisDir cw d hd_dir
                have hec0 : ec = 0 := hno_prev (Or.inr hnc2)
                obtain ⟨Pa1, hfr1, hv2c1, hva1⟩ := hadd_q_pm (L - 1) hqL (Or.inl ⟨hL1, rfl, hnorm2⟩)
                refine ih _ (ec + 1) hnd.2 hrest_sub Pa1 hfr1 hv2c1 hva1 ?_
                right; refine ⟨by omega, d, hd_dir, ?_, L - 1, by omega, ?_, ?_, Or.inr hnc2, hnd.1⟩
                · dsimp only [StripState.getAtCoord]; rw [hv2c1, ← hv2ca]; exact hnone
                · exact (hasEdge_addEdge a w (.q (L - 1)) w (.q (L - 1))).mpr
                    (Or.inl ⟨(by intro h; cases h; simp [isLat] at hlat), Or.inl ⟨rfl, rfl⟩⟩)
                · change dist (B.qPt (L - 1)) (latPt (B.pPt (L : Int)) (B.eVec L) nc) < 1
                  rw [hnc2]; exact dist_qLm1_latPt_m1_1_lt_one B hL1 (by omega)
              · rw [ite_eq_right hc2]
                refine ih a ec hnd.2 hrest_sub Pa hfra hv2ca hva ?_
                rcases hec with rfl | ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, hk5⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, fun h => hk5 (List.mem_cons_of_mem d h)⟩
      -- Apply `hfold_lat` to `eisDirs`!
      have hfl_res := hfold_lat eisDirs acc 0 eisDirs_nodup (fun _ h => h) Pacc hfr_a rfl rfl (Or.inl rfl)
      rcases hres_eq : eisDirs.foldl dirStep (acc, 0) with ⟨acc', extraCap⟩
      rw [hres_eq] at hfl_res
      obtain ⟨Pacc', hfr', hv2c', _, hec'⟩ := hfl_res
      refine ⟨postMerge_minExt Pacc' w (6 - occDirs.length - extraCap) ?_, hfr', hv2c'⟩
      intro _ x hwx
      have hwc' : acc'.getCoord w = some cw := by dsimp only [StripState.getCoord]; rw [hv2c']; exact hw_c
      obtain ⟨L', R', hfr'', _, _, hw_lat'⟩ := geoInv_coord_emb Pacc'.hgeo hwc'
      rw [hfr'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
      rw [hw_lat'] at hwx; have hx_eq : x = latPt (B.pPt (L : Int)) (B.eVec L) cw := (Option.some.inj hwx).symm
      subst hx_eq
      set O : Finset (Int × Int) := occDirs.toFinset
      have hO_card : O.card = occDirs.length := List.toFinset_card_of_nodup (eisDirs_nodup.filter _)
      have hO_sub : ∀ d ∈ O, d ∈ eisDirs := fun d hd => (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      have hO_mem : ∀ d ∈ O, latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2) ∈ M.X := by
        intro d hd
        have hs := (List.mem_filter.mp (List.mem_toFinset.mp hd)).2
        cases hga : acc.getAtCoord (cw.1 + d.1, cw.2 + d.2) with
        | none => rw [hga] at hs; simp at hs
        | some u =>
          have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
          obtain ⟨L'', R'', hfr'', _, hu_v, hu_lat⟩ := geoInv_coord_emb G huc
          rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
          obtain ⟨y, hyX, hye⟩ := G.verts_mem u hu_v
          rw [hu_lat] at hye; exact Option.some.inj hye ▸ hyX
      have hO_nb : O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2)) ⊆
          embedVOf (canonicalEmb B acc'.flatRun d2) (acc'.neighbors w) := by
        intro y hy; obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hy
        have hs := (List.mem_filter.mp (List.mem_toFinset.mp hdO)).2
        have hd_dir := hO_sub d hdO
        cases hga : acc.getAtCoord (cw.1 + d.1, cw.2 + d.2) with
        | none => rw [hga] at hs; simp at hs
        | some u =>
          have hga' : acc'.getAtCoord (cw.1 + d.1, cw.2 + d.2) = some u := by
            dsimp only [StripState.getAtCoord]; rw [hv2c']; exact hga
          have huc' := (getCoord_iff_getAtCoord Pacc'.hgeo.hstruct.v2c_nodup_fst Pacc'.hgeo.hstruct.v2c_nodup_snd u _).mpr hga'
          obtain ⟨L'', R'', hfr'', _, _, hu_lat⟩ := geoInv_coord_emb Pacc'.hgeo huc'
          rw [hfr'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
          have hedge := Pacc'.hlattice_nb w cw u (cw.1 + d.1, cw.2 + d.2) hwc' huc' (eisNorm2_add_eisDir cw d hd_dir)
          exact (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff acc' w u).mpr hedge, hu_lat⟩
      rcases hec' with rfl | ⟨rfl, d_bad, hdb_dir, hdb_none, k_bad, hkb7, hkb_e, hkb_lt⟩
      · -- `extraCap = 0`: bound by `6 - O.card` via `unitNbs_card_le_six`!
        rw [Nat.sub_zero]
        set Opts := O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2))
        have hOpts_sub_nbs : Opts ⊆ unitNbs M.X (latPt (B.pPt (L : Int)) (B.eVec L) cw) := by
          intro y hy; obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hy
          refine Finset.mem_filter.mpr ⟨hO_mem d hdO, ?_⟩
          exact (dist_latPt_eq_one_iff (B.pPt (L : Int)) heL cw _).mpr (eisNorm2_add_eisDir cw d (hO_sub d hdO))
        have hOpts_card : Opts.card = occDirs.length := by
          rw [← hO_card]; refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
          have heq := latPt_inj heL h
          exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
        have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff
          (Finset.Subset.refl (unitNbs M.X (latPt (B.pPt (L : Int)) (B.eVec L) cw))) hO_nb)
        rw [Finset.card_sdiff_of_subset hOpts_sub_nbs, hOpts_card] at hc
        have hle6 := unitNbs_card_le_six M.hX (latPt (B.pPt (L : Int)) (B.eVec L) cw)
        exact hc.trans (by dsimp only [occDirs]; omega)
      · -- `extraCap = 1`: apply `lat_ext_cap_6_sub_occ_extra`!
        have hO_ne : O.Nonempty := by
          obtain ⟨d₀, hd₀_dir, hd₀_some⟩ := hlat_occ
          exact ⟨d₀, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hd₀_dir, hd₀_some⟩)⟩
        have hdb_not : d_bad ∉ O := by
          intro hmem; have hs := (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2
          have hnone' : (acc.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2)).isNone = true := by
            dsimp only [StripState.getAtCoord] at hdb_none ⊢; rw [← hv2c']; exact hdb_none
          cases hga : acc.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2) <;> simp [hga] at hs hnone'
        have hq_in_nb : B.qPt k_bad ∈ embedVOf (canonicalEmb B acc'.flatRun d2) (acc'.neighbors w) :=
          (mem_embedVOf _ _ _).mpr ⟨.q k_bad, (mem_neighbors_iff acc' w (.q k_bad)).mpr hkb_e,
            by simp [canonicalEmb, hkb7]⟩
        have hun_sub : O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2)) ∪ {B.qPt k_bad} ⊆
            embedVOf (canonicalEmb B acc'.flatRun d2) (acc'.neighbors w) :=
          Finset.union_subset hO_nb (Finset.singleton_subset_iff.mpr hq_in_nb)
        have hcap := lat_ext_cap_6_sub_occ_extra M.hX heL cw hO_sub hO_ne hO_mem hdb_dir hdb_not (qPt_mem B.A hkb7) hkb_lt
        have hc := (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hun_sub)).trans hcap
        rw [hO_card] at hc
        exact hc.trans (by dsimp only [occDirs]; omega)
    · simp only [hlat, Bool.false_eq_true, ↓reduceIte]
      -- Case 2: `isT w`
      by_cases hT : isT w = true
      · simp only [hT, ↓reduceIte]
        refine ⟨postMerge_minExt Pacc w (6 - occDirs.length -
            ((acc.neighbors w).filter (fun u => isRS u && (acc.getCoord u).isNone)).length) ?_, hfr_a, rfl⟩
        intro _ x hwx
        cases w with
        | t i =>
          classical
          obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.t i) cw hwm rfl
          rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
          rcases hok with ⟨htd, hLi, hiR, rfl⟩
          have htd_b : isTDef B.hOpt i = true := geoInv_h_eq G ▸ htd
          simp only [canonicalEmb, htd_b, ↓reduceIte] at hwx
          have hx_eq : x = B.tPt i := (Option.some.inj hwx).symm
          subst hx_eq
          simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd
          have hi1 := htd.1.1; have hi4 := htd.1.2
          -- 1. Decompose the 6 Eisenstein directions around `cw = (i - L, 2)`:
          set dBL : Int × Int := (0, -1)
          set dBR : Int × Int := (1, -1)
          set dL  : Int × Int := (-1, 0)
          set dR  : Int × Int := (1, 0)
          set dTL : Int × Int := (-1, 1)
          set dTR : Int × Int := (0, 1)
          have hocc_eq : occDirs.length =
              (if (acc.getAtCoord ((i : Int) - (L : Int), 1)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) + 1, 1)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 2)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) + 1, 2)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 3)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int), 3)).isSome then 1 else 0) := by
            have h1 : ((i : Int) - (L : Int) + 1, (2 : Int) + 0) = ((i : Int) - (L : Int) + 1, 2) := Prod.ext (by omega) (by omega)
            have h2 : ((i : Int) - (L : Int) + 0, (2 : Int) + 1) = ((i : Int) - (L : Int), 3) := Prod.ext (by omega) (by omega)
            have h3 : ((i : Int) - (L : Int) + -1, (2 : Int) + 1) = ((i : Int) - (L : Int) - 1, 3) := Prod.ext (by omega) (by omega)
            have h4 : ((i : Int) - (L : Int) + -1, (2 : Int) + 0) = ((i : Int) - (L : Int) - 1, 2) := Prod.ext (by omega) (by omega)
            have h5 : ((i : Int) - (L : Int) + 0, (2 : Int) + -1) = ((i : Int) - (L : Int), 1) := Prod.ext (by omega) (by omega)
            have h6 : ((i : Int) - (L : Int) + 1, (2 : Int) + -1) = ((i : Int) - (L : Int) + 1, 1) := Prod.ext (by omega) (by omega)
            have hstep : ∀ (p : Int × Int → Bool) (x : Int × Int) (l : List (Int × Int)),
                (List.filter p (x :: l)).length = (if p x = true then 1 else 0) + (List.filter p l).length := by
              intro p x l; rw [List.filter_cons]; cases p x
              · simp
              · simp; omega
            dsimp only [occDirs, eisDirs]
            simp only [hstep, List.filter_nil, List.length_nil, h1, h2, h3, h4, h5, h6]
            omega
          -- Bottom two (`q_i`, `q_{i+1}`) are ALWAYS occupied!
          have hq0_occ : (acc.getAtCoord ((i : Int) - (L : Int), 1)).isSome = true := by
            have hqc := (G.hstruct.flat_v2c_present L R hfr_a).2.1 i hLi (by omega)
            rw [(getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd (.q i) _).mp hqc]; rfl
          have hq1_occ : (acc.getAtCoord ((i : Int) - (L : Int) + 1, 1)).isSome = true := by
            have hqc := (G.hstruct.flat_v2c_present L R hfr_a).2.1 (i + 1) (by omega) (by omega)
            have hca : ((i + 1 : Nat) : Int) - (L : Int) = (i : Int) - (L : Int) + 1 := by omega
            rw [hca] at hqc
            rw [(getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd (.q (i + 1)) _).mp hqc]; rfl
          -- 2. Classify `symFlanks ⊆ {.r i, .s (i + 1)}`
          set symF := (acc.neighbors (.t i)).filter (fun u => isRS u && (acc.getCoord u).isNone)
          have hsym_sub : ∀ u ∈ symF, u = .r i ∨ u = .s (i + 1) := by
            intro u hu
            have hm := List.mem_filter.mp hu
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
            have he := (mem_neighbors_iff acc (.t i) u).mp hm.1
            rw [hasEdge_symm] at he
            rcases G.hstruct.rs_t_edge_ok u i he hm.2.1 hm.2.2 with h1 | h2 | ⟨rfl, rfl⟩
            · exact Or.inl h1
            · exact Or.inr h2
            · exfalso
              have hx1_hv : acc.hasVert (.d2 1) = true := by
                obtain ⟨e, he_m, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := (hasEdge_iff acc (.d2 1) (.t 1)).mp he
                · exact h1 ▸ (G.hstruct.edges_sub e he_m).1
                · exact h2 ▸ (G.hstruct.edges_sub e he_m).2
              have hx1_f : acc.hasX1 = true := G.hstruct.valid_vid (.d2 1) hx1_hv
              have hrne : acc.rigidSub ≠ .none := by
                have hrm := (G.hstruct.d2_flags_ok.2.2.1 hx1_f).2; intro h; rw [h] at hrm; simp at hrm
              obtain ⟨R', _, _, hfr3⟩ := G.hstruct.d2_flags_ok.2.2.2.2 hrne
              rw [hfr_a] at hfr3; rcases Prod.mk.inj (Option.some.inj hfr3) with ⟨rfl, rfl⟩; omega
          have hsym_len : symF.length ≤ (if .r i ∈ symF then 1 else 0) + (if .s (i + 1) ∈ symF then 1 else 0) := by
            classical
            have hnd : symF.Nodup := (neighbors_nodup acc (.t i)).filter _
            have hsub : symF.toFinset ⊆ (if .r i ∈ symF then ({.r i} : Finset VId) else ∅) ∪ (if .s (i + 1) ∈ symF then ({.s (i + 1)} : Finset VId) else ∅) := by
              intro u hu; have hu' := List.mem_toFinset.mp hu
              rcases hsym_sub u hu' with rfl | rfl
              · apply Finset.mem_union_left; simp [hu']
              · apply Finset.mem_union_right; simp [hu']
            have hc := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd] at hc
            have h1 := Finset.card_union_le (if .r i ∈ symF then ({.r i} : Finset VId) else ∅)
              (if .s (i + 1) ∈ symF then ({.s (i + 1)} : Finset VId) else ∅)
            have h2 : (if .r i ∈ symF then ({.r i} : Finset VId) else ∅).card = if .r i ∈ symF then 1 else 0 := by
              split_ifs <;> simp
            have h3 : (if .s (i + 1) ∈ symF then ({.s (i + 1)} : Finset VId) else ∅).card = if .s (i + 1) ∈ symF then 1 else 0 := by
              split_ifs <;> simp
            omega
          -- 3. Left exclusion: cannot have BOTH `(i - L - 1, 2)` occupied AND `.r i ∈ symF`!
          have hleft_excl : ¬((acc.getAtCoord ((i : Int) - (L : Int) - 1, 2)).isSome = true ∧ .r i ∈ symF) := by
            rintro ⟨hoccL, hr_sf⟩
            have hr_nb := (List.mem_filter.mp hr_sf).1
            have hr_none : acc.getCoord (.r i) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hr_sf).2).2
            have hr_hv : acc.hasVert (.r i) = true := by
              obtain ⟨e, he_m, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (hasEdge_iff acc (.t i) (.r i)).mp ((mem_neighbors_iff _ _ _).mp hr_nb)
              · exact h2 ▸ (G.hstruct.edges_sub e he_m).2
              · exact h1 ▸ (G.hstruct.edges_sub e he_m).1
            have hvr := G.hstruct.valid_vid (.r i) hr_hv
            cases hga : acc.getAtCoord ((i : Int) - (L : Int) - 1, 2) with
            | none => rw [hga] at hoccL; simp at hoccL
            | some w0 =>
              have hw0_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w0 _).mpr hga
              have hw0_m := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w0 _).mp hw0_c
              have hw0_v := G.hstruct.v2c_sub w0 _ hw0_m
              by_cases hiL : i = L
              · subst hiL
                simp only [sub_self, zero_sub] at hw0_m hw0_c hga
                by_cases hwl : isLat w0 = true
                · cases w0 with
                  | lat r' s' =>
                    have := G.hstruct.v2c_lat_self r' s' (-1, 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                    have hna := (Pacc.hno_alias i R hfr_a).1 hi1 (by omega) hvr.2.2 hw0_v
                    have hrn : rName acc.h i = .r i := by
                      dsimp only [rName]; rcases hvr.2.2 with rfl | hbrk
                      · simp
                      · by_cases h1 : i = 1; subst h1; simp; simp [h1, hbrk]
                    rw [hrn, hr_hv] at hna; cases hna
                  | _ => simp [isLat] at hwl
                · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                  obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 (-1, 2) hw0_m hbf
                  rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                  cases w0 with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, hLk, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s h0 => rcases hok with ⟨_, _, hRh0, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | r h1 =>
                    rcases hok with ⟨_, _, hih1, _, _⟩
                    subst hih1; rw [hr_none] at hw0_c; cases hw0_c
                  | _ => exact hok.elim
              · -- `L < i`: either `i = 1` (`L = 0`), or `acc.h = some (i - 1)` (contradicting `tau1 i = 0`!)
                rcases hvr.2.2 with rfl | hbrk
                · have hL0 : L = 0 := by omega
                  subst hL0
                  simp only [Int.ofNat_zero, sub_zero] at hw0_m hw0_c hga
                  have h1m1 : ((1 : Nat) : Int) - 1 = 0 := by norm_num
                  rw [h1m1] at hw0_m hw0_c hga
                  by_cases hwl : isLat w0 = true
                  · cases w0 with
                    | lat r' s' =>
                      have := G.hstruct.v2c_lat_self r' s' (0, 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                      have hna := (Pacc.hno_alias 0 R hfr_a).2.1 rfl hw0_v
                      rw [hr_hv] at hna; cases hna
                    | _ => simp [isLat] at hwl
                  · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                    obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 (0, 2) hw0_m hbf
                    rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                    cases w0 with
                    | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | t k => rcases hok with ⟨htdk, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htdk; omega
                    | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | _ => exact hok.elim
                · have hrange : 1 ≤ i - 1 ∧ i - 1 ≤ 4 := by
                    have hh := G.hspec.1.symm.trans hbrk
                    cases b <;> simp [bucketSpec] at hh <;> omega
                  have hτi : B.tau1 i = 0 := hfr.2.2 i (by omega) (by omega)
                  have hpos := (B.break_turn_sum (i := i - 1) hrange.1 hrange.2 ((geoInv_h_eq G).symm.trans hbrk)).2
                  rw [show i - 1 + 1 = i by omega] at hpos; linarith
          -- 4. Right exclusion: cannot have BOTH `(i - L + 1, 2)` occupied AND `.s (i + 1) ∈ symF`!
          have hright_excl : ¬((acc.getAtCoord ((i : Int) - (L : Int) + 1, 2)).isSome = true ∧ .s (i + 1) ∈ symF) := by
            rintro ⟨hoccR, hs_sf⟩
            have hs_nb := (List.mem_filter.mp hs_sf).1
            have hs_none : acc.getCoord (.s (i + 1)) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hs_sf).2).2
            have hs_hv : acc.hasVert (.s (i + 1)) = true := by
              obtain ⟨e, he_m, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (hasEdge_iff acc (.t i) (.s (i + 1))).mp ((mem_neighbors_iff _ _ _).mp hs_nb)
              · exact h2 ▸ (G.hstruct.edges_sub e he_m).2
              · exact h1 ▸ (G.hstruct.edges_sub e he_m).1
            have hvs := G.hstruct.valid_vid (.s (i + 1)) hs_hv
            cases hga : acc.getAtCoord ((i : Int) - (L : Int) + 1, 2) with
            | none => rw [hga] at hoccR; simp at hoccR
            | some w0 =>
              have hw0_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w0 _).mpr hga
              have hw0_m := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w0 _).mp hw0_c
              have hw0_v := G.hstruct.v2c_sub w0 _ hw0_m
              by_cases hi1R : i + 1 = R
              · have hc_eq : ((i : Int) - (L : Int) + 1, (2 : Int)) = ((R : Int) - (L : Int), 2) := Prod.ext (by omega) rfl
                rw [hc_eq] at hw0_m hw0_c hga
                have hntR : isTDef acc.h R = false := by
                  rcases hvs.2.2 with h5 | hbrk
                  · rw [show R = 5 by omega]; simp [isTDef]
                  · simp only [isTDef, Bool.and_eq_false_iff, bne_eq_false_iff_eq]; right; rw [← hi1R]; exact hbrk
                by_cases hwl : isLat w0 = true
                · cases w0 with
                  | lat r' s' =>
                    have := G.hstruct.v2c_lat_self r' s' ((R : Int) - (L : Int), 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                    have hna := (Pacc.hno_alias L R hfr_a).2.2.1 (by omega) (by omega) hntR hw0_v
                    have hsn : sName acc.h R = .s R := by
                      dsimp only [sName]; rcases hvs.2.2 with h5 | hbrk
                      · rw [show R = 5 by omega]; simp
                      · by_cases h5' : R = 5; subst h5'; simp; simp [← hi1R, hbrk]
                    rw [hsn, ← hi1R, hs_hv] at hna; cases hna
                  | _ => simp [isLat] at hwl
                · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                  obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 ((R : Int) - (L : Int), 2) hw0_m hbf
                  rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                  cases w0 with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, _, hkR, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s h0 =>
                    rcases hok with ⟨_, _, hRh0, _, _⟩
                    have hEq : h0 = i + 1 := by omega
                    subst hEq; rw [hs_none] at hw0_c; cases hw0_c
                  | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | _ => exact hok.elim
              · rcases hvs.2.2 with h5 | hbrk
                · have hi4' : i = 4 := by omega
                  subst hi4'
                  have hc_eq : (((4 : Nat) : Int) - (L : Int) + 1, (2 : Int)) = (5 - (L : Int), 2) := Prod.ext (by omega) rfl
                  rw [hc_eq] at hw0_m hw0_c hga
                  by_cases hwl : isLat w0 = true
                  · cases w0 with
                    | lat r' s' =>
                      have := G.hstruct.v2c_lat_self r' s' (5 - (L : Int), 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                      have hna := (Pacc.hno_alias L R hfr_a).2.2.2 (by omega) (by omega) hw0_v
                      rw [hs_hv] at hna; cases hna
                    | _ => simp [isLat] at hwl
                  · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                    obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 (5 - (L : Int), 2) hw0_m hbf
                    rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                    cases w0 with
                    | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | t k => rcases hok with ⟨htdk, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htdk; omega
                    | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | _ => exact hok.elim
                · have hrange : 1 ≤ i + 1 ∧ i + 1 ≤ 4 := by
                    have hh := G.hspec.1.symm.trans hbrk
                    cases b <;> simp [bucketSpec] at hh <;> omega
                  have hτ : B.tau1 (i + 2) = 0 := hfr.2.2 (i + 2) (by omega) (by omega)
                  have hpos := (B.break_turn_sum (i := i + 1) hrange.1 hrange.2 ((geoInv_h_eq G).symm.trans hbrk)).2
                  linarith
          -- 5. Combine top neighbors `T ⊆ {topR, topL}` with `flat_t_ext_cap_two_sub_top`!
          set topR := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 3)
          set topL := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int) - 1, 3)
          set T : Finset Plane :=
            (if (acc.getAtCoord ((i : Int) - (L : Int), 3)).isSome then {topR} else ∅) ∪
            (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 3)).isSome then {topL} else ∅)
          have htop_ne : topR ≠ topL := fun h => by have := congrArg Prod.fst (latPt_inj heL h); omega
          have hT_card : T.card =
              (if (acc.getAtCoord ((i : Int) - (L : Int), 3)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 3)).isSome then 1 else 0) := by
            dsimp only [T]
            split_ifs <;> simp [htop_ne]
          have hT_sub : T ⊆ {topR, topL} := by
            intro y hy; dsimp only [T] at hy; rcases Finset.mem_union.mp hy with h | h <;>
              (split_ifs at h <;> simp_all)
          have hT_mem : T ⊆ M.X := by
            intro y hy; dsimp only [T] at hy
            rcases Finset.mem_union.mp hy with h | h
            · split_ifs at h with hTR
              · rw [Finset.mem_singleton] at h; subst h
                cases hga : acc.getAtCoord ((i : Int) - (L : Int), 3) with
                | none => rw [hga] at hTR; simp at hTR
                | some u =>
                  have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                  obtain ⟨L'', R'', hfr'', _, hu_v, hu_lat⟩ := geoInv_coord_emb G huc
                  rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  obtain ⟨p, hpX, hpe⟩ := G.verts_mem u hu_v; rw [hu_lat] at hpe; dsimp only [topR]; exact Option.some.inj hpe ▸ hpX
              · simp at h
            · split_ifs at h with hTL
              · rw [Finset.mem_singleton] at h; subst h
                cases hga : acc.getAtCoord ((i : Int) - (L : Int) - 1, 3) with
                | none => rw [hga] at hTL; simp at hTL
                | some u =>
                  have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                  obtain ⟨L'', R'', hfr'', _, hu_v, hu_lat⟩ := geoInv_coord_emb G huc
                  rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  obtain ⟨p, hpX, hpe⟩ := G.verts_mem u hu_v; rw [hu_lat] at hpe; dsimp only [topL]; exact Option.some.inj hpe ▸ hpX
              · simp at h
          have ht_nbs := G.hess.t_nbs i (by simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq]; exact htd)
          have hsub_ext : unitNbs M.X (B.tPt i) \ embedVOf (canonicalEmb B acc.flatRun d2) (acc.neighbors (.t i)) ⊆
              unitNbs M.X (B.tPt i) \ ({B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} ∪ T) := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, fun hmem => hy.2 ?_⟩
            rcases Finset.mem_union.mp hmem with hbase | htop
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
              rcases hbase with rfl | rfl | rfl | rfl
              · exact (mem_embedVOf _ _ _).mpr ⟨.q i, (mem_neighbors_iff _ _ _).mpr ht_nbs.1, by simp [canonicalEmb, show i ≤ 7 by omega]⟩
              · exact (mem_embedVOf _ _ _).mpr ⟨.q (i + 1), (mem_neighbors_iff _ _ _).mpr ht_nbs.2.1, by simp [canonicalEmb, show i + 1 ≤ 7 by omega]⟩
              · obtain ⟨wr, hwr1, hwr2⟩ := ht_nbs.2.2.1 (Finset.mem_filter.mp hy.1).2
                exact (mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩
              · obtain ⟨ws, hws1, hws2⟩ := ht_nbs.2.2.2 (Finset.mem_filter.mp hy.1).2
                exact (mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩
            · dsimp only [T] at htop
              rcases Finset.mem_union.mp htop with h | h
              · split_ifs at h with hTR
                · rw [Finset.mem_singleton] at h; subst h
                  cases hga : acc.getAtCoord ((i : Int) - (L : Int), 3) with
                  | none => rw [hga] at hTR; simp at hTR
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                    obtain ⟨L'', R'', hfr'', _, _, hu_lat⟩ := geoInv_coord_emb G huc
                    rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    have hedge := Pacc.hlattice_nb (.t i) ((i : Int) - (L : Int), 2) u ((i : Int) - (L : Int), 3) hw_c huc (by dsimp only [eisNorm2]; ring)
                    exact (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr hedge, hu_lat⟩
                · simp at h
              · split_ifs at h with hTL
                · rw [Finset.mem_singleton] at h; subst h
                  cases hga : acc.getAtCoord ((i : Int) - (L : Int) - 1, 3) with
                  | none => rw [hga] at hTL; simp at hTL
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                    obtain ⟨L'', R'', hfr'', _, _, hu_lat⟩ := geoInv_coord_emb G huc
                    rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    have hedge := Pacc.hlattice_nb (.t i) ((i : Int) - (L : Int), 2) u ((i : Int) - (L : Int) - 1, 3) hw_c huc (by dsimp only [eisNorm2]; ring)
                    exact (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr hedge, hu_lat⟩
                · simp at h
          have hcap := (Finset.card_le_card hsub_ext).trans (flat_t_ext_cap_two_sub_top B hfr hi1 hi4 hLi hiR hT_sub hT_mem)
          rw [hocc_eq, hq0_occ, hq1_occ]
          simp only [↓reduceIte]
          have hl_sum : (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 2)).isSome = true then 1 else 0) +
              (if .r i ∈ symF then 1 else 0) ≤ 1 := by
            classical
            split_ifs with h1 h2; exact (hleft_excl ⟨h1, h2⟩).elim; omega; omega; omega
          have hr_sum : (if (acc.getAtCoord ((i : Int) - (L : Int) + 1, 2)).isSome = true then 1 else 0) +
              (if .s (i + 1) ∈ symF then 1 else 0) ≤ 1 := by
            classical
            split_ifs with h1 h2; exact (hright_excl ⟨h1, h2⟩).elim; omega; omega; omega
          classical
          omega
        | _ => simp [isT] at hT
      · simp only [hT, Bool.false_eq_true, ↓reduceIte]
        -- Case 3: `w == VId.q 6`
        by_cases hq6 : (w == VId.q 6) = true
        · rw [ite_eq_left hq6]
          have hw6 : w = .q 6 := (vid_beq_iff w (.q 6)).mp hq6
          subst hw6
          refine ⟨postMerge_minExt Pacc (.q 6) (2 - ((acc.neighbors (.q 6)).filter (fun u => !isPQ u)).length) ?_, hfr_a, rfl⟩
          intro _ x hwx
          simp only [canonicalEmb, show (6 : Nat) ≤ 7 by omega, ↓reduceIte] at hwx
          have hx_eq : x = B.qPt 6 := (Option.some.inj hwx).symm
          subst hx_eq
          obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.q 6) cw hwm rfl
          rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
          rcases hok with ⟨hL6, h6R, _⟩
          set outL := (acc.neighbors (.q 6)).filter (fun u => !isPQ u)
          set S : Finset Plane := embedVOf (canonicalEmb B acc.flatRun d2) outL
          have hout_v : ∀ u ∈ outL, acc.hasVert u = true := by
            intro u hu
            have he := (mem_neighbors_iff acc (.q 6) u).mp (List.mem_filter.mp hu).1
            obtain ⟨e, he_m, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (hasEdge_iff acc (.q 6) u).mp he
            · exact (G.hstruct.edges_sub e he_m).2
            · exact (G.hstruct.edges_sub e he_m).1
          have hS_card : S.card = outL.length :=
            card_embedVOf_eq_of_postMerge Pacc ((neighbors_nodup acc (.q 6)).filter _) hout_v
          have hS_sub : S ⊆ outNbs B.A 6 := by
            intro y hy; rw [mem_embedVOf] at hy
            obtain ⟨u, hu_m, huy⟩ := hy
            have hu_f := List.mem_filter.mp hu_m
            have hu_e := (mem_neighbors_iff acc (.q 6) u).mp hu_f.1
            have hu_npq : isPQ u = false := Bool.not_eq_true' _ |>.mp hu_f.2
            have hu_v := hout_v u hu_m
            obtain ⟨y', hy'X, hy'e⟩ := G.verts_mem u hu_v
            rw [huy] at hy'e; have hyX : y ∈ M.X := Option.some.inj hy'e ▸ hy'X
            -- Show `dist (B.qPt 6) y = 1` (NO `SpeculativeEdge` can touch `(.q 6, u)` when `L ≤ 6 ≤ R`!)
            have hd1 : dist (B.qPt 6) y = 1 := by
              rcases G.edge_spec (.q 6) u hu_e with ⟨a, c, ha, hc, hd⟩ | hsp
              · simp only [canonicalEmb, show (6 : Nat) ≤ 7 by omega, ↓reduceIte] at ha
                rw [huy] at hc; rw [Option.some.inj ha, Option.some.inj hc]; exact hd
              · exfalso
                have hno_sp : ∀ (a c : VId), a = .q 6 → ¬(
                    (a = .p (-1) ∧ c = .q 0) ∨
                    (∃ i, c = .t i ∧ isTDef acc.h i = true ∧
                      (canonicalEmb B acc.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B acc.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                    (∃ L' R' cw' k, acc.flatRun = some (L', R') ∧ isLat a = true ∧ acc.getCoord a = some cw' ∧ c = .q k ∧
                      ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw' (-1, 1) = 1) ∨
                       (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw' ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                    (a = .d2 1 ∧ c = .t 1) ∨ (a = .d2 3 ∧ c = .lat (-1) 3)) := by
                  rintro a c rfl (⟨h, _⟩ | ⟨i, _, htd, hemb⟩ | ⟨_, _, _, _, _, hl, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                  · cases h
                  · simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd
                    simp only [canonicalEmb, show (6 : Nat) ≤ 7 by omega, ↓reduceIte] at hemb
                    rcases hemb with h | h
                    · exact (rPt_ne_all_pq B htd.1.1 (by omega)).2 6 (by omega) (Option.some.inj h).symm
                    · exact (sPt_ne_all_pq B (by omega) (by omega)).2 6 (by omega) (Option.some.inj h).symm
                  · simp [isLat] at hl
                  · cases h
                  · cases h
                rcases hsp with h1 | h2
                · exact hno_sp (.q 6) u rfl h1
                · rcases h2 with ⟨_, h⟩ | ⟨_, h, _, _⟩ | ⟨L', R', _, k, hfr', _, _, hk, hcl⟩ | ⟨_, h⟩ | ⟨_, h⟩
                  · cases h
                  · cases h
                  · cases hk; rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                    rcases hcl with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
                  · cases h
                  · cases h
            -- And `y ∉ {p_6, p_7, q_5, q_7}` by `postMerge_verts_inj` + `base_present`!
            have hbp := G.hstruct.base_present
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hd1⟩, ?_, ?_, ?_, ?_⟩
            · rintro rfl; have := postMerge_verts_inj Pacc u (.p 6) (B.pPt 6) hu_v (hbp.1 6 (by omega) (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
            · rintro rfl; have := postMerge_verts_inj Pacc u (.p 7) (B.pPt 7) hu_v (hbp.1 7 (by omega) (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
            · rintro rfl; have := postMerge_verts_inj Pacc u (.q 5) (B.qPt 5) hu_v (hbp.2.1 5 (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
            · rintro rfl; have := postMerge_verts_inj Pacc u (.q 7) (B.qPt 7) hu_v (hbp.2.1 7 (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
          have hq6n := G.hess.q6_nbs
          have hsub_ext : unitNbs M.X (B.qPt 6) \ embedVOf (canonicalEmb B acc.flatRun d2) (acc.neighbors (.q 6)) ⊆
              unitNbs M.X (B.qPt 6) \ ({B.pPt 6, B.pPt 7, B.qPt 5, B.qPt 7} ∪ S) := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, fun hmem => hy.2 ?_⟩
            rcases Finset.mem_union.mp hmem with hbase | hS
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
              rcases hbase with rfl | rfl | rfl | rfl
              · exact (mem_embedVOf _ _ _).mpr ⟨.p 6, (mem_neighbors_iff _ _ _).mpr hq6n.1, by simp [canonicalEmb]⟩
              · exact (mem_embedVOf _ _ _).mpr ⟨.p 7, (mem_neighbors_iff _ _ _).mpr hq6n.2.1, by simp [canonicalEmb]⟩
              · by_cases hz6 : z0 acc.z 6 = true
                · exact (mem_embedVOf _ _ _).mpr ⟨.q 5, (mem_neighbors_iff _ _ _).mpr (hq6n.2.2.1 hz6), by simp [canonicalEmb]⟩
                · exfalso
                  have hz6f : z0 B.zMask 6 = false := by
                    rw [← G.hspec.2.1]; cases h : z0 acc.z 6; rfl; exact (hz6 h).elim
                  have hsep := B.baseSepPQT_sound (u := .q 5) (v := .q 6) (x := B.qPt 5) (y := B.qPt 6)
                    (by simp [StripState.baseSepPQT, hz6f])
                    (by simp [StripBreakData.baseEmb]) (by simp [StripBreakData.baseEmb])
                  have := (Finset.mem_filter.mp hy.1).2; rw [dist_comm] at this; linarith
              · by_cases hz7 : z0 acc.z 7 = true
                · exact (mem_embedVOf _ _ _).mpr ⟨.q 7, (mem_neighbors_iff _ _ _).mpr (hq6n.2.2.2 hz7), by simp [canonicalEmb]⟩
                · exfalso
                  have hz7f : z0 B.zMask 7 = false := by
                    rw [← G.hspec.2.1]; cases h : z0 acc.z 7; rfl; exact (hz7 h).elim
                  have hsep := B.baseSepPQT_sound (u := .q 6) (v := .q 7) (x := B.qPt 6) (y := B.qPt 7)
                    (by simp [StripState.baseSepPQT, hz7f])
                    (by simp [StripBreakData.baseEmb]) (by simp [StripBreakData.baseEmb])
                  have := (Finset.mem_filter.mp hy.1).2; linarith
            · rw [mem_embedVOf] at hS ⊢
              obtain ⟨u, hu_m, huy⟩ := hS
              exact ⟨u, (List.mem_filter.mp hu_m).1, huy⟩
          have hc := (Finset.card_le_card hsub_ext).trans (ext_q6_le_two_sub B hS_sub)
          rwa [hS_card] at hc
        · rw [ite_eq_right hq6]; exact ⟨Pacc, hfr_a, rfl⟩
  -- Induct over `ps ⊆ s.v2c`!
  have hfold : ∀ (ps : List (VId × (Int × Int))) (acc : StripState),
      PostMergeInv B b d2 acc → acc.flatRun = some (L, R) → acc.v2c = s.v2c → (∀ p ∈ ps, p ∈ s.v2c) →
      let r := ps.foldl (refreshV2cStep L R) acc
      PostMergeInv B b d2 r ∧ r.flatRun = some (L, R) ∧ r.v2c = s.v2c := by
    intro ps; induction ps with
    | nil => intro acc Pa hfr hv2c _; exact ⟨Pa, hfr, hv2c⟩
    | cons p rest ih =>
      rcases p with ⟨w, cw⟩
      intro acc Pa hfr hv2c hsub
      simp only [List.foldl_cons]
      obtain ⟨Pa1, hfr1, hv2c1⟩ := hstep acc w cw Pa hfr (hv2c ▸ hsub (w, cw) (List.mem_cons_self ..))
      exact ih (refreshV2cStep L R acc (w, cw)) Pa1 hfr1 (hv2c1.trans hv2c) (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
  exact hfold s.v2c s Ps hfr_eq rfl (fun _ h => h)

/-- Helper: `refreshAll` Stage 2c (pinned-break cleanup & Lemma D1) preserves `PostMergeInv`. -/
private lemma refreshAll_stage2c {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {s : StripState} {L R : Nat}
    (Ps : PostMergeInv B b d2 s) (hfr_eq : s.flatRun = some (L, R)) :
    let Li : Int := Int.ofNat L
    let Ri : Int := Int.ofNat R
    let sEnd :=
      match s.h, s.srAdj with
      | some h0, some sr =>
        if h0 == 2 || h0 == 3 then
          let s1 :=
            if L == h0 + 1 then
              match s.getAtCoord (-1, 2) with
              | none => s
              | some w =>
                let s' := s.removeEdge w (VId.q h0)
                let extraK := ((s'.neighbors w).filter (fun u =>
                  u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
                let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
                let srC := if s'.hasEdge w (VId.s h0) then 1 else 0
                s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
            else s
          let s2 :=
            if R == h0 then
              match s1.getAtCoord (Ri - Li, 2) with
              | none => s1
              | some w =>
                let s' := s1.removeEdge w (VId.q (h0 + 1))
                let extraK := ((s'.neighbors w).filter (fun u =>
                  u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
                let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
                let srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
                s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
            else s1
          if h0 == 3 && sr && s2.eL == some true && s2.eR == some true && R == 3 &&
             (s2.getAtCoord (3 - Li, 3)).isSome && s2.hasVert (VId.r 4) then
            s2.minExt (VId.r 4) 1
          else s2
        else s
      | _, _ => s
    PostMergeInv B b d2 sEnd := by
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
  have hfr := Ps.hgeo.hfr L R hfr_eq
  have hLR := hfr.1; have hR7 := hfr.2.1
  cases hh0 : s.h with
  | none => exact Ps
  | some h0 =>
    cases hsr : s.srAdj with
    | none => exact Ps
    | some sr =>
      dsimp only
      by_cases h23 : (h0 == 2 || h0 == 3) = true
      · rw [ite_eq_left h23]
        have h23' : h0 = 2 ∨ h0 = 3 := by simpa [Bool.or_eq_true, beq_iff_eq] using h23
        have hbrk : B.hOpt = some h0 := (geoInv_h_eq Ps.hgeo).symm.trans hh0
        -- Step 1 (`L == h0 + 1`): clean `(w, q h0)` and tighten `ext w`
        let s1 :=
          if L == h0 + 1 then
            match s.getAtCoord (-1, 2) with
            | none => s
            | some w =>
              let s' := s.removeEdge w (VId.q h0)
              let extraK := ((s'.neighbors w).filter (fun u =>
                u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
              let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
              let srC := if s'.hasEdge w (VId.s h0) then 1 else 0
              s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
          else s
        have hs1 : PostMergeInv B b d2 s1 ∧ s1.flatRun = some (L, R) ∧ s1.h = some h0 ∧
            s1.srAdj = some sr ∧ s1.eL = s.eL ∧ s1.eR = s.eR := by
          dsimp only [s1]
          by_cases hL : (L == h0 + 1) = true
          · rw [ite_eq_left hL]
            have hLeq : L = h0 + 1 := beq_iff_eq.mp hL
            cases hga : s.getAtCoord (-1, 2) with
            | none => exact ⟨Ps, hfr_eq, hh0, hsr, rfl, rfl⟩
            | some w =>
              dsimp only
              have hw_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd w (-1, 2)).mpr hga
              have hw_m := (getCoord_eq_some_iff Ps.hgeo.hstruct.v2c_nodup_fst w (-1, 2)).mp hw_c
              have hw_v := Ps.hgeo.hstruct.v2c_sub w (-1, 2) hw_m
              obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb Ps.hgeo hw_c
              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hw_mem_X : latPt (B.pPt (L : Int)) (B.eVec L) (-1, 2) ∈ M.X := by
                obtain ⟨x, hxX, hxe⟩ := Ps.hgeo.verts_mem w hw_v; rw [hw_lat] at hxe; exact Option.some.inj hxe ▸ hxX
              have hw_r : latPt (B.pPt (L : Int)) (B.eVec L) (-1, 2) = B.rPt (h0 + 1) := by
                rw [hLeq]; exact latPt_m1_2_eq_rPt B (by omega) (by omega) (hLeq ▸ hw_mem_X)
              have hw_emb_r : canonicalEmb B s.flatRun d2 w = some (B.rPt (h0 + 1)) := by rw [hw_lat, hw_r]
              have hw_kind : w = .lat (-1) 2 ∨ w = .r (h0 + 1) := by
                by_cases hl : isLat w = true
                · cases w with
                  | lat r' s' => have := Ps.hgeo.hstruct.v2c_lat_self r' s' (-1, 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact Or.inl rfl
                  | _ => simp [isLat] at hl
                · have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps.hgeo.hstruct.v2c_base w (-1, 2) hw_m hbf
                  rw [hfr_eq] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  cases w with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, hLk, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s k => rcases hok with ⟨_, _, hRk, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | r k => rcases hok with ⟨_, _, hLk, _, _⟩; right; rw [← hLk, hLeq]
                  | _ => exact hok.elim
              have hqh0_none : s.getCoord (.q h0) = none := by
                cases hgc : s.getCoord (.q h0) with
                | none => rfl
                | some c =>
                  exfalso; have hm := (getCoord_eq_some_iff Ps.hgeo.hstruct.v2c_nodup_fst (.q h0) c).mp hgc
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps.hgeo.hstruct.v2c_base (.q h0) c hm rfl
                  rw [hfr_eq] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩; omega
              have hpin_sep : 1 < dist (B.rPt (h0 + 1)) (B.qPt h0) := by
                rw [← hw_r, hLeq]; exact pinL_sep_q B (by omega) (by omega) hbrk
              set s' := s.removeEdge w (.q h0)
              have hfr_s' : s'.flatRun = some (L, R) := hfr_eq
              have hh_s' : s'.h = some h0 := hh0
              have hw_c' : s'.getCoord w = some (-1, 2) := hw_c
              have hw_emb' : canonicalEmb B s'.flatRun d2 w = some (B.rPt (h0 + 1)) := hw_emb_r
              have Ps' : PostMergeInv B b d2 s' := postMerge_removeEdge_nonunit_q Ps (by omega : h0 ≤ 7)
                (fun x hx => by rw [hw_emb_r] at hx; rw [← Option.some.inj hx]; exact ne_of_gt hpin_sep)
                hqh0_none
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (by rw [hw_emb_r]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.rPt_mem_outNbs (by omega) (by omega)) (this.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (by rw [hw_emb_r]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) (this.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (fun h0' hh0' _ => by
                  rw [hh0] at hh0'; cases Option.some.inj hh0'
                  refine ⟨fun heq => by
                      rw [hw_emb_r] at heq; exfalso
                      have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                        (B.sPt_mem_outNbs (by omega) (by omega)) ((Option.some.inj heq).symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                      exact ho.2 hbrk,
                    fun _ => by omega⟩)
              -- Now verify `ext w ≤ min (6 - nOcc - srC) (2 - extraK)` on `s'`!
              set extraL := (s'.neighbors w).filter (fun u => u != .q (h0 + 1) && u != .t (h0 + 1) && u != .s h0)
              set occL := eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)
              set srC := if s'.hasEdge w (.s h0) then 1 else 0
              refine ⟨postMerge_setExt Ps' w (min (6 - occL.length - srC) (2 - extraL.length)) ?_, hfr_eq, hh0, hsr, rfl, rfl⟩
              intro _ x hwx
              rw [hw_emb'] at hwx; have hx_eq : x = B.rPt (h0 + 1) := (Option.some.inj hwx).symm; subst hx_eq
              apply le_min
              · -- Half 1: `≤ 6 - occL.length - srC`
                have heL := eVec_unit B.A (by omega : L ≤ 7)
                set O := occL.toFinset
                set Opts := O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (-1 + d.1, 2 + d.2))
                have hOpts_card : Opts.card = occL.length := by
                  rw [← List.toFinset_card_of_nodup (eisDirs_nodup.filter _)]
                  refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
                  have heq := latPt_inj heL h
                  exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
                have hOpts_sub_nb : Opts ⊆ unitNbs M.X (B.rPt (h0 + 1)) ∩ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) := by
                  intro y hy; obtain ⟨⟨dr, ds⟩, hdO, rfl⟩ := Finset.mem_image.mp hy
                  have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                  dsimp only at hm
                  cases hgu : s'.getAtCoord (-1 + dr, 2 + ds) with
                  | none => rw [hgu] at hm; simp at hm
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                    obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                    rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    obtain ⟨p, hpX, hpe⟩ := Ps'.hgeo.verts_mem u huv; rw [hulat] at hpe
                    have hd1 : dist (B.rPt (h0 + 1)) (latPt (B.pPt (L : Int)) (B.eVec L) (-1 + dr, 2 + ds)) = 1 := by
                      rw [← hw_r]; exact (dist_latPt_eq_one_iff (B.pPt (L : Int)) heL (-1, 2) _).mpr (eisNorm2_add_eisDir (-1, 2) (dr, ds) hm.1)
                    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Option.some.inj hpe ▸ hpX, hd1⟩,
                      (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr
                        (Ps'.hlattice_nb w (-1, 2) u _ hw_c' huc (eisNorm2_add_eisDir (-1, 2) (dr, ds) hm.1)), hulat⟩⟩
                by_cases hsr_e : s'.hasEdge w (.s h0) = true
                · have hsrC1 : srC = 1 := ite_eq_left hsr_e
                  rw [hsrC1]
                  -- `(w, .s h0)` cannot be `SpeculativeEdge`, so `dist (B.rPt (h0 + 1)) (B.sPt h0) = 1`!
                  have hd_sr : dist (B.rPt (h0 + 1)) (B.sPt h0) = 1 := by
                    rcases Ps'.hgeo.edge_spec w (.s h0) hsr_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · rw [hw_emb'] at ha; simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)] at hc
                      rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) |
                                      (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · simp [isLat] at h
                      · cases h
                      · cases h
                  have hs_not_O : B.sPt h0 ∉ Opts := by
                    intro hmem; obtain ⟨⟨dr, ds⟩, hdO, hd_eq⟩ := Finset.mem_image.mp hmem
                    have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                    dsimp only at hm
                    cases hgu : s'.getAtCoord (-1 + dr, 2 + ds) with
                    | none => rw [hgu] at hm; simp at hm
                    | some u =>
                      have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                      obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                      rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                      have hs_hv : s'.hasVert (.s h0) = true := (Ps'.hgeo.hstruct.base_present.2.2.2.1 h0 hh_s' h23').2 L R hfr_s' hLeq
                      have hueq := postMerge_verts_inj Ps' u (.s h0) (B.sPt h0) huv hs_hv (by rw [hulat, hd_eq]) (by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega])
                      subst hueq
                      have hms := (getCoord_eq_some_iff Ps'.hgeo.hstruct.v2c_nodup_fst (.s h0) _).mp huc
                      obtain ⟨L''', R''', hfr''', _, _, hok⟩ := Ps'.hgeo.hstruct.v2c_base (.s h0) _ hms rfl
                      rw [hfr_s'] at hfr'''; rcases Prod.mk.inj (Option.some.inj hfr''') with ⟨rfl, rfl⟩
                      omega
                  have hun_sub : insert (B.sPt h0) Opts ⊆ unitNbs M.X (B.rPt (h0 + 1)) :=
                    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), hd_sr⟩,
                      hOpts_sub_nb.trans Finset.inter_subset_left⟩
                  have hun_nb : insert (B.sPt h0) Opts ⊆ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) :=
                    Finset.insert_subset_iff.mpr ⟨(mem_embedVOf _ _ _).mpr ⟨.s h0, (mem_neighbors_iff _ _ _).mpr hsr_e,
                      by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]⟩, hOpts_sub_nb.trans Finset.inter_subset_right⟩
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.rPt (h0 + 1)))) hun_nb)
                  rw [Finset.card_sdiff_of_subset hun_sub, Finset.card_insert_of_notMem hs_not_O, hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.rPt (h0 + 1))
                  omega
                · have hsrC0 : srC = 0 := ite_eq_right hsr_e
                  rw [hsrC0, Nat.sub_zero]
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.rPt (h0 + 1)))) (hOpts_sub_nb.trans Finset.inter_subset_right))
                  rw [Finset.card_sdiff_of_subset (hOpts_sub_nb.trans Finset.inter_subset_left), hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.rPt (h0 + 1))
                  omega
              · -- Half 2: `≤ 2 - extraL.length` via `lemma_3_2_rhp1_ext_le_two`!
                set E := embedVOf (canonicalEmb B s'.flatRun d2) extraL
                have hex_v : ∀ u ∈ extraL, s'.hasVert u = true := by
                  intro u hu
                  have he := (mem_neighbors_iff s' w u).mp (List.mem_filter.mp hu).1
                  obtain ⟨e, he_m, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (hasEdge_iff s' w u).mp he
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).2
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).1
                have hE_card : E.card = extraL.length :=
                  card_embedVOf_eq_of_postMerge Ps' ((neighbors_nodup s' w).filter _) hex_v
                have hE_sub : E ⊆ unitNbs M.X (B.rPt (h0 + 1)) \ {B.qPt (h0 + 1), B.tPt (h0 + 1), B.sPt h0} := by
                  intro y hy; rw [mem_embedVOf] at hy
                  obtain ⟨u, hu_m, huy⟩ := hy
                  have hu_f := List.mem_filter.mp hu_m
                  have hu_e := (mem_neighbors_iff s' w u).mp hu_f.1
                  simp only [Bool.and_eq_true, vid_bne_iff] at hu_f
                  obtain ⟨⟨hu_nq, hu_nt⟩, hu_ns⟩ := hu_f.2
                  have hu_v := hex_v u hu_m
                  obtain ⟨y', hy'X, hy'e⟩ := Ps'.hgeo.verts_mem u hu_v
                  rw [huy] at hy'e; have hyX : y ∈ M.X := Option.some.inj hy'e ▸ hy'X
                  -- `(w, u)` cannot be `SpeculativeEdge`!
                  have hd1 : dist (B.rPt (h0 + 1)) y = 1 := by
                    rcases Ps'.hgeo.edge_spec w u hu_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · change canonicalEmb B s.flatRun d2 w = some a at ha
                      rw [hw_emb_r] at ha; rw [huy] at hc; rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨i, rfl, htd, hemb⟩ | ⟨L', R', cw', k, hfr', _, hwc', rfl, hcl⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
                                      (⟨_, h⟩ | ⟨i, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rw [hw_emb'] at hemb
                        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htd
                        rcases hemb with h | h
                        · have heq := Option.some.inj h
                          have hi_ne : i ≠ h0 + 1 := fun hi => hu_nt (congrArg VId.t hi)
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 2 ≤ h0 + 1
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B htd.1.1 hlt (by omega))
                              (B.rPt_mem_outNbs htd.1.1 (by omega)) (heq ▸ B.rPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : (h0 + 1) + 2 ≤ i
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.rPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs htd.1.1 (by omega))
                            · have hi2 : i = h0 + 2 := by omega
                              subst hi2
                              have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                (B.rPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                              have := (B.nonbreak_eq_tPt (by omega) (by omega) ho.2).1
                              exact B.sPt_ne_rPt (by omega) (by omega) (this.trans ho.1.symm)
                        · have heq := Option.some.inj h
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 1 + 2 ≤ h0 + 1
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hlt (by omega))
                              (B.sPt_mem_outNbs (by omega) (by omega)) (heq ▸ B.rPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : (h0 + 1) + 2 ≤ i + 1
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.rPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.sPt_mem_outNbs (by omega) (by omega))
                            · by_cases h1 : i + 1 = h0 + 1
                              · omega
                              · by_cases h2 : i + 1 = h0
                                · have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                    (h2 ▸ B.sPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                                  exact ho.2 hbrk
                                · have h3 : i + 1 = h0 + 2 := by omega
                                  have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                    (B.rPt_mem_outNbs (by omega) (by omega)) (h3 ▸ heq.symm ▸ B.sPt_mem_outNbs (by omega) (by omega))
                                  have := (B.nonbreak_eq_tPt (by omega) (by omega) ho.2).1
                                  exact B.sPt_ne_rPt (by omega) (by omega) (this.trans ho.1.symm)
                      · rw [hfr_s'] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                        rw [hw_c'] at hwc'; cases Option.some.inj hwc'
                        rcases hcl with ⟨_, rfl, _⟩ | ⟨_, _, hnorm⟩
                        · have hrm := ((hasEdge_removeEdge s w (.q h0) w (.q (L - 1))).mp hu_e).2
                          exact hrm (Or.inl ⟨rfl, by congr 1; omega⟩)
                        · dsimp only [eisNorm2] at hnorm; nlinarith [sq_nonneg ((R : Int) - (L : Int) + 2)]
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                  have hbp := Ps'.hgeo.hstruct.base_present
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hd1⟩, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hu_nq (postMerge_verts_inj Ps' u (.q (h0 + 1)) (B.qPt (h0 + 1)) hu_v (hbp.2.1 (h0 + 1) (by omega)) huy (by simp [canonicalEmb, show h0 + 1 ≤ 7 by omega]))
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 + 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hu_nt (postMerge_verts_inj Ps' u (.t (h0 + 1)) (B.tPt (h0 + 1)) hu_v (hbp.2.2.1 (h0 + 1) htd1) huy
                      (by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]))
                  · rintro rfl
                    have hsh : s'.hasVert (.s h0) = true := (hbp.2.2.2.1 h0 hh_s' h23').2 L R hfr_s' hLeq
                    exact hu_ns (postMerge_verts_inj Ps' u (.s h0) (B.sPt h0) hu_v hsh huy (by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]))
                have hdisj_E : Disjoint (unitNbs M.X (B.rPt (h0 + 1)) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w)) E := by
                  refine Finset.disjoint_left.mpr fun y hy1 hy2 => (Finset.mem_sdiff.mp hy1).2 ?_
                  rw [mem_embedVOf] at hy2 ⊢
                  obtain ⟨u, hu_m, huy⟩ := hy2
                  exact ⟨u, (List.mem_filter.mp hu_m).1, huy⟩
                -- Also `{q_{h0+1}, t_{h0+1}, s_{h0}}` is covered in `s'.neighbors w` whenever adjacent!
                have hrem_sub : unitNbs M.X (B.rPt (h0 + 1)) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) ⊆
                    (unitNbs M.X (B.rPt (h0 + 1)) \ {B.qPt (h0 + 1), B.tPt (h0 + 1), B.sPt h0}) \ E := by
                  intro y hy; rw [Finset.mem_sdiff] at hy ⊢
                  refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, fun hyE => Finset.disjoint_left.mp hdisj_E (Finset.mem_sdiff.mpr hy) hyE⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  obtain ⟨_, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := Ps'.hgeo.hess.brk_nbs h0 hh_s' h23'
                  have hwr_eq : wr = w := postMerge_verts_inj Ps' wr w (B.rPt (h0 + 1)) hwr1 hw_v hwr2 hw_emb'
                  subst hwr_eq
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q (h0 + 1), (mem_neighbors_iff _ _ _).mpr hwr3, by simp [canonicalEmb, show h0 + 1 ≤ 7 by omega]⟩)
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 + 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t (h0 + 1), (mem_neighbors_iff _ _ _).mpr (hwr4 (Finset.mem_filter.mp hy.1).2),
                      by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]⟩)
                  · rintro rfl
                    obtain ⟨ws, hws1, hws2⟩ := hwr5 (by rw [dist_comm]; exact (Finset.mem_filter.mp hy.1).2)
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
                have hc := Finset.card_le_card hrem_sub
                rw [Finset.card_sdiff_of_subset hE_sub, hE_card] at hc
                have hle2 := lemma_3_2_rhp1_ext_le_two B h23' hbrk
                omega
          · rw [ite_eq_right hL]; exact ⟨Ps, hfr_eq, hh0, hsr, rfl, rfl⟩
        obtain ⟨Ps1, hfr1, hh1, hsr1, heL1, heR1⟩ := hs1
        -- Step 2 (`R == h0`): mirror cleanup of `(w, q (h0 + 1))` and `ext w`
        let s2 :=
          if R == h0 then
            match s1.getAtCoord (Ri - Li, 2) with
            | none => s1
            | some w =>
              let s' := s1.removeEdge w (VId.q (h0 + 1))
              let extraK := ((s'.neighbors w).filter (fun u =>
                u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
              let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
              let srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
              s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
          else s1
        have hs2 : PostMergeInv B b d2 s2 ∧ s2.flatRun = some (L, R) ∧ s2.h = some h0 ∧
            s2.srAdj = some sr ∧ s2.eL = s.eL ∧ s2.eR = s.eR := by
          dsimp only [s2]
          by_cases hR : (R == h0) = true
          · rw [ite_eq_left hR]
            have hReq : R = h0 := beq_iff_eq.mp hR
            rw [hRiLi]
            cases hga : s1.getAtCoord ((R : Int) - (L : Int), 2) with
            | none => exact ⟨Ps1, hfr1, hh1, hsr1, heL1, heR1⟩
            | some w =>
              dsimp only
              have hw_c := (getCoord_iff_getAtCoord Ps1.hgeo.hstruct.v2c_nodup_fst Ps1.hgeo.hstruct.v2c_nodup_snd w ((R : Int) - (L : Int), 2)).mpr hga
              have hw_m := (getCoord_eq_some_iff Ps1.hgeo.hstruct.v2c_nodup_fst w ((R : Int) - (L : Int), 2)).mp hw_c
              have hw_v := Ps1.hgeo.hstruct.v2c_sub w ((R : Int) - (L : Int), 2) hw_m
              obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb Ps1.hgeo hw_c
              rw [hfr1] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hw_mem_X : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) ∈ M.X := by
                obtain ⟨x, hxX, hxe⟩ := Ps1.hgeo.verts_mem w hw_v; rw [hw_lat] at hxe; exact Option.some.inj hxe ▸ hxX
              have hsh := isFlatRun_latPt_shift B (Ps1.hgeo.hfr L R hfr1) (k := R) (by omega) (le_refl R) 0 2
              have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) =
                  latPt (B.pPt (R : Int)) (B.eVec R) (0, 2) := by simpa using hsh
              have hw_s : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) = B.sPt h0 := by
                rw [hsh', hReq]; exact latPt_0_2_eq_sPt B (by omega) (by omega) (hReq ▸ hsh' ▸ hw_mem_X)
              have hw_emb_s : canonicalEmb B s1.flatRun d2 w = some (B.sPt h0) := by rw [hw_lat, hw_s]
              have hw_kind : w = .lat ((R : Int) - (L : Int)) 2 ∨ w = .s h0 := by
                by_cases hl : isLat w = true
                · cases w with
                  | lat r' s' => have := Ps1.hgeo.hstruct.v2c_lat_self r' s' ((R : Int) - (L : Int), 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact Or.inl rfl
                  | _ => simp [isLat] at hl
                · have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps1.hgeo.hstruct.v2c_base w ((R : Int) - (L : Int), 2) hw_m hbf
                  rw [hfr1] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  cases w with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, _, hkR, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s k => rcases hok with ⟨_, _, hRk, _, _⟩; right; rw [← hRk, hReq]
                  | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | _ => exact hok.elim
              have hqhp1_none : s1.getCoord (.q (h0 + 1)) = none := by
                cases hgc : s1.getCoord (.q (h0 + 1)) with
                | none => rfl
                | some c =>
                  exfalso; have hm := (getCoord_eq_some_iff Ps1.hgeo.hstruct.v2c_nodup_fst (.q (h0 + 1)) c).mp hgc
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps1.hgeo.hstruct.v2c_base (.q (h0 + 1)) c hm rfl
                  rw [hfr1] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩; omega
              have hpin_sep : 1 < dist (B.sPt h0) (B.qPt (h0 + 1)) := by
                rw [← hw_s, hReq]; exact pinR_sep_q B (by omega) (by omega) hbrk (hReq ▸ Ps1.hgeo.hfr L R hfr1)
              set s' := s1.removeEdge w (.q (h0 + 1))
              have hfr_s' : s'.flatRun = some (L, R) := hfr1
              have hh_s' : s'.h = some h0 := hh1
              have hw_c' : s'.getCoord w = some ((R : Int) - (L : Int), 2) := hw_c
              have hw_emb' : canonicalEmb B s'.flatRun d2 w = some (B.sPt h0) := hw_emb_s
              have Ps' : PostMergeInv B b d2 s' := postMerge_removeEdge_nonunit_q Ps1 (by omega : h0 + 1 ≤ 7)
                (fun x hx => by rw [hw_emb_s] at hx; rw [← Option.some.inj hx]; exact ne_of_gt hpin_sep)
                hqhp1_none
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (by rw [hw_emb_s]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) (this ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (by rw [hw_emb_s]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) (this ▸ B.sPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (fun h0' hh0' _ => by
                  rw [hh1] at hh0'; cases Option.some.inj hh0'
                  refine ⟨fun _ => by omega, fun heq => by
                    rw [hw_emb_s] at heq; exfalso
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) ((Option.some.inj heq) ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk⟩)
              set extraL := (s'.neighbors w).filter (fun u => u != .q h0 && u != .t (h0 - 1) && u != .r (h0 + 1))
              set occL := eisDirs.filter (fun (dr, ds) => (s'.getAtCoord ((R : Int) - (L : Int) + dr, 2 + ds)).isSome)
              set srC := if s'.hasEdge w (.r (h0 + 1)) then 1 else 0
              refine ⟨postMerge_setExt Ps' w (min (6 - occL.length - srC) (2 - extraL.length)) ?_, hfr1, hh1, hsr1, heL1, heR1⟩
              intro _ x hwx
              rw [hw_emb'] at hwx; have hx_eq : x = B.sPt h0 := (Option.some.inj hwx).symm; subst hx_eq
              apply le_min
              · -- Half 1: `≤ 6 - occL.length - srC`
                have heL := eVec_unit B.A (by omega : L ≤ 7)
                set O := occL.toFinset
                set Opts := O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + d.1, 2 + d.2))
                have hOpts_card : Opts.card = occL.length := by
                  rw [← List.toFinset_card_of_nodup (eisDirs_nodup.filter _)]
                  refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
                  have heq := latPt_inj heL h
                  exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
                have hOpts_sub_nb : Opts ⊆ unitNbs M.X (B.sPt h0) ∩ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) := by
                  intro y hy; obtain ⟨⟨dr, ds⟩, hdO, rfl⟩ := Finset.mem_image.mp hy
                  have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                  dsimp only at hm
                  cases hgu : s'.getAtCoord ((R : Int) - (L : Int) + dr, 2 + ds) with
                  | none => rw [hgu] at hm; simp at hm
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                    obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                    rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    obtain ⟨p, hpX, hpe⟩ := Ps'.hgeo.verts_mem u huv; rw [hulat] at hpe
                    have hd1 : dist (B.sPt h0) (latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + dr, 2 + ds)) = 1 := by
                      rw [← hw_s]; exact (dist_latPt_eq_one_iff (B.pPt (L : Int)) heL ((R : Int) - (L : Int), 2) _).mpr (eisNorm2_add_eisDir ((R : Int) - (L : Int), 2) (dr, ds) hm.1)
                    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Option.some.inj hpe ▸ hpX, hd1⟩,
                      (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr
                        (Ps'.hlattice_nb w ((R : Int) - (L : Int), 2) u _ hw_c' huc (eisNorm2_add_eisDir ((R : Int) - (L : Int), 2) (dr, ds) hm.1)), hulat⟩⟩
                by_cases hsr_e : s'.hasEdge w (.r (h0 + 1)) = true
                · have hsrC1 : srC = 1 := ite_eq_left hsr_e
                  rw [hsrC1]
                  have hd_sr : dist (B.sPt h0) (B.rPt (h0 + 1)) = 1 := by
                    rcases Ps'.hgeo.edge_spec w (.r (h0 + 1)) hsr_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · rw [hw_emb'] at ha; simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5)] at hc
                      rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) |
                                      (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · simp [isLat] at h
                      · cases h
                      · cases h
                  have hr_not_O : B.rPt (h0 + 1) ∉ Opts := by
                    intro hmem; obtain ⟨⟨dr, ds⟩, hdO, hd_eq⟩ := Finset.mem_image.mp hmem
                    have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                    dsimp only at hm
                    cases hgu : s'.getAtCoord ((R : Int) - (L : Int) + dr, 2 + ds) with
                    | none => rw [hgu] at hm; simp at hm
                    | some u =>
                      have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                      obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                      rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                      have hr_hv : s'.hasVert (.r (h0 + 1)) = true := (Ps'.hgeo.hstruct.base_present.2.2.2.1 h0 hh_s' h23').1 L R hfr_s' hReq
                      have hueq := postMerge_verts_inj Ps' u (.r (h0 + 1)) (B.rPt (h0 + 1)) huv hr_hv (by rw [hulat, hd_eq]) (by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega])
                      subst hueq
                      have hmr := (getCoord_eq_some_iff Ps'.hgeo.hstruct.v2c_nodup_fst (.r (h0 + 1)) _).mp huc
                      obtain ⟨L''', R''', hfr''', _, _, hok⟩ := Ps'.hgeo.hstruct.v2c_base (.r (h0 + 1)) _ hmr rfl
                      rw [hfr_s'] at hfr'''; rcases Prod.mk.inj (Option.some.inj hfr''') with ⟨rfl, rfl⟩
                      omega
                  have hun_sub : insert (B.rPt (h0 + 1)) Opts ⊆ unitNbs M.X (B.sPt h0) :=
                    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega), hd_sr⟩,
                      hOpts_sub_nb.trans Finset.inter_subset_left⟩
                  have hun_nb : insert (B.rPt (h0 + 1)) Opts ⊆ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) :=
                    Finset.insert_subset_iff.mpr ⟨(mem_embedVOf _ _ _).mpr ⟨.r (h0 + 1), (mem_neighbors_iff _ _ _).mpr hsr_e,
                      by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]⟩, hOpts_sub_nb.trans Finset.inter_subset_right⟩
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.sPt h0))) hun_nb)
                  rw [Finset.card_sdiff_of_subset hun_sub, Finset.card_insert_of_notMem hr_not_O, hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.sPt h0)
                  omega
                · have hsrC0 : srC = 0 := ite_eq_right hsr_e
                  rw [hsrC0, Nat.sub_zero]
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.sPt h0))) (hOpts_sub_nb.trans Finset.inter_subset_right))
                  rw [Finset.card_sdiff_of_subset (hOpts_sub_nb.trans Finset.inter_subset_left), hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.sPt h0)
                  omega
              · -- Half 2: `≤ 2 - extraL.length` via `lemma_3_2_sh_ext_le_two`!
                set E := embedVOf (canonicalEmb B s'.flatRun d2) extraL
                have hex_v : ∀ u ∈ extraL, s'.hasVert u = true := by
                  intro u hu
                  have he := (mem_neighbors_iff s' w u).mp (List.mem_filter.mp hu).1
                  obtain ⟨e, he_m, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (hasEdge_iff s' w u).mp he
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).2
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).1
                have hE_card : E.card = extraL.length :=
                  card_embedVOf_eq_of_postMerge Ps' ((neighbors_nodup s' w).filter _) hex_v
                have hE_sub : E ⊆ unitNbs M.X (B.sPt h0) \ {B.qPt h0, B.tPt (h0 - 1), B.rPt (h0 + 1)} := by
                  intro y hy; rw [mem_embedVOf] at hy
                  obtain ⟨u, hu_m, huy⟩ := hy
                  have hu_f := List.mem_filter.mp hu_m
                  have hu_e := (mem_neighbors_iff s' w u).mp hu_f.1
                  simp only [Bool.and_eq_true, vid_bne_iff] at hu_f
                  obtain ⟨⟨hu_nq, hu_nt⟩, hu_nr⟩ := hu_f.2
                  have hu_v := hex_v u hu_m
                  obtain ⟨y', hy'X, hy'e⟩ := Ps'.hgeo.verts_mem u hu_v
                  rw [huy] at hy'e; have hyX : y ∈ M.X := Option.some.inj hy'e ▸ hy'X
                  have hd1 : dist (B.sPt h0) y = 1 := by
                    rcases Ps'.hgeo.edge_spec w u hu_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · change canonicalEmb B s1.flatRun d2 w = some a at ha
                      rw [hw_emb_s] at ha; rw [huy] at hc; rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨i, rfl, htd, hemb⟩ | ⟨L', R', cw', k, hfr', _, hwc', rfl, hcl⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
                                      (⟨_, h⟩ | ⟨i, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rw [hw_emb'] at hemb
                        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htd
                        rcases hemb with h | h
                        · have heq := Option.some.inj h
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 2 ≤ h0
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B htd.1.1 hlt (by omega))
                              (B.rPt_mem_outNbs htd.1.1 (by omega)) (heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : h0 + 2 ≤ i
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.sPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs htd.1.1 (by omega))
                            · by_cases h1 : i = h0 + 1
                              · have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                  (B.sPt_mem_outNbs (by omega) (by omega)) (h1 ▸ heq.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                                exact ho.2 hbrk
                              · have h2 : i + 1 = h0 := by omega
                                have ho := outNbs_inter_succ_eq_tPt B htd.1.1 (by omega)
                                  (B.rPt_mem_outNbs htd.1.1 (by omega)) (h2 ▸ heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                                have := (B.nonbreak_eq_tPt htd.1.1 (by omega) ho.2).1
                                exact B.sPt_ne_rPt htd.1.1 (by omega) (this.trans ho.1.symm)
                        · have heq := Option.some.inj h
                          have hi_ne : i ≠ h0 - 1 := fun hi => hu_nt (congrArg VId.t hi)
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 1 + 2 ≤ h0
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hlt (by omega))
                              (B.sPt_mem_outNbs (by omega) (by omega)) (heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : h0 + 2 ≤ i + 1
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.sPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.sPt_mem_outNbs (by omega) (by omega))
                            · have hi1_eq : i + 1 + 1 = h0 := by omega
                              have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ i + 1) (by omega)
                                (B.sPt_mem_outNbs (by omega) (by omega)) (hi1_eq ▸ heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                              have hnb := (B.nonbreak_eq_tPt (by omega) (by omega) ho.2).2
                              rw [hi1_eq] at hnb
                              exact B.sPt_ne_rPt (by omega) (by omega) (heq.trans (ho.1.trans hnb.symm))
                      · rw [hfr_s'] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                        rw [hw_c'] at hwc'; cases Option.some.inj hwc'
                        rcases hcl with ⟨_, _, hnorm⟩ | ⟨_, rfl, _⟩
                        · dsimp only [eisNorm2] at hnorm; nlinarith [sq_nonneg ((R : Int) - (L : Int) + 1)]
                        · have hrm := ((hasEdge_removeEdge s1 w (.q (h0 + 1)) w (.q (R + 1))).mp hu_e).2
                          exact hrm (Or.inl ⟨rfl, by congr 1; omega⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h'
                        · rw [h'] at h; cases (VId.lat.inj h).2
                        · rw [h'] at h; cases h
                  have hbp := Ps'.hgeo.hstruct.base_present
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hd1⟩, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hu_nq (postMerge_verts_inj Ps' u (.q h0) (B.qPt h0) hu_v (hbp.2.1 h0 (by omega)) huy (by simp [canonicalEmb, show h0 ≤ 7 by omega]))
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 - 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hu_nt (postMerge_verts_inj Ps' u (.t (h0 - 1)) (B.tPt (h0 - 1)) hu_v (hbp.2.2.1 (h0 - 1) htd1) huy
                      (by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]))
                  · rintro rfl
                    have hrh : s'.hasVert (.r (h0 + 1)) = true := (hbp.2.2.2.1 h0 hh_s' h23').1 L R hfr_s' hReq
                    exact hu_nr (postMerge_verts_inj Ps' u (.r (h0 + 1)) (B.rPt (h0 + 1)) hu_v hrh huy (by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]))
                have hdisj_E : Disjoint (unitNbs M.X (B.sPt h0) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w)) E := by
                  refine Finset.disjoint_left.mpr fun y hy1 hy2 => (Finset.mem_sdiff.mp hy1).2 ?_
                  rw [mem_embedVOf] at hy2 ⊢
                  obtain ⟨u, hu_m, huy⟩ := hy2
                  exact ⟨u, (List.mem_filter.mp hu_m).1, huy⟩
                have hrem_sub : unitNbs M.X (B.sPt h0) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) ⊆
                    (unitNbs M.X (B.sPt h0) \ {B.qPt h0, B.tPt (h0 - 1), B.rPt (h0 + 1)}) \ E := by
                  intro y hy; rw [Finset.mem_sdiff] at hy ⊢
                  refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, fun hyE => Finset.disjoint_left.mp hdisj_E (Finset.mem_sdiff.mpr hy) hyE⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, _⟩ := Ps'.hgeo.hess.brk_nbs h0 hh_s' h23'
                  have hws_eq : ws = w := postMerge_verts_inj Ps' ws w (B.sPt h0) hws1 hw_v hws2 hw_emb'
                  subst hws_eq
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q h0, (mem_neighbors_iff _ _ _).mpr hws3, by simp [canonicalEmb, show h0 ≤ 7 by omega]⟩)
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 - 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t (h0 - 1), (mem_neighbors_iff _ _ _).mpr (hws4 (Finset.mem_filter.mp hy.1).2),
                      by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]⟩)
                  · rintro rfl
                    obtain ⟨wr, hwr1, hwr2⟩ := hws5 (Finset.mem_filter.mp hy.1).2
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩)
                have hc := Finset.card_le_card hrem_sub
                rw [Finset.card_sdiff_of_subset hE_sub, hE_card] at hc
                have hle2 := lemma_3_2_sh_ext_le_two B h23' hbrk
                omega
          · rw [ite_eq_right hR]; exact ⟨Ps1, hfr1, hh1, hsr1, heL1, heR1⟩
        obtain ⟨Ps2, hfr2, hh2, hsr2, heL2, heR2⟩ := hs2
        -- Step 3 (Lemma D1): `h0 == 3 && sr && eL == some true && eR == some true && R == 3 && (3-L, 3) exists` → `minExt (.r 4) 1`!
        by_cases hD1 : (h0 == 3 && sr && s2.eL == some true && s2.eR == some true && R == 3 &&
            (s2.getAtCoord (3 - Li, 3)).isSome && s2.hasVert (.r 4)) = true
        · rw [ite_eq_left hD1]
          simp only [Bool.and_eq_true, beq_iff_eq] at hD1
          rcases hD1 with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, heLt⟩, heRt⟩, rfl⟩, h33_some⟩, hr4_hv⟩
          refine postMerge_minExt Ps2 (.r 4) 1 ?_
          intro _ x hrx
          simp only [canonicalEmb, show 1 ≤ 4 ∧ 4 ≤ 5 by omega] at hrx
          have hx_eq : x = B.rPt 4 := (Option.some.inj hrx).symm; subst hx_eq
          have hfr3 := Ps2.hgeo.hfr L 3 hfr2
          have hτ3 : B.tau1 3 = 0 := hfr3.2.2 3 (by omega) (le_refl 3)
          have hsr_d : dist (B.sPt 3) (B.rPt 4) = 1 :=
            (Ps2.hgeo.hb.hsr 3 true (Ps2.hgeo.hspec.1.symm.trans hh2) (Ps2.hgeo.hspec.2.2.1.symm.trans hsr2)).mp rfl
          have heL_d : dist (B.sPt 3) (B.tPt 2) = 1 :=
            (Ps2.hgeo.hb.heL 3 true (Ps2.hgeo.hspec.1.symm.trans hh2) (Ps2.hgeo.hspec.2.2.2.1.symm.trans heLt)).mp rfl
          have heR_d : dist (B.rPt 4) (B.tPt 4) = 1 :=
            (Ps2.hgeo.hb.heR 3 true (Ps2.hgeo.hspec.1.symm.trans hh2) (Ps2.hgeo.hspec.2.2.2.2.1.symm.trans heRt)).mp rfl
          have hD1_thm := lemma_3_4_D1_rigid_h3 B hbrk hτ3 hsr_d heL_d heR_d
          have hLi : (3 : Int) - Li = 3 - (L : Int) := by simp [Li]
          rw [hLi] at h33_some
          have hLstar_mem : B.sPt 3 + rotFromX (B.eVec 3) (polarVec (Real.pi / 3)) ∈ M.X := by
            rw [hD1_thm.1 L hfr3]
            cases hga : s2.getAtCoord (3 - (L : Int), 3) with
            | none => rw [hga] at h33_some; simp at h33_some
            | some u =>
              have huc := (getCoord_iff_getAtCoord Ps2.hgeo.hstruct.v2c_nodup_fst Ps2.hgeo.hstruct.v2c_nodup_snd u _).mpr hga
              obtain ⟨L', R', hfr', _, huv, hulat⟩ := geoInv_coord_emb Ps2.hgeo huc
              rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              obtain ⟨p, hpX, hpe⟩ := Ps2.hgeo.verts_mem u huv; rw [hulat] at hpe; exact Option.some.inj hpe ▸ hpX
          have hsub : unitNbs M.X (B.rPt 4) \ embedVOf (canonicalEmb B s2.flatRun d2) (s2.neighbors (.r 4)) ⊆
              unitNbs M.X (B.rPt 4) \ {B.qPt 4, B.tPt 4, B.sPt 3} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            obtain ⟨_, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := Ps2.hgeo.hess.brk_nbs 3 hh2 (Or.inr rfl)
            have hwr_eq : wr = .r 4 := postMerge_verts_inj Ps2 wr (.r 4) (B.rPt 4) hwr1 hr4_hv hwr2 (by simp [canonicalEmb])
            subst hwr_eq
            refine ⟨?_, ?_, ?_⟩
            · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 4, (mem_neighbors_iff _ _ _).mpr hwr3, by simp [canonicalEmb]⟩)
            · rintro rfl
              have htd4 : isTDef s2.h 4 = true := by rw [hh2]; decide
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t 4, (mem_neighbors_iff _ _ _).mpr (hwr4 heR_d),
                by simp [canonicalEmb, ← geoInv_h_eq Ps2.hgeo, htd4]⟩)
            · rintro rfl
              obtain ⟨ws, hws1, hws2⟩ := hwr5 hsr_d
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
          exact (Finset.card_le_card hsub).trans (hD1_thm.2.2 hLstar_mem)
        · rw [ite_eq_right hD1]; exact Ps2
      · rw [ite_eq_right h23]; exact Ps

/-- Helper: `refreshAll` Stage 3 (D2 dynamic caps `st3`, `st4`, `hasY1nt`) preserves `PostMergeInv`. -/
private lemma refreshAll_stage3 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st2 : StripState} (P2 : PostMergeInv B b d2 st2) :
    let st3 :=
      if st2.hasY1 then
        let s := st2.minExt (VId.s 2) 1
        match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
        | some wm13, some _, some _ => s.minExt wm13 1
        | _, _, _ => s
      else st2
    let st4 :=
      if st3.hasWstar then
        let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
        let s :=
          match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
          | some wm13, some _ =>
            let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
            s.minExt wm13 (5 - occM13)
          | _, _ => s
        if s.hasX1 then
          let s :=
            match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
            | some _, some _ => s.minExt (VId.d2 0) 1
            | none, some _   => s.minExt (VId.d2 0) 2
            | _, _ => s
          if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
        else s
      else st3
    PostMergeInv B b d2 (if st4.hasY1nt then (st4.setExt (VId.t 3) 0).setExt (VId.r 3) 0 else st4) := by
  -- Helper: given `PostMergeInv` and `s.getAtCoord c = some w` with `s.flatRun = some (3, R)`, `latPt (p_3) (e_3) c ∈ M.X`!
  have hlat_mem_of_at : ∀ {s : StripState} (Ps : PostMergeInv B b d2 s) {R : Nat}
      (hfr3 : s.flatRun = some (3, R)) {c : Int × Int} {w : VId},
      s.getAtCoord c = some w → latPt (B.pPt 3) (B.eVec 3) c ∈ M.X := by
    intro s Ps R hfr3 c w hga
    have hwc := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd w c).mpr hga
    obtain ⟨L', R', hfr', _, hwv, hlat⟩ := geoInv_coord_emb Ps.hgeo hwc
    rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
    obtain ⟨p, hpX, hpe⟩ := Ps.hgeo.verts_mem w hwv
    rw [hlat] at hpe; exact Option.some.inj hpe ▸ hpX
  -- Helper: `{q_2, t_1, r_3} ⊆ embedVOf (s.neighbors (.s 2))` whenever `s.rigidSub ≠ .none`
  have hs2_cov : ∀ {s : StripState} (Ps : PostMergeInv B b d2 s), s.rigidSub ≠ .none →
      {B.qPt 2, B.tPt 1, B.rPt 3} ⊆ embedVOf (canonicalEmb B s.flatRun d2) (s.neighbors (.s 2)) := by
    intro s Ps hrne
    have hF : RigidH2Flat5Cfg B := Ps.hgeo.hb.hD2_cfg (Ps.hgeo.hspec.2.2.2.2.2 ▸ hrne)
    have hh2 : s.h = some 2 := (geoInv_h_eq Ps.hgeo).trans hF.1.1
    have hs2_hv : s.hasVert (.s 2) = true := (Ps.hgeo.hstruct.base_present.2.2.2.2 hrne).2
    obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, _⟩ := Ps.hgeo.hess.brk_nbs 2 hh2 (Or.inl rfl)
    have hws_eq : ws = .s 2 := postMerge_verts_inj Ps ws (.s 2) (B.sPt 2) hws1 hs2_hv hws2 (by simp [canonicalEmb])
    subst hws_eq
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (mem_embedVOf _ _ _).mpr ⟨.q 2, (mem_neighbors_iff _ _ _).mpr hws3, by simp [canonicalEmb]⟩
    · have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
      exact (mem_embedVOf _ _ _).mpr ⟨.t 1, (mem_neighbors_iff _ _ _).mpr (hws4 hF.1.2.2.2.2.1),
        by simp [canonicalEmb, htd1]⟩
    · obtain ⟨wr, hwr1, hwr2⟩ := hws5 hF.1.2.2.2.1
      exact (mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩
  -- 1. `st3` (`hasY1`)
  let st3 :=
    if st2.hasY1 then
      let s := st2.minExt (VId.s 2) 1
      match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
      | some wm13, some _, some _ => s.minExt wm13 1
      | _, _, _ => s
    else st2
  have P3 : PostMergeInv B b d2 st3 := by
    dsimp only [st3]
    by_cases hy1 : st2.hasY1 = true
    · rw [ite_eq_left hy1]
      have hY1_sub : st2.rigidSub = .Y1 := P2.hgeo.hstruct.d2_flags_ok.1 hy1
      have hrne : st2.rigidSub ≠ .none := by rw [hY1_sub]; simp
      have hF : RigidH2Flat5Cfg B := P2.hgeo.hb.hD2_cfg (P2.hgeo.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := P2.hgeo.hstruct.d2_flags_ok.2.2.2.2 hrne
      obtain ⟨hLm13_mem, hy_sd, hy_ns2, _⟩ := P2.hgeo.hd2.hy1_ok hy1
      -- `s := st2.minExt (.s 2) 1`
      have Ps : PostMergeInv B b d2 (st2.minExt (.s 2) 1) := postMerge_minExt P2 (.s 2) 1 (fun _ x hx => by
        simp only [canonicalEmb, show 1 ≤ 2 ∧ 2 ≤ 5 by omega] at hx
        rw [← Option.some.inj hx]
        exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (hs2_cov P2 hrne))).trans
          (d2_Y1_s2_cap B hF.1 hLm13_mem hy_sd hy_ns2))
      set s := st2.minExt (.s 2) 1
      have hs_fr : s.flatRun = some (3, R) := hfr3
      cases hg1 : s.getAtCoord (-1, 3) with
      | none => exact Ps
      | some wm13 =>
        cases hg2 : s.getAtCoord (-1, 4) with
        | none => exact Ps
        | some wm14 =>
          cases hg3 : s.getAtCoord (0, 3) with
          | none => exact Ps
          | some w03 =>
            refine postMerge_minExt Ps wm13 1 ?_
            intro _ x hwx
            have hw_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd wm13 (-1, 3)).mpr hg1
            have hw_m := (getCoord_eq_some_iff Ps.hgeo.hstruct.v2c_nodup_fst wm13 (-1, 3)).mp hw_c
            have hwm13_eq : wm13 = .lat (-1) 3 := geoInv_v2c_lat_ge3 Ps.hgeo hw_m (by omega)
            obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb Ps.hgeo hw_c
            rw [hs_fr] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            rw [hw_lat] at hwx; rw [← Option.some.inj hwx]
            have hL03_mem := hlat_mem_of_at Ps hs_fr hg3
            have hLm14_mem := hlat_mem_of_at Ps hs_fr hg2
            have hsub : {B.rPt 3, B.tPt 3, latPt (B.pPt 3) (B.eVec 3) (0, 3),
                latPt (B.pPt 3) (B.eVec 3) (-1, 4), d2.yPt} ⊆
                embedVOf (canonicalEmb B s.flatRun d2) (s.neighbors wm13) := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              have hr3_c : s.getCoord (.r 3) = some (-1, 2) := (Ps.hgeo.hstruct.base_present.2.2.2.2 hrne).1
              have ht3_c : s.getCoord (.t 3) = some (0, 2) := by
                have htd3 : isTDef s.h 3 = true := by rw [(geoInv_h_eq Ps.hgeo).trans hF.1.1]; decide
                simpa using (Ps.hgeo.hstruct.flat_v2c_present 3 R hs_fr).2.2 3 htd3 (le_refl 3) (by omega)
              have hw03_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd w03 (0, 3)).mpr hg3
              have hwm14_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd wm14 (-1, 4)).mpr hg2
              rcases hy with rfl | rfl | rfl | rfl | rfl
              · exact (mem_embedVOf _ _ _).mpr ⟨.r 3, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) (.r 3) (-1, 2) hw_c hr3_c (by decide)), by simp [canonicalEmb]⟩
              · have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
                exact (mem_embedVOf _ _ _).mpr ⟨.t 3, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) (.t 3) (0, 2) hw_c ht3_c (by decide)), by simp [canonicalEmb, htd3]⟩
              · obtain ⟨L'', R'', hfr'', _, _, hlat03⟩ := geoInv_coord_emb Ps.hgeo hw03_c
                rw [hs_fr] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                exact (mem_embedVOf _ _ _).mpr ⟨w03, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) w03 (0, 3) hw_c hw03_c (by decide)), hlat03⟩
              · obtain ⟨L'', R'', hfr'', _, _, hlatm14⟩ := geoInv_coord_emb Ps.hgeo hwm14_c
                rw [hs_fr] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                exact (mem_embedVOf _ _ _).mpr ⟨wm14, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) wm14 (-1, 4) hw_c hwm14_c (by decide)), hlatm14⟩
              · have he := (Ps.hgeo.hess.d2_edges.1 hy1).2
                rw [hasEdge_symm, ← hwm13_eq] at he
                exact (mem_embedVOf _ _ _).mpr ⟨.d2 3, (mem_neighbors_iff _ _ _).mpr he, by simp [canonicalEmb]⟩
            exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)).trans
              (d2_Y1_Lm13_cap B hF.1 hLm13_mem hL03_mem hLm14_mem hy_sd)
    · rw [ite_eq_right hy1]; exact P2
  -- 2. `st4` (`hasWstar`)
  let st4 :=
    if st3.hasWstar then
      let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
      let s :=
        match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          s.minExt wm13 (5 - occM13)
        | _, _ => s
      if s.hasX1 then
        let s :=
          match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
          | some _, some _ => s.minExt (VId.d2 0) 1
          | none, some _   => s.minExt (VId.d2 0) 2
          | _, _ => s
        if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
      else s
    else st3
  have P4 : PostMergeInv B b d2 st4 := by
    dsimp only [st4]
    by_cases hwst : st3.hasWstar = true
    · rw [ite_eq_left hwst]
      have hrm := P3.hgeo.hstruct.d2_flags_ok.2.1 hwst
      have hrne : st3.rigidSub ≠ .none := by intro h; rw [h] at hrm; simp at hrm
      have hF : RigidH2Flat5Cfg B := P3.hgeo.hb.hD2_cfg (P3.hgeo.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := P3.hgeo.hstruct.d2_flags_ok.2.2.2.2 hrne
      have hw_mem : wStarPt B ∈ M.X := P3.hgeo.hd2.hwstar hwst
      have hcore := dist_wStar_x1Pin_core B hF.1
      have hw_sep := d2_cert12_wstar_sep B hF
      -- Step 4a: `s_2` cap `if hasX1 then 0 else 1` via `lemma_3_2_sh_ext_le_two`!
      have PsA : PostMergeInv B b d2 (st3.minExt (.s 2) (if st3.hasX1 then 0 else 1)) := by
        refine postMerge_minExt P3 (.s 2) _ ?_
        intro _ x hx
        simp only [canonicalEmb, show 1 ≤ 2 ∧ 2 ≤ 5 by omega] at hx
        rw [← Option.some.inj hx]
        have hle2 := lemma_3_2_sh_ext_le_two B (Or.inl rfl) hF.1.1
        simp only [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl] at hle2
        have hw_in_E : wStarPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hcore.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by have := hw_sep.1 (B.qPt 2) (by simp); rw [h, dist_self] at this; linarith,
            fun h => by have := hw_sep.1 (B.tPt 1) (by simp); rw [h, dist_self] at this; linarith,
            fun h => by have := hcore.2.1; rw [h, dist_self] at this; norm_num at this⟩
        have hw_cov : wStarPt B ∈ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) :=
          (mem_embedVOf _ _ _).mpr ⟨.d2 0, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact (P3.hgeo.hess.d2_edges.2.1 hwst).1), by simp [canonicalEmb]⟩
        by_cases hx1 : st3.hasX1 = true
        · rw [ite_eq_left hx1]
          obtain ⟨_, hx1_sd, _⟩ := P3.hgeo.hd2.hx1_ok hx1
          have hx1_in_E : d2.x1Pt ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
            have hnot := (Finset.mem_sdiff.mp hx1_sd).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1_sd).1, by simp [hnot.1, hnot.2.1, hnot.2.2.1]⟩
          have hx1_ne_w : d2.x1Pt ≠ wStarPt B := by
            have hnot := (Finset.mem_sdiff.mp hx1_sd).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; exact hnot.2.2.2
          have hx1_cov : d2.x1Pt ∈ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) :=
            (mem_embedVOf _ _ _).mpr ⟨.d2 1, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact (P3.hgeo.hess.d2_edges.2.2.1 hx1).1), by simp [canonicalEmb]⟩
          have hsub : unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) ⊆
              (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}) \ {wStarPt B, d2.x1Pt} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, fun hm => hy.2 (hs2_cov P3 hrne hm)⟩, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hy.2 (h ▸ hw_cov), fun h => hy.2 (h ▸ hx1_cov)⟩
          have hpair_sub : ({wStarPt B, d2.x1Pt} : Finset Plane) ⊆ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hx1_ne_w.symm] at hc; omega
        · rw [ite_eq_right hx1]
          have hsub : unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) ⊆
              (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}) \ {wStarPt B} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨Finset.mem_sdiff.mpr ⟨hy.1, fun hm => hy.2 (hs2_cov P3 hrne hm)⟩,
              fun h => hy.2 ((Finset.mem_singleton.mp h) ▸ hw_cov)⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw_in_E), Finset.card_singleton] at hc; omega
      -- Step 4b: Lemma 4.2(1) `deg(L_{-1,3}) ≤ 5`
      set sA := st3.minExt (.s 2) (if st3.hasX1 then 0 else 1)
      have hsA_fr : sA.flatRun = some (3, R) := hfr3
      let sB :=
        match sA.getAtCoord (-1, 3), sA.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (sA.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          sA.minExt wm13 (5 - occM13)
        | _, _ => sA
      have PsB : PostMergeInv B b d2 sB := by
        dsimp only [sB]
        cases hg1 : sA.getAtCoord (-1, 3) with
        | none => exact PsA
        | some wm13 =>
          cases hg2 : sA.getAtCoord (0, 3) with
          | none => exact PsA
          | some _ =>
            set occL := eisDirs.filter (fun (dr, ds) => (sA.getAtCoord (-1 + dr, 3 + ds)).isSome)
            refine postMerge_minExt PsA wm13 (5 - occL.length) ?_
            intro _ x hwx
            have hw_c := (getCoord_iff_getAtCoord PsA.hgeo.hstruct.v2c_nodup_fst PsA.hgeo.hstruct.v2c_nodup_snd wm13 (-1, 3)).mpr hg1
            obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb PsA.hgeo hw_c
            rw [hsA_fr] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            rw [hw_lat] at hwx; rw [← Option.some.inj hwx]
            have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
            set O := occL.toFinset
            set Opts := O.image (fun d => latPt (B.pPt 3) (B.eVec 3) (-1 + d.1, 3 + d.2))
            have hOpts_card : Opts.card = occL.length := by
              rw [← List.toFinset_card_of_nodup (eisDirs_nodup.filter _)]
              refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
              have heq := latPt_inj he3 h
              exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
            have hOpts_sub : Opts ⊆ unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) ∩
                embedVOf (canonicalEmb B sA.flatRun d2) (sA.neighbors wm13) := by
              intro y hy; obtain ⟨⟨dr, ds⟩, hdO, rfl⟩ := Finset.mem_image.mp hy
              have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
              dsimp only at hm
              cases hgu : sA.getAtCoord (-1 + dr, 3 + ds) with
              | none => rw [hgu] at hm; simp at hm
              | some u =>
                have huc := (getCoord_iff_getAtCoord PsA.hgeo.hstruct.v2c_nodup_fst PsA.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb PsA.hgeo huc
                rw [hsA_fr] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                obtain ⟨p, hpX, hpe⟩ := PsA.hgeo.verts_mem u huv; rw [hulat] at hpe
                have hd1 : dist (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) (latPt (B.pPt 3) (B.eVec 3) (-1 + dr, 3 + ds)) = 1 :=
                  (dist_latPt_eq_one_iff (B.pPt 3) he3 (-1, 3) _).mpr (eisNorm2_add_eisDir (-1, 3) (dr, ds) hm.1)
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Option.some.inj hpe ▸ hpX, hd1⟩,
                  (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr
                    (PsA.hlattice_nb wm13 (-1, 3) u _ hw_c huc (eisNorm2_add_eisDir (-1, 3) (dr, ds) hm.1)), hulat⟩⟩
            have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff
              (Finset.Subset.refl (unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)))) (hOpts_sub.trans Finset.inter_subset_right))
            rw [Finset.card_sdiff_of_subset (hOpts_sub.trans Finset.inter_subset_left), hOpts_card] at hc
            have hle5 := lemma_4_2_1_deg_Lm13_le_five_strip B hF.1 hw_mem
            change (unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) \
              embedVOf (canonicalEmb B sA.flatRun d2) (sA.neighbors wm13)).card ≤ 5 - occL.length
            omega
      -- Step 4c: `if sB.hasX1`: `w*` before/after cap (`Certs 3, 4, 6a, 6b`) and `t_1` cap (`Cert 7`)!
      have hsB_fr : sB.flatRun = some (3, R) := by dsimp only [sB]; cases sA.getAtCoord (-1, 3) <;> cases sA.getAtCoord (0, 3) <;> exact hsA_fr
      have hsB_sub : sB.rigidSub = st3.rigidSub := by dsimp only [sB]; cases sA.getAtCoord (-1, 3) <;> cases sA.getAtCoord (0, 3) <;> rfl
      have hsB_w : sB.hasWstar = true := by dsimp only [sB]; cases sA.getAtCoord (-1, 3) <;> cases sA.getAtCoord (0, 3) <;> exact hwst
      by_cases hx1 : sB.hasX1 = true
      · rw [ite_eq_left hx1]
        obtain ⟨_, hx1_sd, hx1_br, _⟩ := PsB.hgeo.hd2.hx1_ok hx1
        have hw_cov_s2_r3 : {B.sPt 2, B.rPt 3} ⊆ embedVOf (canonicalEmb B sB.flatRun d2) (sB.neighbors (.d2 0)) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          have hwe := PsB.hgeo.hess.d2_edges.2.1 hsB_w
          rcases hy with rfl | rfl
          · exact (mem_embedVOf _ _ _).mpr ⟨.s 2, (mem_neighbors_iff _ _ _).mpr hwe.1, by simp [canonicalEmb]⟩
          · exact (mem_embedVOf _ _ _).mpr ⟨.r 3, (mem_neighbors_iff _ _ _).mpr hwe.2, by simp [canonicalEmb]⟩
        let sC :=
          match sB.getAtCoord (-2, 4), sB.getAtCoord (-1, 3) with
          | some _, some _ => sB.minExt (VId.d2 0) 1
          | none, some _   => sB.minExt (VId.d2 0) 2
          | _, _ => sB
        have PsC : PostMergeInv B b d2 sC := by
          dsimp only [sC]
          cases hg24 : sB.getAtCoord (-2, 4) with
          | some w24 =>
            cases hg13 : sB.getAtCoord (-1, 3) with
            | none => exact PsB
            | some w13 =>
              refine postMerge_minExt PsB (.d2 0) 1 ?_
              intro _ x hx; simp only [canonicalEmb] at hx; rw [← Option.some.inj hx]
              have hLm13_mem := hlat_mem_of_at PsB hsB_fr hg13
              have hLm24_mem := hlat_mem_of_at PsB hsB_fr hg24
              by_cases hpin : (sB.rigidSub == .Y2b || sB.rigidSub == .Ztb) = true
              · rw [ite_eq_left hpin] at hx1_br
                have hx1_mem : x1PinPt B ∈ M.X := hx1_br ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).1
                have hw_x1_e : sB.hasEdge (.d2 0) (.d2 1) = true := by
                  have h := (PsB.hgeo.hess.d2_edges.2.2.1 hx1).2; rw [ite_eq_left hpin] at h; rw [hasEdge_symm]; exact h
                have hcov3 : {B.sPt 2, B.rPt 3, x1PinPt B} ⊆ embedVOf (canonicalEmb B sB.flatRun d2) (sB.neighbors (.d2 0)) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl
                  · exact hw_cov_s2_r3 (by simp)
                  · exact hw_cov_s2_r3 (by simp)
                  · exact (mem_embedVOf _ _ _).mpr ⟨.d2 1, (mem_neighbors_iff _ _ _).mpr hw_x1_e, by simp [canonicalEmb, hx1_br]⟩
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov3)).trans
                  (d2_Y2b_wstar_after_cap B hF.1 hx1_mem hLm13_mem hLm24_mem)
              · rw [ite_eq_right hpin] at hx1_br
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hw_cov_s2_r3)).trans
                  (d2_Y2a_wstar_after_cap B hF.1 hw_mem hLm13_mem hLm24_mem hx1_sd hx1_br)
          | none =>
            cases hg13 : sB.getAtCoord (-1, 3) with
            | none => exact PsB
            | some w13 =>
              refine postMerge_minExt PsB (.d2 0) 2 ?_
              intro _ x hx; simp only [canonicalEmb] at hx; rw [← Option.some.inj hx]
              have hLm13_mem := hlat_mem_of_at PsB hsB_fr hg13
              by_cases hpin : (sB.rigidSub == .Y2b || sB.rigidSub == .Ztb) = true
              · rw [ite_eq_left hpin] at hx1_br
                have hx1_mem : x1PinPt B ∈ M.X := hx1_br ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).1
                have hw_x1_e : sB.hasEdge (.d2 0) (.d2 1) = true := by
                  have h := (PsB.hgeo.hess.d2_edges.2.2.1 hx1).2; rw [ite_eq_left hpin] at h; rw [hasEdge_symm]; exact h
                have hcov3 : {B.sPt 2, B.rPt 3, x1PinPt B} ⊆ embedVOf (canonicalEmb B sB.flatRun d2) (sB.neighbors (.d2 0)) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl
                  · exact hw_cov_s2_r3 (by simp)
                  · exact hw_cov_s2_r3 (by simp)
                  · exact (mem_embedVOf _ _ _).mpr ⟨.d2 1, (mem_neighbors_iff _ _ _).mpr hw_x1_e, by simp [canonicalEmb, hx1_br]⟩
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov3)).trans
                  (d2_Y2b_wstar_before_cap B hF.1 hx1_mem hLm13_mem)
              · rw [ite_eq_right hpin] at hx1_br
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hw_cov_s2_r3)).trans
                  (d2_Y2a_wstar_before_cap B hF.1 hw_mem hLm13_mem hx1_sd hx1_br)
        -- Step 4d: `if sC.rigidSub == .Y2b || sC.rigidSub == .Ztb then sC.minExt (.t 1) 1` (`Cert 7`)!
        have hsC_sub : sC.rigidSub = sB.rigidSub := by dsimp only [sC]; cases sB.getAtCoord (-2, 4) <;> cases sB.getAtCoord (-1, 3) <;> rfl
        by_cases hpin : (sC.rigidSub == .Y2b || sC.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin]
          rw [hsC_sub] at hpin; rw [ite_eq_left hpin] at hx1_br
          have hx1_mem : x1PinPt B ∈ M.X := hx1_br ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).1
          refine postMerge_minExt PsC (.t 1) 1 ?_
          intro _ x hx
          have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
          simp only [canonicalEmb, htd1, ↓reduceIte] at hx; rw [← Option.some.inj hx]
          have ht1n := PsC.hgeo.hess.t_nbs 1 (by rw [(geoInv_h_eq PsC.hgeo).trans hF.1.1]; decide)
          have hsub : unitNbs M.X (B.tPt 1) \ embedVOf (canonicalEmb B sC.flatRun d2) (sC.neighbors (.t 1)) ⊆
              unitNbs M.X (B.tPt 1) \ {B.qPt 1, B.qPt 2, B.rPt 1, B.sPt 2} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 1, (mem_neighbors_iff _ _ _).mpr ht1n.1, by simp [canonicalEmb]⟩)
            · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 2, (mem_neighbors_iff _ _ _).mpr ht1n.2.1, by simp [canonicalEmb]⟩)
            · rintro rfl
              obtain ⟨wr, hwr1, hwr2⟩ := ht1n.2.2.1 (Finset.mem_filter.mp hy.1).2
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩)
            · rintro rfl
              obtain ⟨ws, hws1, hws2⟩ := ht1n.2.2.2 (by rw [dist_comm]; exact hF.1.2.2.2.2.1)
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
          exact (Finset.card_le_card hsub).trans (d2_Y2b_t1_cap B hF.1 hw_mem hx1_mem)
        · rw [ite_eq_right hpin]; exact PsC
      · rw [ite_eq_right hx1]; exact PsB
    · rw [ite_eq_right hwst]; exact P3
  -- 3. `if st4.hasY1nt then (st4.setExt (.t 3) 0).setExt (.r 3) 0` (`Cert 9` + `r_3` full saturation)
  change PostMergeInv B b d2 (if st4.hasY1nt then (st4.setExt (.t 3) 0).setExt (.r 3) 0 else st4)
  by_cases hy1nt : st4.hasY1nt = true
  · rw [ite_eq_left hy1nt]
    obtain ⟨hwst4, hZnt4, h03_some⟩ := P4.hgeo.hstruct.d2_flags_ok.2.2.2.1 hy1nt
    have hrne : st4.rigidSub ≠ .none := by rw [hZnt4]; simp
    have hF : RigidH2Flat5Cfg B := P4.hgeo.hb.hD2_cfg (P4.hgeo.hspec.2.2.2.2.2 ▸ hrne)
    obtain ⟨R, hR5, hR7, hfr3⟩ := P4.hgeo.hstruct.d2_flags_ok.2.2.2.2 hrne
    obtain ⟨hw_mem, hL03_mem, hy1_sd, hy1_nt3, hy1_new, αy1, hlo, hhi, hy1_f⟩ := P4.hgeo.hd2.hy1nt_ok hy1nt
    obtain ⟨_, _, _, _, _, _, hτ3_hi⟩ := rigid_h2_pin_tau3 B hF.1
    have hαy1_iv : memIv (y1Lo, y1Hi) αy1 := memIv_y1_range hτ3_hi (le_of_lt hlo) hhi
    -- 3a: `setExt (.t 3) 0` via `d2_Znt_t3_zero` (`Cert 9`)!
    have P5 : PostMergeInv B b d2 (st4.setExt (.t 3) 0) := by
      refine postMerge_setExt P4 (.t 3) 0 ?_
      intro _ x hx
      have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
      have htd4 : isTDef B.hOpt 4 = true := by rw [hF.1.1]; decide
      simp only [canonicalEmb, htd3, ↓reduceIte] at hx; rw [← Option.some.inj hx]
      have ht3_c : st4.getCoord (.t 3) = some (0, 2) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.2 3 (by rw [(geoInv_h_eq P4.hgeo).trans hF.1.1]; decide) (le_refl 3) (by omega)
      have ht4_c : st4.getCoord (.t 4) = some (1, 2) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.2 4 (by rw [(geoInv_h_eq P4.hgeo).trans hF.1.1]; decide) (by omega) (by omega)
      have hq3_c : st4.getCoord (.q 3) = some (0, 1) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.1 3 (le_refl 3) (by omega)
      have hq4_c : st4.getCoord (.q 4) = some (1, 1) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.1 4 (by omega) (by omega)
      have hr3_c : st4.getCoord (.r 3) = some (-1, 2) := (P4.hgeo.hstruct.base_present.2.2.2.2 hrne).1
      have hcov5 : {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4, latPt (B.pPt 3) (B.eVec 3) (0, 3)} ⊆
          embedVOf (canonicalEmb B st4.flatRun d2) (st4.neighbors (.t 3)) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (mem_embedVOf _ _ _).mpr ⟨.q 3, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.q 3) (0, 1) ht3_c hq3_c (by decide)), by simp [canonicalEmb]⟩
        · exact (mem_embedVOf _ _ _).mpr ⟨.q 4, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.q 4) (1, 1) ht3_c hq4_c (by decide)), by simp [canonicalEmb]⟩
        · exact (mem_embedVOf _ _ _).mpr ⟨.r 3, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.r 3) (-1, 2) ht3_c hr3_c (by decide)), by simp [canonicalEmb]⟩
        · exact (mem_embedVOf _ _ _).mpr ⟨.t 4, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.t 4) (1, 2) ht3_c ht4_c (by decide)), by simp [canonicalEmb, htd4]⟩
        · cases hg03 : st4.getAtCoord (0, 3) with
          | none => rw [hg03] at h03_some; simp at h03_some
          | some w03 =>
            have hw03_c := (getCoord_iff_getAtCoord P4.hgeo.hstruct.v2c_nodup_fst P4.hgeo.hstruct.v2c_nodup_snd w03 (0, 3)).mpr hg03
            obtain ⟨L'', R'', hfr'', _, _, hlat03⟩ := geoInv_coord_emb P4.hgeo hw03_c
            rw [hfr3] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
            exact (mem_embedVOf _ _ _).mpr ⟨w03, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) w03 (0, 3) ht3_c hw03_c (by decide)), hlat03⟩
      have hzero := d2_Znt_t3_zero B hF hL03_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sd).1).1 hαy1_iv hy1_f hy1_nt3
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov5)).trans (le_of_eq hzero)
    -- 3b: `setExt (.r 3) 0` via `lemma_3_2_rhp1_ext_le_two` + `{wStarPt B, d2.y1Pt}`!
    refine postMerge_setExt P5 (.r 3) 0 ?_
    intro _ x hx
    simp only [canonicalEmb, show 1 ≤ 3 ∧ 3 ≤ 5 by omega] at hx; rw [← Option.some.inj hx]
    change (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st4.flatRun d2) (st4.neighbors (.r 3))).card ≤ 0
    have hcore := dist_wStar_x1Pin_core B hF.1
    have hw_sep := d2_cert12_wstar_sep B hF
    have hle2 := lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
    have hw_in_E : wStarPt B ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hcore.2.1⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := hw_sep.1 (B.qPt 3) (by simp); rw [h, dist_self] at this; linarith,
        fun h => by have := hw_sep.1 (B.tPt 3) (by simp); rw [h, dist_self] at this; linarith,
        fun h => by have := hcore.1; rw [h, dist_self] at this; norm_num at this⟩
    have hy1_in_E : d2.y1Pt ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
      have hnot := (Finset.mem_sdiff.mp hy1_sd).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy1_sd).1, by simp [hnot.1, hnot.2.1, hnot.2.2.1]⟩
    have hh2 : st4.h = some 2 := (geoInv_h_eq P4.hgeo).trans hF.1.1
    have hr3_hv : st4.hasVert (.r 3) = true := P4.hgeo.hstruct.v2c_sub (.r 3) (-1, 2)
      ((getCoord_eq_some_iff P4.hgeo.hstruct.v2c_nodup_fst _ _).mp (P4.hgeo.hstruct.base_present.2.2.2.2 hrne).1)
    obtain ⟨_, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := P4.hgeo.hess.brk_nbs 2 hh2 (Or.inl rfl)
    have hwr_eq : wr = .r 3 := postMerge_verts_inj P4 wr (.r 3) (B.rPt 3) hwr1 hr3_hv hwr2 (by simp [canonicalEmb])
    subst hwr_eq
    have hsub : unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st4.flatRun d2) (st4.neighbors (.r 3)) ⊆
        (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}) \ {wStarPt B, d2.y1Pt} := by
      intro y hy; rw [Finset.mem_sdiff] at hy ⊢
      refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 3, (mem_neighbors_iff _ _ _).mpr hwr3, by simp [canonicalEmb]⟩)
        · rintro rfl
          have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t 3, (mem_neighbors_iff _ _ _).mpr (hwr4 hF.1.2.2.2.2.2), by simp [canonicalEmb, htd3]⟩)
        · rintro rfl
          obtain ⟨ws, hws1, hws2⟩ := hwr5 hF.1.2.2.2.1
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.d2 0, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact (P4.hgeo.hess.d2_edges.2.1 hwst4).2), by simp [canonicalEmb]⟩)
        · rintro rfl
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.d2 2, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact P4.hgeo.hess.d2_edges.2.2.2 hy1nt), by simp [canonicalEmb]⟩)
    have hpair_sub : ({wStarPt B, d2.y1Pt} : Finset Plane) ⊆ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hy1_new.symm] at hc
    simp only [show 2 + 1 = 3 by rfl] at hle2; omega
  · rw [ite_eq_right hy1nt]; exact P4

private def stage1Step (st : StripState) : StripState :=
  st.v2c.foldl (fun s1 (u, cu) =>
    s1.v2c.foldl (fun s2 (v, cv) =>
      if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s1) st

private def stage2aStep (L R : Nat) (st1 : StripState) : StripState :=
  let Li : Int := Int.ofNat L; let Ri : Int := Int.ofNat R
  let s := if decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1)) then
      match st1.getAtCoord (-1, 2) with | some w => st1.mergeVert (rName st1.h L) w | none => st1
    else st1
  let s := if L == 0 then
      match s.getAtCoord (0, 2) with | some w => s.mergeVert (VId.r 1) w | none => s
    else s
  let s := if decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s.h R then
      match s.getAtCoord (Ri - Li, 2) with | some w => s.mergeVert (sName s.h R) w | none => s
    else s
  if decide (L ≤ 5) && decide (5 ≤ R) then
    match s.getAtCoord (5 - Li, 2) with | some w => s.mergeVert (VId.s 5) w | none => s
  else s

private def stage2bStep (L R : Nat) (s : StripState) : StripState :=
  s.v2c.foldl (refreshV2cStep L R) s

private def stage2cStep (L R : Nat) (s : StripState) : StripState :=
  let Li : Int := Int.ofNat L; let Ri : Int := Int.ofNat R
  match s.h, s.srAdj with
  | some h0, some sr =>
    if h0 == 2 || h0 == 3 then
      let s := if L == h0 + 1 then
          match s.getAtCoord (-1, 2) with
          | none => s
          | some w =>
            let s' := s.removeEdge w (VId.q h0)
            let extraK := ((s'.neighbors w).filter (fun u => u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
            let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
            let srC := if s'.hasEdge w (VId.s h0) then 1 else 0
            s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
        else s
      let s := if R == h0 then
          match s.getAtCoord (Ri - Li, 2) with
          | none => s
          | some w =>
            let s' := s.removeEdge w (VId.q (h0 + 1))
            let extraK := ((s'.neighbors w).filter (fun u => u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
            let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
            let srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
            s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
        else s
      if h0 == 3 && sr && s.eL == some true && s.eR == some true && R == 3 &&
         (s.getAtCoord (3 - Li, 3)).isSome && s.hasVert (VId.r 4) then
        s.minExt (VId.r 4) 1
      else s
    else s
  | _, _ => s

private def stage3Step (st2 : StripState) : StripState :=
  let st3 :=
    if st2.hasY1 then
      let s := st2.minExt (VId.s 2) 1
      match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
      | some wm13, some _, some _ => s.minExt wm13 1
      | _, _, _ => s
    else st2
  let st4 :=
    if st3.hasWstar then
      let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
      let s :=
        match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          s.minExt wm13 (5 - occM13)
        | _, _ => s
      if s.hasX1 then
        let s :=
          match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
          | some _, some _ => s.minExt (VId.d2 0) 1
          | none, some _   => s.minExt (VId.d2 0) 2
          | _, _ => s
        if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
      else s
    else st3
  if st4.hasY1nt then (st4.setExt (VId.t 3) 0).setExt (VId.r 3) 0 else st4

private def stage2Step (st1 : StripState) : StripState :=
  match st1.flatRun with
  | none => st1
  | some (L, R) => stage2cStep L R (stage2bStep L R (stage2aStep L R st1))

/-- Combined Stage-2 preservation (`stage2a` + `stage2b` + `stage2c`) on `stage2Step st1`. -/
private lemma refreshAll_stage2 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st1 : StripState}
    (G1 : GeoInv B b d2 st1)
    (hl1 : ∀ u c₁ w c₂, st1.getCoord u = some c₁ → st1.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st1.hasEdge u w = true) :
    PostMergeInv B b d2 (stage2Step st1) := by
  dsimp only [stage2Step]
  cases hfr : st1.flatRun with
  | none => exact ⟨G1, (fun L R h => by rw [hfr] at h; cases h), hl1⟩
  | some p =>
    rcases p with ⟨L, R⟩
    obtain ⟨P2a, hfr2a⟩ := refreshAll_stage2a G1 hl1 hfr
    change PostMergeInv B b d2 (stage2aStep L R st1) at P2a
    change (stage2aStep L R st1).flatRun = some (L, R) at hfr2a
    obtain ⟨P2b, hfr2b, _⟩ := refreshAll_stage2b P2a hfr2a
    change PostMergeInv B b d2 (stage2bStep L R (stage2aStep L R st1)) at P2b
    change (stage2bStep L R (stage2aStep L R st1)).flatRun = some (L, R) at hfr2b
    exact refreshAll_stage2c P2b hfr2b

private lemma refreshAll_eq_stages (st : StripState) :
    st.refreshAll = stage3Step (stage2Step (stage1Step st)) := by
  unfold StripState.refreshAll
  extract_lets st1 st2 s3a st3 s4a occM s4b s4c st4
  have h1 : st1 = stage1Step st := rfl
  clear_value st1
  have h2 : st2 = stage2Step st1 := by
    cases hfr : st1.flatRun with
    | none =>
      dsimp (config := { zetaHave := false }) only [st2, stage2Step]
      rw [hfr]
    | some p =>
      rcases p with ⟨L, R⟩
      dsimp (config := { zetaHave := false }) only [st2, stage2Step]
      rw [hfr]
      dsimp (config := { zetaHave := false }) only
      extract_lets Li Ri sa sb sc sd se
      have hsd : sd = stage2aStep L R st1 := by
        unfold stage2aStep
        extract_lets sa' sb' sc'
        have ha : sa = sa' := rfl
        have hb : sb = sb' := by dsimp (config := { zetaHave := false }) only [sb, sb']; rw [ha]; rfl
        have hc : sc = sc' := by dsimp (config := { zetaHave := false }) only [sc, sc']; rw [hb]; rfl
        dsimp (config := { zetaHave := false }) only [sd]; rw [hc]; rfl
      clear_value sa sb sc sd
      have hse : se = stage2bStep L R sd := by
        dsimp (config := { zetaHave := false }) only [se, stage2bStep]
        refine congrArg (fun f => List.foldl f sd sd.v2c) ?_
        funext acc ⟨w, cw⟩
        dsimp (config := { zetaHave := false }) only [refreshV2cStep]
      clear_value se
      have h2c : (match se.h, se.srAdj with
          | some h0, some sr =>
            if h0 == 2 || h0 == 3 then
              have s := if L == h0 + 1 then
                  match se.getAtCoord (-1, 2) with
                  | none => se
                  | some w =>
                    have s' := se.removeEdge w (VId.q h0)
                    have extraK := ((s'.neighbors w).filter (fun u => u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
                    have nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
                    have srC := if s'.hasEdge w (VId.s h0) then 1 else 0
                    s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
                else se
              have s := if R == h0 then
                  match s.getAtCoord (Ri - Li, 2) with
                  | none => s
                  | some w =>
                    have s' := s.removeEdge w (VId.q (h0 + 1))
                    have extraK := ((s'.neighbors w).filter (fun u => u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
                    have nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
                    have srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
                    s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
                else s
              if h0 == 3 && sr && s.eL == some true && s.eR == some true && R == 3 &&
                 (s.getAtCoord (3 - Li, 3)).isSome && s.hasVert (VId.r 4) then
                s.minExt (VId.r 4) 1
              else s
            else se
          | _, _ => se) = stage2cStep L R se := by
        unfold stage2cStep
        cases se.h <;> cases se.srAdj <;> rfl
      rw [← hsd, ← hse]
      exact h2c
  clear_value st2
  have h3a : s3a = st2.minExt (VId.s 2) 1 := rfl
  have hst3 : st3 = (if st2.hasY1 then
      let s := st2.minExt (VId.s 2) 1
      match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
      | some wm13, some _, some _ => s.minExt wm13 1
      | _, _, _ => s
    else st2) := by
    dsimp only [st3]; rw [h3a]; rfl
  clear_value s3a st3
  have hs4a : s4a = st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1) := rfl
  have hoccM : occM = (eisDirs.filter (fun (dr, ds) => (s4a.getAtCoord (-1 + dr, 3 + ds)).isSome)).length := rfl
  have hs4b : s4b = (match s4a.getAtCoord (-1, 3), s4a.getAtCoord (0, 3) with
      | some wm13, some _ =>
        let occM13 := (eisDirs.filter (fun (dr, ds) => (s4a.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
        s4a.minExt wm13 (5 - occM13)
      | _, _ => s4a) := by
    dsimp only [s4b]; rw [hoccM]; cases s4a.getAtCoord (-1, 3) <;> cases s4a.getAtCoord (0, 3) <;> rfl
  clear_value occM
  have hs4c : s4c = (match s4b.getAtCoord (-2, 4), s4b.getAtCoord (-1, 3) with
      | some _, some _ => s4b.minExt (VId.d2 0) 1
      | none, some _   => s4b.minExt (VId.d2 0) 2
      | _, _ => s4b) := rfl
  have hst4 : st4 = (if st3.hasWstar then
      let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
      let s := match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          s.minExt wm13 (5 - occM13)
        | _, _ => s
      if s.hasX1 then
        let s := match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
          | some _, some _ => s.minExt (VId.d2 0) 1
          | none, some _   => s.minExt (VId.d2 0) 2
          | _, _ => s
        if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
      else s
    else st3) := by
    dsimp only [st4]; rw [hs4c, hs4b, hs4a]
  clear_value s4a s4b s4c st4
  rw [← h1, ← h2]
  dsimp only [stage3Step]
  rw [hst4, hst3]

/-- **Master `refreshAll` Soundness Theorem (`GeoInv → PostMergeInv`):**
Starting from ANY pre-merge state satisfying `GeoInv B b d2 st`, `st.refreshAll` satisfies the full
post-merge invariant `PostMergeInv B b d2 st.refreshAll`! -/
theorem refreshAll_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) :
    PostMergeInv B b d2 st.refreshAll := by
  rw [refreshAll_eq_stages st]
  obtain ⟨G1, _, _, _, hl1⟩ := refreshAll_stage1 G
  change GeoInv B b d2 (stage1Step st) at G1
  change ∀ u c₁ w c₂, (stage1Step st).getCoord u = some c₁ → (stage1Step st).getCoord w = some c₂ →
    eisNorm2 c₁ c₂ = 1 → (stage1Step st).hasEdge u w = true at hl1
  have P2 : PostMergeInv B b d2 (stage2Step (stage1Step st)) := refreshAll_stage2 G1 hl1
  exact refreshAll_stage3 P2

end Erdos1066.Lower5_19.Preservation
