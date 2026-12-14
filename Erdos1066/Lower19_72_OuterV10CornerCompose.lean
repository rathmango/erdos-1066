module

public import Erdos1066.Lower19_72_OuterV10Corners

@[expose] public section

/-!
Exact compositions of the corner kernels and certified clean-run interfaces.
Clean-run transformations are explicit hypotheses; all endpoint closing steps
use the pool operations appearing in the certificate.

Interior-corner entries use the full interval length and reserve the exceptional
neighbors in `U`. The merged-left adapters consume the provider's exact previous
merged-apex provenance. They accept a single clean column; the right-side
transformations may be identities for a single-column exit. Zero-column mnti
entries and exits have separate standard and M1 compositions.

The degree-six m5i adapters derive and reserve both hexagon flanks. General
adapters retain explicit chosen-flank membership, adjacency flags, and the right
apex's charged-cardinality bound, which describe the selected DP state. The
budget variants accept a degree cap, so degree-at-most-five states use the
certificate's nominal budget rather than the actual smaller degree.

This module proves the compositions. Instantiating their certified clean-run
transformations and selecting the matching classified flank states remains the
responsibility of the rule-soundness caller.
-/

namespace Erdos1066.Lower19_72.OuterV10CornerCompose

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterS3Bridge
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterCornerBridge
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterV10Corners

/-- A certified clean run followed by the exact one-defect endpoint suffix. -/
theorem endpoint_defect_tail_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (initP : ℕ → List DP10) (Q : List DP10) (r1 sM : Option Plane)
    (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hentry : ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (initP qe))
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G →
      SoundPool10 G (initP qe) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ F : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std F) ∧
      SoundJuncPool (.std F) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F) := by
  obtain ⟨qe, G, hqe, hr, hGt, hGs, hGn, hG, hPG⟩ := hentry
  obtain ⟨H, hH, hPH, hHt, hHs, hHr, hS⟩ := hclean qe G hqe hr hGt hGs hGn hG hPG
  have hH' : MergedTRunInv C nodeGeom r0 rule t (m + 3) m ∅ H := by
    simpa only [hlen] using hH
  obtain ⟨F, hF, hPF, hinv⟩ := endpoint_defect_bridge_mergedT hg hcf ht hnm1 hH' hPH hlen
    hdeg htri0 htri1 hdefect sM hS M_ge_2 has_R_Mm1 has_L_M st3
    (by rwa [hHt]) (by rwa [hHt])
  exact ⟨F, hF, by rwa [hHt] at hPF, hinv⟩

/-- Standard entry with a degree-five or non-triangular initial defect,
a clean strip, and a triangular degree-five final defect. -/
theorem tri_end_double_defect_std_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      4 + (if et0 then 1 else 0))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdegLast : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G →
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 F.qCur.isSome (F.qCur.isSome && et0) P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  have hentry : ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 F.qCur.isSome (F.qCur.isSome && et0) P)) := by
    cases et0 with
    | false =>
      simpa only [Bool.and_false] using
        ant_std_merged_entry hg hcf ht hnm1 ht0 hD (by simpa using hdeg1) hdeg2 htri hpre hP hs r1 hr
    | true =>
      have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
        rw [intVert_zero]
        exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
      have hall : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
          isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k) := by
        intro k hk
        by_cases hk0 : k = 0
        · simpa [hk0] using htri0
        · exact htri k (by omega) hk
      simpa only [Bool.and_true] using
        a5_std_merged_entry hg hcf ht hnm1 hD (by simpa using hdeg1) hdeg2 hall hpre hP hs r1 hr
  exact endpoint_defect_tail_bridge hg hcf ht hnm1 hlen hdeg
    (htri m (by omega) (by omega)) (htri (m + 1) (by omega) (by omega))
    (Or.inr ⟨htri (m + 2) (by omega) (by omega), hdegLast⟩)
    _ Q r1 sM M_ge_2 has_R_Mm1 has_L_M tau st3 hentry hclean

private lemma cut_ex_ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) :
    ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

private lemma cut_ex_ivQ_ne_base {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    ivQ C r j ≠ ivP C r j ∧ ivQ C r j ≠ ivP C r (j + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd := (ivQ_dists C r j).1
    rw [h, dist_self] at hd; norm_num at hd
  · have hd := (ivQ_dists C r j).2
    rw [h, dist_self] at hd; norm_num at hd

private lemma cut_mem_deferred {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

/-- Extract the final defect from a shortened run, preserving the endpoint
and its geometric apex even when the final edge is non-triangular. -/
theorem endpoint_defect_extract_cut {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hD : m + 3 ≤ intLen C r)
    (hinv : MergedTCore C r (m + 2) m
      (insert (ivP C r (m + 3)) (insert (ivQ C r (m + 2)) Wx)) ∅ F)
    (hpD : ivP C r (m + 3) ∉ F.proc)
    (hqD : ivQ C r (m + 2) ∉ F.proc) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hdefect : (unitNbs M.X (ivP C r (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C r (m + 2)) ∧ (unitNbs M.X (ivP C r (m + 2))).card ≤ 5)
    (hWx_nb : ∀ v ∈ Wx, dist (ivP C r (m + 2)) v ≠ 1)
    (sM : Option Plane) (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ G : Frontier M,
      G.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      G.pCur = ivP C r (m + 2) ∧ G.qCur = some (ivQ C r (m + 1)) ∧
      G.sCur = none ∧ G.preSet = ∅ ∧
      ivP C r (m + 3) ∉ G.proc ∧ ivP C r (m + 3) ∉ G.charged ∧
      ivQ C r (m + 2) ∉ G.proc ∧ ivQ C r (m + 2) ∉ G.charged ∧
      (∀ v ∈ Wx, v ∉ G.charged) ∧
      unitNbs M.X G.pCur ⊆ insert (ivP C r (m + 3))
        (insert (ivQ C r (m + 2)) (G.charged ∪ G.deferred)) ∧
      FrontierCov C G (intVert C r (m + 2)) ∧
      SoundPool13 G (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M
        F.tPrev.isSome st3 false 1 P) := by
  classical
  have hext := endpoint_defect_external_le_one C r hT (j := m + 1) (by omega) htri1 hdefect
  obtain ⟨G, hgp, hgpc, hgq, hgs, _, hpre, hWx, hch, hpaid, hcov, hpool⟩ :=
    mergedTCore_extract_defect_modeled C r hT hinv hP hdeg1 htri0 htri1
      sM 1 hext hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  have hgpre : G.preSet = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨he, hn⟩ := hpre v hv
    apply hn
    simp only [Finset.mem_insert]
    rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  have hpnp : ivP C r (m + 3) ∉ G.proc := by
    rw [hgp]
    simp only [Finset.mem_insert]
    rintro (he | he | hh)
    · exact cut_ex_ivP_ne C r (by omega : m + 2 < m + 3) (by omega) he.symm
    · exact cut_ex_ivP_ne C r (by omega : m + 1 < m + 3) (by omega) he.symm
    · exact hpD hh
  have hqnp : ivQ C r (m + 2) ∉ G.proc := by
    intro hh
    rw [hgp] at hh
    simp only [Finset.mem_insert] at hh
    rcases hh with he | he | hh
    · exact (cut_ex_ivQ_ne_base C r (m + 2)).1 he
    · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := m + 2)
        (by omega) (by omega)).2.2 he.symm
    · exact hqD hh
  refine ⟨G, hgp, hgpc, hgq, hgs, hgpre, hpnp,
    hWx _ (Finset.mem_insert_self _ _), hqnp,
    hWx _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    fun v hv => hWx v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)), ?_, hcov, hpool⟩
  intro v hv
  have hnb : v ∈ unitNbs M.X (ivP C r (m + 2)) := by rwa [hgpc] at hv
  obtain ⟨hvX, hdv⟩ := Finset.mem_filter.mp hnb
  by_cases he : v = ivP C r (m + 3)
  · exact Finset.mem_insert.mpr (Or.inl he)
  by_cases hq : v = ivQ C r (m + 2)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hq))
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  by_cases hf : v ∈ runFutureSet C r (m + 3) m
  · obtain ⟨_, hp | hq'⟩ := (mem_runFutureSet_iff C r (m + 3) m).mp hf
    · obtain ⟨j, hj1, hj2, heq⟩ := hp
      have hj : j = m + 1 ∨ j = m + 2 ∨ j = m + 3 := by omega
      rcases hj with rfl | rfl | rfl
      · apply Finset.mem_union_left
        have hpch := hcov.hpPrev_ch
        rw [prev_intVert_succ] at hpch
        exact heq ▸ hpch
      · rw [heq, dist_self] at hdv; norm_num at hdv
      · exact False.elim (he heq)
    · obtain ⟨j, hj1, hj2, heq⟩ := hq'
      have hj : j = m + 1 ∨ j = m + 2 := by omega
      rcases hj with rfl | rfl
      · apply Finset.mem_union_right
        exact (cut_mem_deferred G v).mpr (Or.inr (Or.inl (by rw [hgq, heq])))
      · exact False.elim (hq heq)
  · have hvnp : v ∉ F.proc := by
      intro hp
      have hEf : ivP C r (m + 2) ∈ runFutureSet C r (m + 2) m :=
        ivP_mem_runFutureSet C r (by omega) (by omega)
      rcases mergedTCore_proc_fut hinv hp hEf (by rwa [dist_comm]) with hp | hq
      · rw [hp, hinv.hpPrev, dist_comm] at hdv
        exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.1 hdv
      · rw [hq, hinv.hqPrev, dist_comm] at hdv
        exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.1 hdv
    have hpaid0 := hinv.hcompl v hvX (by
      simp only [Finset.union_empty, Finset.mem_union]
      rintro (hw | hh)
      · rcases Finset.mem_insert.mp hw with hw | hw
        · exact he hw
        rcases Finset.mem_insert.mp hw with hw | hw
        · exact hq hw
        · exact hWx_nb v hw hdv
      · obtain ⟨hhX, hhp | hhq⟩ := (mem_runFutureSet_iff C r (m + 2) m).mp hh
        · obtain ⟨j, hj1, hj2, hj⟩ := hhp
          exact hf ((mem_runFutureSet_iff C r (m + 3) m).mpr
            ⟨hhX, Or.inl ⟨j, hj1, by omega, hj⟩⟩)
        · obtain ⟨j, hj1, hj2, hj⟩ := hhq
          exact hf ((mem_runFutureSet_iff C r (m + 3) m).mpr
            ⟨hhX, Or.inr ⟨j, hj1, by omega, hj⟩⟩)) hvnp
    exact Finset.mem_union_left _ (hpaid v hpaid0 (by rw [hgpre]; simp))


/-- Window completion from the protected, shortened clean-run interface. -/
theorem endpoint_defect_bridge_cut {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m
      (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
        (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
          (cleanWx C nodeGeom r0 rule t))) ∅ F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hpD : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ F.proc)
    (hqD : ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ F.proc) (hP : SoundPool10 F P)
    (hD : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (sM : Option Plane) (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3 false 1 P))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have het : (nodeGeom (rule.nodes[t]'ht)).tL = true ↔ isTriEdge M.X C (intVert C r (m + 2)) := by
    have hprev : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r (m + 2) := by
      rw [← intVert_last C r, ← hD, show m + 3 = m + 2 + 1 from by omega, prev_intVert_succ]
    constructor
    · intro hh
      have htri := (hg.hmatch t ht).2.2.2.2.2.2.2.1 hh
      rwa [hprev] at htri
    · intro htri
      cases he : (nodeGeom (rule.nodes[t]'ht)).tL with
      | true => rfl
      | false =>
        have hnt := (hg.hmatch t ht).2.2.2.2.2.2.2.2 he hnm1
        rw [hprev] at hnt
        exact False.elim (hnt htri)
  have hWx_nb : ∀ v ∈ cleanWx C nodeGeom r0 rule t, dist (ivP C r (m + 2)) v ≠ 1 := by
    intro v hv
    obtain ⟨_, he⟩ := mem_cleanWx_iff.mp hv
    rw [← hD] at he
    rw [he]
    have hh := dist_prev_next_ne_one C (intVert C r (m + 2 + 1))
    rw [prev_intVert_succ, next_intVert] at hh
    exact hh
  obtain ⟨A, hap, hapc, haq, has, hapre, hpn, hpc, hqn, hqc, hWc, hcover, hacov, haP⟩ :=
    endpoint_defect_extract_cut C r hT (by dsimp [r]; omega) hinv hpD hqD hP hdeg1 htri0 htri1
      hdefect hWx_nb sM hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  obtain ⟨B, hbp, hbpc, hbq, hbs, hbpre, hbpre_sub, hbcov, hbP⟩ :=
    endpoint_final_step_exact C r hT (by dsimp [r]; omega : m + 3 ≤ intLen C r) hacov haP haq has hapre
      ⟨hpn, hpc⟩ ⟨hqn, hqc⟩ hcover (nodeGeom (rule.nodes[t]'ht)).tL het
  have hjunc : intVert C r (m + 3) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hownA : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) A.proc := by
    rw [hap]
    have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc := by
      exact hown
    refine ownedBefore_succ_insert ht (kL := .p1) ?_
      (ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := m + 1) (by omega)) hown0)
    have he : m + 2 = intLen C r - 1 := by dsimp [r]; omega
    rw [he]; exact interval_p_leftP1 ht
  have hownB : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) B.proc := by
    rw [hbp]
    change OwnedBefore _ _ _ _ _ (insert (C.poly.v (intVert C r (m + 3))) A.proc)
    rw [hjunc]
    exact ownedBefore_succ_insert_junc ht hownA
  exact winInv2_finish_nonM1_std_trim hg hcf ht hnm1 rfl hownB
    (by rw [← hjunc]; exact hbcov)
    (by rw [hbq]; cases (nodeGeom (rule.nodes[t]'ht)).tL <;> rfl) hbs hbpre_sub hbP

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mem_runDeferred_iff {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨ F.rNext = some x := by
  classical
  simp [runDeferred, mem_insOpt_iff]

private lemma mx_next_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
      (ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hoff : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 ≤
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1) := by
    by_cases h : t + 1 < rule.nodes.length
    · have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h
      rw [blockOf_succ] at h1
      have h2 := intLen_pos C (cycShift (numIntervals_pos C) r0 (t + 1))
      omega
    · have ht1 : t + 1 = rule.nodes.length := by omega
      have hb : blockOf rule.la rule.nodes.length = blockOf rule.la t + 1 := by
        rw [← ht1, blockOf_succ]
      have h1 := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at h1
      omega
  show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ _))
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le
    (intLen C (cycShift (numIntervals_pos C) r0 t) + 1),
    show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) +
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 from by omega]
  exact RightEndpoint.p1 hoff

private theorem endpoint_plainW {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) :
    PlainW C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) := by
  apply plainW_of_future hg ht hnm1
  intro y hy k hk hd
  by_cases he : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)
  · obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
    have hh := dist_prev_next_ne_one C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))
    rw [show k + 2 = k + 1 + 1 from by omega, prev_intVert_succ, next_intVert] at hh
    exact False.elim (hh (by simpa only [ivP, ← he, hye] using hd))
  · exact False.elim ((deep_cleanWx_sep hcf ht hnm1
      (interval_p_leftDeep hg ht hnm1 (j := k + 1) (by omega)) hy).2.1 hd)

/-- Initialize a clean run before a final defect without imposing triangle
hypotheses on its last edge or separation from its absent apex. -/
theorem plainB_protected_clean_run_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 F : Frontier M} {P : List DP13}
    (hbase : PlainBase C nodeGeom r0 rule t F0)
    (hmid : PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) F0 1 F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool13 F P)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (r1 : Option Plane) (hr : ∀ v, r1 = some v → v ∈ F.charged ∧ v ∉ F.proc)
    (hrFar : ∀ v, r1 = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTCore C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) 2
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t)))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
            (cleanWx C nodeGeom r0 rule t))) ∅ G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) ∉ G.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) ∉ G.proc ∧
      SoundPool10 G (poolInitRunFromFrontier F.qCur.isSome false r1.isSome qe P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let D := intLen C r
  let Wx := cleanWx C nodeGeom r0 rule t
  let W := plainWint C r0 t ∪ Wx
  have hT := hg.hT_bound t ht hnm1
  have hW := endpoint_plainW hg hcf ht hnm1
  obtain ⟨qe, S, hqe, hSp, hSq, hSqn, hSr, hcov, hcompl, hownS, hPS⟩ :=
    plainB_one_clean_init hg ht hnm1 hbase hW hmid hP hown (by omega) hdeg2
      (htri 1 (by omega) (by omega)) (htri 2 (by omega) (by omega)) r1 hr
  have hfut : ∀ y ∈ runFutureSet C r D 2, y ∉ F.proc ∧ y ∉ F.charged := by
    intro y hy
    obtain ⟨hyX, hy | hy⟩ := (mem_runFutureSet_iff C r D 2).mp hy
    · obtain ⟨k, hk, hkD, rfl⟩ := hy
      have hh := plainB_deep_fresh ht hbase hmid hyX
        (interval_p_rightDeep hg ht hnm1 (j := k) (by omega) hkD)
        (hW.hp k (by omega) hkD)
        (fun i hi hj => by
          have he : i = 1 := by omega
          subst i
          exact (interval_p_p_dist_gt_one C r (j₁ := 1) (j₂ := k) (by omega) hkD).2.2.symm)
        (fun i hi => by omega)
      exact ⟨hh.1, hh.2.1⟩
    · obtain ⟨k, hk, hkD, rfl⟩ := hy
      have htk : isTriEdge M.X C (intVert C r k) := by
        change qInt (C.poly.v (intVert C r k)) (C.poly.v (C.poly.next (intVert C r k))) ∈ M.X
        rw [next_intVert]
        exact hyX
      have hh := plainB_deep_fresh ht hbase hmid hyX
        (interval_q_rightDeep hg ht hnm1 (j := k) (by omega) hkD htk)
        (hW.hq k hkD htk)
        (fun i hi hj => by
          have he : i = 1 := by omega
          subst i
          exact (interval_p_q_dist_gt_one_right C r hT (j₁ := 1) (j₂ := k) (by omega) hkD).2.2.symm)
        (fun i hi => by omega)
      exact ⟨hh.1, hh.2.1⟩
  have hWx_sep : ∀ y ∈ Wx, (∀ k, k + 2 ≤ D → dist (ivQ C r k) y ≠ 1 ∧ ivQ C r k ≠ y) ∧
      (∀ k, k ≤ D → ivP C r k ≠ y) := by
    intro y hy
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hk0 : k = 0
      · subst k
        have hA := deep_cleanWx_sep hcf ht hnm1
          (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy
        have hB := deep_cleanWx_sep hcf ht hnm1
          (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hy
        obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
        refine ⟨?_, fun he => ?_⟩
        · rw [hye]
          exact interval_phantom_apex_sep C r hT (c := 0) (by dsimp [r]; omega)
            (by rw [dist_comm, ← hye]; exact hA.1) (by rw [dist_comm, ← hye]; exact hB.1)
        · have hd := (ivQ_dists C r 0).1
          rw [he] at hd
          exact hA.2.1 hd
      · exact (deep_cleanWx_sep hcf ht hnm1
          (interval_q_leftDeep hg ht hnm1 (j := k) hk (htri k (by omega) (by dsimp [D, r] at hk; omega))) hy).2
    · obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
      rw [hye]
      exact cut_ex_ivP_ne C r (by dsimp [D, r] at hk; omega) le_rfl

  have hWx_ch : ∀ y ∈ Wx, y ∉ F.charged := by
    intro y hy hc
    obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    have hyf : y ∈ futureSelSet C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
        (blockOf rule.la (t + 1)) := by
      rw [hye]
      apply (mem_futureSelSet_iff C _ _ _ _).mpr
      exact ⟨C.mem_X _, _, hnext, .p1, by rw [blockOf_succ], mx_next_p1 ht hnext⟩
    have hyd : dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) y = 1 := by
      rw [hye]
      have he : intVert C r D = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
        dsimp [D]; rw [intVert_last, cycNext_eq_cycShift_one, cycShift_add]
      rw [← he]
      have hh := C.edge_dist_one (intVert C r D)
      rwa [next_intVert] at hh
    rcases hmid.hch y hc with hh | hh | hh | hh | hh
    · exact hbase.hjunc y hh hyf hyd
    · rw [hbase.hq_none] at hh; cases hh.1
    · exact hh.2 (Finset.mem_union_right _ hy)
    · obtain ⟨k, hk, he⟩ := hh
      exact (hWx_sep y hy).2 k (by dsimp [D]; omega) he.symm
    · obtain ⟨k, hk, _⟩ := hh; omega
  have hq1nc : ivQ C r 1 ∉ F.charged := by
    have hh := plainB_step_core hg ht hnm1 hbase hW (k := 0) (by omega) hmid
      (fun _ _ => (ivQ_succ_dist_ge_one C r hT (j := 0) (by dsimp [r]; omega)).2)
    exact (hh.2.2.2.2.2.1 (htri 1 (by omega) (by omega))).2.1
  have hch0 : initStep1Charged F S.qNew false r1.isSome =
      insert S.qNew (insert F.pCur (insOpt F.qCur F.charged)) := by
    unfold initStep1Charged
    rw [hmid.hs]
    cases r1 <;> rfl
  have hclosed : ∀ v, (v = S.qNew ∨ v = F.pCur ∨ F.qCur = some v ∨ v ∈ F.charged) →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    by_cases hr0 : S.r1 = some v
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))))
    · apply Finset.mem_union_left
      change v ∈ initStep1Charged F S.qNew false r1.isSome \ insOpt S.r1 ∅
      rw [hch0]
      exact Finset.mem_sdiff.mpr ⟨by simpa only [Finset.mem_insert, mem_insOpt_iff] using hv,
        by simpa only [mem_insOpt_iff, Finset.notMem_empty, or_false] using hr0⟩
  have hclosed_proc : ∀ v, (v = S.qNew ∨ v = F.pCur) → v ∈ S.nextFrontier.charged := by
    intro v hv
    have hh := hclosed v (hv.elim Or.inl (Or.inr ∘ Or.inl))
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hh
    · rcases (mem_runDeferred_iff S.nextFrontier v).mp hh with he | he | he | he | he | he
      · rcases hv with rfl | rfl
        · exact False.elim (S.hp1_fresh.2.2.1 he.symm)
        · exact False.elim (S.hp1_fresh.1 (by change F.pCur = S.p1 at he; rw [← he]; exact F.hp_mem))
      · rcases hv with rfl | rfl
        · exact False.elim (S.hq1_fresh.2.2.2.1 he.symm)
        · exact False.elim (S.hq1_fresh.1 (by change F.pCur = S.q1 at he; rw [← he]; exact F.hp_mem))
      · cases he
      · cases he
      · have hrC := (hr v (hSr ▸ he)).1
        rcases hv with rfl | rfl
        · exact False.elim (hq1nc (hSqn ▸ hrC))
        · exact False.elim (F.hp_not_ch hrC)
      · cases he
  have hWred : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r D 2 ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases mem_plainWint.mp hv with ⟨k, hkD, rfl⟩ | ⟨k, hkD, htk, rfl⟩
      · by_cases hk : 2 < k
        · exact Or.inl (Finset.mem_union_right _ (ivP_mem_runFutureSet C r hk hkD))
        have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hc with rfl | rfl | rfl
        · apply Or.inr ∘ Or.inr
          apply hclosed
          right; right; right
          have hh := hmid.hcov.hpPrev_ch
          simpa only [prev_intVert_succ] using hh
        · exact Or.inr (Or.inr (hclosed _ (Or.inr (Or.inl hmid.hcov.hpCur.symm))))
        · exact Or.inr (Or.inl (by have hh : S.p1 ∈ S.nextFrontier.proc := S.nextFrontier.hp_mem; rw [hSp] at hh; exact hh))
      · by_cases hk : 2 < k
        · exact Or.inl (Finset.mem_union_right _ (ivQ_mem_runFutureSet C r hk hkD htk))
        have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inr (hclosed _ (Or.inr (Or.inr (Or.inl (hmid.hq_some 0 rfl htk))))))
        · exact Or.inr (Or.inr (hclosed _ (Or.inl hSqn.symm)))
        · exact Or.inr (Or.inl (by have hh : S.q1 ∈ S.nextFrontier.proc := S.nextFrontier.hq_mem; rw [hSq] at hh; exact hh))
    · exact Or.inl (Finset.mem_union_left _ hv)
  have hnbs : unitNbs M.X S.p1 ⊆ insert (ivP C r 3) (insert S.q1 S.nextFrontier.charged) := by
    have hh := (deg4_tri_tri_unitNbs C (intVert C r 2) hdeg2
      (by rw [prev_intVert_succ]; exact htri 1 (by omega) (by omega)) (htri 2 (by omega) (by omega))).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh
    intro v hv
    rw [hSp] at hv
    rw [hh] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with he | he | he | he
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hclosed_proc v (Or.inr (he.trans hmid.hcov.hpCur.symm))))
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hclosed_proc v (Or.inl (he.trans hSqn.symm))))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (he.trans hSq.symm)))
  let Z := insert (ivP C r D) (insert (ivQ C r (D - 1)) Wx)
  have hD5 : 5 ≤ D := hD
  have hshort : runFutureSet C r (D - 1) 2 ⊆ runFutureSet C r D 2 := by
    intro y hy
    obtain ⟨hyX, hp | hq⟩ := (mem_runFutureSet_iff C r (D - 1) 2).mp hy
    · obtain ⟨j, hj, hjE, he⟩ := hp
      exact (mem_runFutureSet_iff C r D 2).mpr ⟨hyX, Or.inl ⟨j, hj, by omega, he⟩⟩
    · obtain ⟨j, hj, hjE, he⟩ := hq
      exact (mem_runFutureSet_iff C r D 2).mpr ⟨hyX, Or.inr ⟨j, hj, by omega, he⟩⟩
  have hZactual : ∀ y ∈ Z, y ∈ M.X → y ∈ Wx ∨ y ∈ runFutureSet C r D 2 := by
    intro y hy hyX
    rcases Finset.mem_insert.mp hy with he | hy
    · right
      exact (mem_runFutureSet_iff C r D 2).mpr ⟨hyX, Or.inl ⟨D, by omega, le_rfl, he⟩⟩
    rcases Finset.mem_insert.mp hy with he | hy
    · right
      exact (mem_runFutureSet_iff C r D 2).mpr ⟨hyX, Or.inr ⟨D - 1, by omega, by omega, he⟩⟩
    · exact Or.inl hy
  have hZch : ∀ y ∈ Z, y ∉ F.charged := by
    intro y hy hc
    rcases hZactual y hy (F.hcharged_sub hc) with hy | hy
    · exact hWx_ch y hy hc
    · exact (hfut y hy).2 hc
  have hZsep : ∀ y ∈ Z,
      (∀ k, k + 2 ≤ D - 1 → dist (ivQ C r k) y ≠ 1 ∧ ivQ C r k ≠ y) ∧
      (∀ k, k ≤ D - 1 → ivP C r k ≠ y) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine ⟨fun k hk => ?_, fun k hk => cut_ex_ivP_ne C r (by omega) (by dsimp [D]; omega)⟩
      exact (interval_p_q_dist_gt_one_left C r hT (j₁ := k) (j₂ := D)
        (by omega) le_rfl).2
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · exact (interval_q_q_dist_gt_one C r hT (j₁ := k) (j₂ := D - 1)
          (by omega) (by dsimp [D]; omega)).2
      · by_cases he : k = D - 1
        · rw [he]; exact (cut_ex_ivQ_ne_base C r (D - 1)).1.symm
        · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := k) (j₂ := D - 1)
            (by omega) (by dsimp [D]; omega)).2.2
    · exact ⟨fun k hk => (hWx_sep y hy).1 k (by omega),
        fun k hk => (hWx_sep y hy).2 k (by omega)⟩
  have hreduce : ∀ v ∈ W, v ∈ Z ∪ runFutureSet C r (D - 1) 2 ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rcases hWred v hv with hv | hv
    · left
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
      obtain ⟨hvX, hp | hq⟩ := (mem_runFutureSet_iff C r D 2).mp hv
      · obtain ⟨j, hj, hjD, he⟩ := hp
        by_cases hjE : j = D
        · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl (by simpa only [hjE] using he)))
        · exact Finset.mem_union_right _ ((mem_runFutureSet_iff C r (D - 1) 2).mpr
            ⟨hvX, Or.inl ⟨j, hj, by omega, he⟩⟩)
      · obtain ⟨j, hj, hjD, he⟩ := hq
        by_cases hjE : j = D - 1
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_insert.mpr (Or.inl (by simpa only [hjE] using he))))
        · exact Finset.mem_union_right _ ((mem_runFutureSet_iff C r (D - 1) 2).mpr
            ⟨hvX, Or.inr ⟨j, hj, by omega, he⟩⟩)
    · exact Or.inr hv
  have hcore := mergedTCore_of_endpoint_init C r hT (E := D - 1) (j := 0) (by omega) (by dsimp [D]; omega)
    S hmid.hcov hmid.hpre hmid.hs hSp hSq hSqn
    (fun k hk0 hk => htri k (by omega) (by dsimp [D, r] at hk hD5; omega)) hcov hcompl hreduce hnbs
    (fun y hy => hfut y (hshort hy))
    (fun v hv => ⟨fun hvW => hZch v hvW (hr v (hSr ▸ hv)).1,
      fun hvf => (hfut v (hshort hvf)).2 (hr v (hSr ▸ hv)).1, hrFar v (hSr ▸ hv)⟩) hZsep hZch
  have hpDnp : ivP C r D ∉ S.nextFrontier.proc := by
    intro hh
    change ivP C r D ∈ insert S.p1 (insert S.q1 F.proc) at hh
    rcases Finset.mem_insert.mp hh with he | hh
    · exact cut_ex_ivP_ne C r (by omega : 2 < D) (by dsimp [D]; omega) (he.trans hSp).symm
    rcases Finset.mem_insert.mp hh with he | hh
    · exact (interval_p_q_dist_gt_one_left C r hT (j₁ := 2) (j₂ := D)
        (by omega) le_rfl).2.2 (he.trans hSq).symm
    · exact (hfut _ (ivP_mem_runFutureSet C r (by omega) le_rfl)).1 hh
  have hqDnp : ivQ C r (D - 1) ∉ S.nextFrontier.proc := by
    intro hh
    have hx := S.nextFrontier.hproc_sub hh
    change ivQ C r (D - 1) ∈ insert S.p1 (insert S.q1 F.proc) at hh
    rcases Finset.mem_insert.mp hh with he | hh
    · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := 2) (j₂ := D - 1)
        (by omega) (by dsimp [D]; omega)).2.2 (he.trans hSp).symm
    rcases Finset.mem_insert.mp hh with he | hh
    · exact (interval_q_q_dist_gt_one C r hT (j₁ := 2) (j₂ := D - 1)
        (by omega) (by dsimp [D]; omega)).2.2 (he.trans hSq).symm
    · exact (hfut _ ((mem_runFutureSet_iff C r D 2).mpr
        ⟨hx, Or.inr ⟨D - 1, by omega, by omega, rfl⟩⟩)).1 hh
  exact ⟨qe, S.nextFrontier, hqe, hSr, rfl, rfl, rfl, hcore, hownS, hpDnp, hqDnp, hPS⟩

/-- Exact standard endpoint prefix and protected clean-run entry, for both
triangular and non-triangular final edges. -/
theorem endpoint_std_protected_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      4 + (if et0 then 1 else 0))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTCore C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) 2
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t)))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
            (cleanWx C nodeGeom r0 rule t))) ∅ G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) ∉ G.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) ∉ G.proc ∧
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 F.qCur.isSome (F.qCur.isSome && et0) P)) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let e : ℕ → Bool := fun k => decide (isTriEdge M.X C (intVert C r k))
  have he : ∀ k, k < intLen C r → (e k = true ↔ isTriEdge M.X C (intVert C r k)) := by
    intro k _; simp [e]
  have he0 : e 0 = et0 := by
    cases het : et0 with
    | false =>
      have hnt := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0.trans het) hnm1
      simpa only [intVert_zero, e, decide_eq_false_iff_not] using hnt
    | true =>
      have htr := (hg.hmatch t ht).2.2.2.2.2.1 (ht0.trans het)
      simpa only [intVert_zero, e, decide_eq_true_eq] using htr
  have he1 : e 1 = true := (he 1 (by dsimp [r]; omega)).mpr (htri 1 (by omega) (by omega))
  obtain ⟨F1, hm, ho, hP1⟩ := left_defect_step0_std hg ht hnm1 (by omega) hpre hP hs
    F.qCur.isSome rfl (endpoint_plainW hg hcf ht hnm1) he 1
    (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by dsimp [r]; omega)
      (by rw [Nat.zero_add, he0, he1]; cases et0 <;> simpa using hdeg1))
  have hbase : ∃ B : Frontier M, PlainBase C nodeGeom r0 rule t B ∧
      PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1 := by
    cases het : et0 with
    | false => exact plainBase_of_std_nt_prefix hg ht hnm1 (ht0.trans het) (by omega) hpre hm
    | true =>
      exact plainBase_of_std_tri_prefix hpre
        ((he 0 (by dsimp [r]; omega)).mp (he0.trans het)) hm
  obtain ⟨B, hb, hmB⟩ := hbase
  obtain ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hown, hpD, hqD, hPG⟩ :=
    plainB_protected_clean_run_entry hg hcf ht hnm1 hb hmB ho hP1 hD hdeg2 htri r1
      (fun v hv => plainB_initial_flank_reserved hg hcf ht hnm1 hb hmB (by omega)
        (htri 2 (by omega) (by omega)) (hr v hv).1)
      (fun v hv => (hr v hv).2)
  have hq1 : F1.qCur.isSome = et0 := by
    cases het : et0 with
    | false =>
      cases hh : F1.qCur with
      | none => rfl
      | some q =>
        have htr := (hm.hcov.hq_tri q hh).1
        rw [prev_intVert_succ] at htr
        have hh0 := (he 0 (by dsimp [r]; omega)).mpr htr
        rw [he0, het] at hh0
        cases hh0
    | true =>
      rw [hm.hq_some 0 rfl ((he 0 (by dsimp [r]; omega)).mp (he0.trans het))]
      rfl
  refine ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hown, hpD, hqD, ?_⟩
  simpa only [hq1, Nat.zero_add, he0] using hPG

/-- All four standard-entry long double-defect families, with the certified
clean strip supplied as an invariant-and-pool transformer. The last edge can
be triangular or non-triangular. -/
theorem double_defect_std_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      4 + (if et0 then 1 else 0))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) 2
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ G →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc →
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ G.proc →
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ G.proc →
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 F.qCur.isSome (F.qCur.isSome && et0) P)) →
      ∃ H : RunFrontier M,
        MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ H ∧
        OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) H.proc ∧
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ H.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ H.proc ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨qe, G, hqe, hrG, htG, hsG, hnG, hiG, hoG, hpG, hqG, hPG⟩ :=
    endpoint_std_protected_entry hg hcf ht hnm1 et0 ht0 hD hdeg1 hdeg2 htri hpre hP hs r1 hr
  rw [← hlen] at hiG hpG hqG
  rw [show m + 3 - 1 = m + 2 from by omega] at hiG hqG
  obtain ⟨H, hiH, hoH, hpH, hqH, hPH, htH, hsH, hrH, hSM⟩ :=
    hclean qe G hqe hrG htG hsG hnG hiG hoG hpG hqG hPG
  obtain ⟨B, hB, hPB, hWB⟩ := endpoint_defect_bridge_cut hg hcf ht hnm1 hiH hoH hpH hqH hPH
    hlen hdeg (htri m (by omega) (by omega)) (htri (m + 1) (by omega) (by omega))
    hdefect sM hSM M_ge_2 has_R_Mm1 has_L_M st3 (by rwa [htH]) (by rwa [htH])
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- M1 entry into either long non-triangular-start double-defect family,
with the exact close-and-charge preparation and either final edge flag. -/
theorem double_defect_m1_nt_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) 2
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ G →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc →
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ G.proc →
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ G.proc →
      SoundPool10 G (poolInitRunFromFrontier false false r1.isSome qe
        (poolStepPlain13 1 false false false
          (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))) →
      ∃ H : RunFrontier M,
        MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ H ∧
        OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) H.proc ∧
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ H.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ H.proc ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, hq, hs, hpre, hPF⟩ := ant_from_m1_prepare_exact hg hcf ht hnm1 ht0 hcov hP hinv
  apply double_defect_std_clean_bridge hg hcf ht hnm1 false ht0 hD
    (by simpa using hdeg1) hdeg2 htri hpre hPF hs r1 sM hr hlen hdeg hdefect
    Q M_ge_2 has_R_Mm1 has_L_M tau st3
  intro qe G hqe hrG htG hsG hnG hiG hoG hpG hqG hPG
  apply hclean qe G hqe hrG htG hsG hnG hiG hoG hpG hqG
  simpa only [hq, Option.isSome_none, Bool.and_false] using hPG

/-- The unchanged plain-step pool permits old neighbors of a new apex
when their coverage is already recorded in the incoming prepaid set. -/
theorem stepPlain_paid_apex {M : MinimalCounterexample19_72} {F : Frontier M} {dp : DP13}
    (hsNone : F.sCur = none)
    (pNext : Plane) (hpN_X : pNext ∈ M.X) (hpN_not_proc : pNext ∉ F.proc) (hpN_not_ch : pNext ∉ F.charged)
    (hpN_only_p : ∀ x ∈ F.proc, dist x pNext = 1 → x = F.pCur)
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ F.charged)
    (ext_next : Nat) (hpN_ext : (unitNbs M.X pNext ∩ (F.charged \ Sw)).card ≤ ext_next)
    (qNext : Option Plane)
    (edge_is_tri prev_q_alive merge_q : Bool)
    (htri : qNext.isSome = edge_is_tri)
    (hprevq : F.qCur.isSome = prev_q_alive)
    (hmerge_eq : merge_q = true → F.qCur = qNext)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext)
    (hqOld_dist_pN : merge_q = false → ∀ q, F.qCur = some q → dist pNext q ≠ 1)
    (hqN_sub : ∀ q', qNext = some q' →
      q' ∈ M.X ∧ q' ∉ insert pNext F.proc ∧ q' ≠ F.pCur ∧
      (merge_q = false → q' ∉ F.charged ∧ (∀ q, F.qCur = some q → q' ≠ q) ∧
        (∀ x ∈ F.proc, dist x q' = 1 → x = F.pCur ∨ q' ∈ F.preSet)))
    (hdp : SoundDP13 F dp) :
    let ch0 : Finset Plane := F.charged \ Sw
    let chNext : Finset Plane :=
      insert F.pCur (if merge_q then ch0 else match F.qCur with | some q => insert q ch0 | none => ch0)
    SoundDP13
      { proc := insert pNext F.proc
        hproc_sub := Finset.insert_subset hpN_X F.hproc_sub
        charged := chNext
        hcharged_sub := by
          have hch0 : ch0 ⊆ M.X := Finset.sdiff_subset.trans F.hcharged_sub
          refine Finset.insert_subset (F.hproc_sub F.hp_mem) ?_
          cases merge_q with
          | true => exact hch0
          | false =>
            cases hq : F.qCur with
            | none => exact hch0
            | some q => exact Finset.insert_subset (F.hq_sub q hq).1 hch0
        pCur := pNext
        hp_mem := Finset.mem_insert_self pNext F.proc
        hp_not_ch := by
          have hpN_not_ch0 : pNext ∉ ch0 := fun h => hpN_not_ch (Finset.mem_sdiff.mp h).1
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨fun h => hpN_not_proc (h ▸ F.hp_mem), ?_⟩
          cases merge_q with
          | true => exact hpN_not_ch0
          | false =>
            cases hq : F.qCur with
            | none => exact hpN_not_ch0
            | some q =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨(hqOld_not_pN q hq).symm, hpN_not_ch0⟩
        qCur := qNext
        sCur := none
        hq_sub := fun q' hq' => by
          have hinfo := hqN_sub q' hq'
          refine ⟨hinfo.1, hinfo.2.1, ?_⟩
          simp only [chNext, Finset.mem_insert]; push Not
          refine ⟨hinfo.2.2.1, ?_⟩
          cases hm : merge_q with
          | true =>
            have heq := (hmerge_eq hm).trans hq'
            exact fun h => (F.hq_sub q' heq).2.2 (Finset.mem_sdiff.mp h).1
          | false =>
            have hnf := hinfo.2.2.2 hm
            have hnf0 : q' ∉ ch0 := fun h => hnf.1 (Finset.mem_sdiff.mp h).1
            cases hq : F.qCur with
            | none => exact hnf0
            | some q =>
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; push Not
              exact ⟨hnf.2.1 q hq, hnf0⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h
        preSet := Sw }
      (dp.stepPlain ext_next edge_is_tri prev_q_alive merge_q) := by
  classical
  have hdp0 : SoundDP13 F dp.closeS := by
    convert hdp.closeS using 1
    cases F
    simp_all
  intro ch0 chNext s' hgt
  rw [DP13.stepPlain, DP13.get_ofFn] at hgt ⊢
  set d0 := dp.closeS
  set evalSB : State13 × Bool → Int := fun sb =>
    let (t, sc) := DP13.stepPlainEdge sb.1 (d0.get sb.1) ext_next edge_is_tri prev_q_alive merge_q sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp_n⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt ⊢
  dsimp only [evalSB] at hgt ⊢
  set res := DP13.stepPlainEdge s (d0.get s) ext_next edge_is_tri prev_q_alive merge_q xp_n with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne
    have hf : (res.1 == s') = false := Bool.eq_false_iff.mpr hne
    simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  -- Unpack `stepPlainEdge`: since `NEG < res.2`, the guard `v ≤ NEG || (s.xp && xp_n)` must be false!
  have hguard : (d0.get s ≤ NEG || (s.xp && xp_n)) = false := by
    by_contra hg
    have ht : (d0.get s ≤ NEG || (s.xp && xp_n)) = true := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, DP13.stepPlainEdge, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  have hguard_parts : ¬(d0.get s ≤ NEG) ∧ (s.xp && xp_n) = false := by
    rw [Bool.or_eq_false_iff] at hguard
    exact ⟨of_decide_eq_false hguard.1, hguard.2⟩
  have hv_gt : NEG < d0.get s := lt_of_not_ge hguard_parts.1
  have hno_adj : (s.xp && xp_n) = false := hguard_parts.2
  -- Extract concrete `T ⊆ F.proc` and `pre ⊆ openNbPlane M.X T` realizing `s` on `F`:
  obtain ⟨T, preRaw, hsub, hpreRaw, hind, hneT, hxp, hcpRaw, hcqRaw, _, hpreSetRaw, hscRaw⟩ := hdp0 s hv_gt
  let pre : Finset Plane := preRaw ∪ (openNbPlane M.X T ∩ Sw)
  have hpre : pre ⊆ openNbPlane M.X T := Finset.union_subset hpreRaw Finset.inter_subset_left
  have hcp : F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre :=
    fun h => (hcpRaw h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hcq : ∀ q, F.qCur = some q → q ∈ openNbPlane M.X T → s.cq = true ∨ q ∈ pre :=
    fun q hq h => (hcqRaw q hq h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hsc_eq_nb : openNbPlane M.X T ∩ (ch0 ∪ pre) = openNbPlane M.X T ∩ (F.charged ∪ preRaw) := by
    ext v; simp only [ch0, pre, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, (⟨hc, _⟩ | hp | ⟨_, hw⟩)⟩
      · exact ⟨hv, Or.inl hc⟩
      · exact ⟨hv, Or.inr hp⟩
      · exact ⟨hv, Or.inl (hSw_sub hw)⟩
    · rintro ⟨hv, hc | hp⟩
      · by_cases hw : v ∈ Sw
        · exact ⟨hv, Or.inr (Or.inr ⟨hv, hw⟩)⟩
        · exact ⟨hv, Or.inl ⟨hc, hw⟩⟩
      · exact ⟨hv, Or.inr (Or.inl hp)⟩
  have hsc : d0.get s ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) := by
    rw [hsc_eq_nb]; exact hscRaw
  have hpN_not_T : pNext ∉ T := fun h => hpN_not_proc (hsub h)
  -- Express `res` explicitly without the `if` guard:
  have hres_eq :
      res =
        let sc1 : Int := d0.get s + (if xp_n then W_S + (ext_next : Int) * W_N else 0)
        let sc2 : Int := sc1 + (if !s.xp && (s.cp || xp_n) then W_N else 0)
        let sc3 : Int := sc2 + (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0)
        let new_cp : Bool := s.xp
        let new_cq : Bool :=
          if merge_q then (s.cq || s.xp || xp_n)
          else if edge_is_tri then (s.xp || xp_n)
          else false
        let new_ne : Bool := s.ne || xp_n
        let t' : State13 :=
          if !new_ne then .empty
          else if xp_n then .on new_cq false
          else .off new_cp new_cq false
        (t', sc3) := by
    simp only [hres_def, DP13.stepPlainEdge, hguard, Bool.false_eq_true, ↓reduceIte]
  -- Define `T' := if xp_n then insert pNext T else T` and `pre' := pre \ T'`!
  let T' : Finset Plane := if xp_n then insert pNext T else T
  let pre' : Finset Plane := pre \ T'
  have hT_sub_T' : T ⊆ T' := by
    cases hxn : xp_n <;> simp [T', hxn, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hvnb := hpre hv.1
    simp only [openNbPlane, Finset.mem_filter] at hvnb ⊢
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := hvnb
    exact ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hT'_sub : T' ⊆ insert pNext F.proc := by
    cases xp_n with
    | false => exact hsub.trans (Finset.subset_insert pNext F.proc)
    | true => exact Finset.insert_subset_insert pNext hsub
  have hT'_ind : IsIndepPlane T' := by
    cases hxn : xp_n with
    | false => simpa [T', hxn] using hind
    | true =>
      have hsxp_f : s.xp = false := by rw [hxn, Bool.and_true] at hno_adj; exact hno_adj
      have hp_not_T : F.pCur ∉ T := fun hpT => by have := hxp.mp hpT; simp [hsxp_f] at this
      intro x hx y hy hxy hdist1
      simp only [T', hxn, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact hxy rfl
      · have hyeq := hpN_only_p y (hsub hyT) (by rw [dist_comm]; exact hdist1)
        exact hp_not_T (hyeq ▸ hyT)
      · have hxeq := hpN_only_p x (hsub hxT) hdist1
        exact hp_not_T (hxeq ▸ hxT)
      · exact hind hxT hyT hxy hdist1
  -- Extract field properties of `s' = res.1`!
  have hs'_fields :
      (s'.ne = (s.ne || xp_n)) ∧
      (s'.xp = xp_n) ∧
      (s'.cp = if xp_n then false else if s.ne then s.xp else false) ∧
      (s'.cq = if !(s.ne || xp_n) then false else
        if merge_q then (s.cq || s.xp || xp_n) else if edge_is_tri then (s.xp || xp_n) else false) := by
    rw [← hs'_eq, hres_eq]
    dsimp only
    cases hne_b : s.ne <;> cases hxn : xp_n <;>
      simp [State13.ne, State13.xp, State13.cp, State13.cq]
  have hs_empty_xp : s.ne = false → s.xp = false ∧ s.cp = false ∧ s.cq = false := by
    intro hf; cases s <;> simp_all [State13.ne, State13.xp, State13.cp, State13.cq]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro hne'
    rw [hs'_fields.1] at hne'
    cases hxn : xp_n with
    | true => simp [T', hxn]
    | false =>
      rw [hxn, Bool.or_false] at hne'
      simpa [T', hxn] using hneT hne'
  have hT'_xp : pNext ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]
    cases hxn : xp_n <;> simp [T', hxn, hpN_not_T]
  have hT'_cp : pNext ∈ openNbPlane M.X T' → s'.cp = true ∨ pNext ∈ pre' := by
    intro hmem
    left
    simp only [openNbPlane, Finset.mem_filter] at hmem
    obtain ⟨_, hpN_not_T', x, hxT', hdxpN⟩ := hmem
    have hxn_f : xp_n = false := by
      cases hxn : xp_n with
      | false => rfl
      | true => exact absurd (by simp [T', hxn]) hpN_not_T'
    have hxT : x ∈ T := by simpa [T', hxn_f] using hxT'
    have hxeq := hpN_only_p x (hsub hxT) hdxpN
    have hp_in_T : F.pCur ∈ T := hxeq ▸ hxT
    have hsxp_t : s.xp = true := hxp.mp hp_in_T
    have hsne_t : s.ne = true := by cases s <;> simp_all [State13.xp, State13.ne]
    rw [hs'_fields.2.2.1, hxn_f, hsne_t, hsxp_t]; rfl
  have hT'_cq : ∀ q', qNext = some q' → q' ∈ openNbPlane M.X T' → s'.cq = true ∨ q' ∈ pre' := by
    intro q' hq' hmem
    simp only [openNbPlane, Finset.mem_filter] at hmem
    obtain ⟨hq'X, hq'_not_T', x, hxT', hdxq'⟩ := hmem
    by_cases hqpre : q' ∈ pre
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hqpre, hq'_not_T'⟩)
    have hq_only : merge_q = false → ∀ x ∈ T, dist x q' = 1 → x = F.pCur := by
      intro hm x hx hd
      rcases (hqN_sub q' hq').2.2.2 hm |>.2.2 x (hsub hx) hd with he | hp
      · exact he
      by_contra hne
      apply hqpre
      apply Finset.mem_union_left
      apply hpreSetRaw q' hp
      apply Finset.mem_filter.mpr
      exact ⟨hq'X, fun h => hq'_not_T' (hT_sub_T' (Finset.mem_erase.mp h).2),
        x, Finset.mem_erase.mpr ⟨hne, hx⟩, hd⟩
    left
    have hne_or : (s.ne || xp_n) = true := by
      cases hxn : xp_n with
      | true => simp
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        cases hsne : s.ne with
        | true => simp
        | false =>
          have hsf := hs_empty_xp hsne
          cases hm : merge_q with
          | true =>
            have hqOld : F.qCur = some q' := (hmerge_eq hm).trans hq'
            have hq_nb : q' ∈ openNbPlane M.X T := by
              simp only [openNbPlane, Finset.mem_filter]
              exact ⟨hq'X, fun h => (F.hq_sub q' hqOld).2.1 (hsub h), x, hxT, hdxq'⟩
            have hcqt := (hcq q' hqOld hq_nb).resolve_right hqpre
            simp [hsf.2.2] at hcqt
          | false =>
            have hxeq := hq_only hm x hxT hdxq'
            have hsxpt := hxp.mp (hxeq ▸ hxT)
            simp [hsf.1] at hsxpt
    rw [hs'_fields.2.2.2]
    simp only [hne_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hm : merge_q with
    | true =>
      simp only [↓reduceIte]
      cases hxn : xp_n with
      | true => simp
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        have hqOld : F.qCur = some q' := (hmerge_eq hm).trans hq'
        have hq_nb : q' ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hq'X, fun h => (F.hq_sub q' hqOld).2.1 (hsub h), x, hxT, hdxq'⟩
        have hcqt := (hcq q' hqOld hq_nb).resolve_right hqpre
        simp [hcqt]
    | false =>
      have hedg : edge_is_tri = true := by rw [← htri, hq']; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hedg]
      cases hxn : xp_n with
      | true => simp
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        have hxeq := hq_only hm x hxT hdxq'
        have hsxpt := hxp.mp (hxeq ▸ hxT)
        simp [hsxpt]
  -- Score accounting: bound `|(openNbPlane M.X T' ∩ (chNext ∪ pre'))|`!
  have hnb_ch : ((openNbPlane M.X T' ∩ (ch0 ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) + (if xp_n then (ext_next : Int) else 0) := by
    cases hxn : xp_n with
    | false =>
      have hsub_f : openNbPlane M.X T' ∩ (ch0 ∪ pre') ⊆ openNbPlane M.X T ∩ (ch0 ∪ pre) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union] at hv
        refine Finset.mem_inter.mpr ⟨by simpa [T', hxn] using hv.1, ?_⟩
        rcases hv.2 with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact_mod_cast Finset.card_le_card hsub_f
    | true =>
      simp only [↓reduceIte]
      have hsub_ch : openNbPlane M.X T' ∩ (ch0 ∪ pre') ⊆
          (openNbPlane M.X T ∩ (ch0 ∪ pre)) ∪ (unitNbs M.X pNext ∩ ch0) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union] at hv
        rcases hv.2 with hvCh | hvPre'
        · simp only [openNbPlane, Finset.mem_filter] at hv
          obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := hv.1
          simp only [T', hxn, ↓reduceIte, Finset.mem_insert] at hxT' hv_not_T'
          rcases hxT' with rfl | hxT
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩)
          · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ hvCh⟩)
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨hvX, fun h => hv_not_T' (Or.inr h), x, hxT, hdxv⟩
        · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvPre').1
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
      have hc := le_trans (Finset.card_le_card hsub_ch) (Finset.card_union_le _ _)
      exact_mod_cast le_trans hc (Nat.add_le_add_left hpN_ext _)
  -- Step-2: inserting `F.pCur` and (if `!merge_q` & `F.qCur = some q`) `q` into `F.charged ∪ pre'`:
  have hp_add : (if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then (1 : Int) else 0) ≤
      if !s.xp && (s.cp || xp_n) then 1 else 0 := by
    by_cases hpnb : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre'
    · simp only [hpnb]
      have hpnb1 := hpnb.1
      simp only [openNbPlane, Finset.mem_filter] at hpnb1
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := hpnb1
      have hp_not_pre : F.pCur ∉ pre := fun h => hpnb.2 (Finset.mem_sdiff.mpr ⟨h, hp_not_T'⟩)
      have hp_not_T : F.pCur ∉ T := fun hpT => hp_not_T' (hT_sub_T' hpT)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with
        | false => rfl
        | true => exact absurd (hxp.mpr h) hp_not_T
      cases hxn : xp_n with
      | true => simp [hsxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hxn] using hxT'
        have hpnbT : F.pCur ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]; exact ⟨hpX, hp_not_T, x, hxT, hdxp⟩
        have hscpt := (hcp hpnbT).resolve_right hp_not_pre
        simp [hsxp_f, hscpt]
    · simp only [hpnb]
      cases (!s.xp && (s.cp || xp_n)) <;> decide
  have hq_add : (match F.qCur with
      | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then (1 : Int) else 0
      | none => 0) ≤
      if !merge_q && prev_q_alive && (s.cq || s.xp) then 1 else 0 := by
    cases hq : F.qCur with
    | none =>
      dsimp only; cases (!merge_q && prev_q_alive && (s.cq || s.xp)) <;> decide
    | some q =>
      have hpa_t : prev_q_alive = true := by rw [← hprevq, hq]; rfl
      cases hm : merge_q with
      | true => simp
      | false =>
        by_cases hqnb : q ∈ openNbPlane M.X T' ∧ q ∉ pre'
        · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hqnb, hpa_t]
          have hqnb1 := hqnb.1
          simp only [openNbPlane, Finset.mem_filter] at hqnb1
          obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := hqnb1
          have hq_not_pre : q ∉ pre := fun h => hqnb.2 (Finset.mem_sdiff.mpr ⟨h, hq_not_T'⟩)
          have hxT : x ∈ T := by
            cases hxn : xp_n with
            | false => simpa [T', hxn] using hxT'
            | true =>
              simp only [T', hxn, ↓reduceIte, Finset.mem_insert] at hxT'
              rcases hxT' with rfl | hxT
              · exact absurd hdxq (hqOld_dist_pN hm q hq)
              · exact hxT
          have hqnbT : q ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨hqX, fun h => (F.hq_sub q hq).2.1 (hsub h), x, hxT, hdxq⟩
          have hcqt := (hcq q hq hqnbT).resolve_right hq_not_pre
          simp [hcqt]
        · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hqnb, hpa_t]
          cases (s.cq || s.xp) <;> decide
  have hch_tot : ((openNbPlane M.X T' ∩ (chNext ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch0 ∪ pre')).card : Int) +
      (if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then (1 : Int) else 0) +
      (match F.qCur with
        | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then (1 : Int) else 0
        | none => 0) := by
    let Pset : Finset Plane := if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then {F.pCur} else ∅
    let Qset : Finset Plane := match F.qCur with
      | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then {q} else ∅
      | none => ∅
    have hsub_c : openNbPlane M.X T' ∩ (chNext ∪ pre') ⊆
        (openNbPlane M.X T' ∩ (ch0 ∪ pre')) ∪ (Pset ∪ Qset) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · by_cases hvp : v ∈ pre'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
        · simp only [chNext, Finset.mem_insert] at hvCh
          rcases hvCh with rfl | hvCh'
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Pset, hvNb, hvp]))
          · cases hm : merge_q with
            | true =>
              simp only [hm, ↓reduceIte] at hvCh'
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh'⟩)
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at hvCh'
              cases hq : F.qCur with
              | none =>
                rw [hq] at hvCh'
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh'⟩)
              | some q =>
                rw [hq, Finset.mem_insert] at hvCh'
                rcases hvCh' with rfl | hvCh''
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Qset, hq, hm, hvNb, hvp]))
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh''⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
    have hc1 := Finset.card_le_card hsub_c
    have hc2 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch0 ∪ pre')) (Pset ∪ Qset)
    have hc3 := Finset.card_union_le Pset Qset
    have hPc : (Pset.card : Int) = if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then 1 else 0 := by
      by_cases h : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' <;> simp [Pset, h]
    have hQc : (Qset.card : Int) = match F.qCur with
        | some q => if !merge_q && decide (q ∈ openNbPlane M.X T' ∧ q ∉ pre') then 1 else 0
        | none => 0 := by
      cases hq : F.qCur with
      | none => simp [Qset, hq]
      | some q =>
        by_cases h : merge_q = false ∧ q ∈ openNbPlane M.X T' ∧ q ∉ pre' <;> simp [Qset, hq, h]
    have hci : ((openNbPlane M.X T' ∩ (chNext ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T' ∩ (ch0 ∪ pre')).card : Int) + (Pset.card : Int) + (Qset.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (chNext ∪ pre')).card ≤
        (openNbPlane M.X T' ∩ (ch0 ∪ pre')).card + Pset.card + Qset.card)
    linarith
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp_n then 1 else 0) := by
    cases hxn : xp_n with
    | false => simp [T', hxn]
    | true =>
      simp only [T', hxn, ↓reduceIte, Finset.card_insert_of_notMem hpN_not_T, Nat.cast_add, Nat.cast_one]
  have hT'_erase : T'.erase pNext = T := by
    cases hxn : xp_n with
    | false => simpa [T', hxn] using Finset.erase_eq_of_notMem hpN_not_T
    | true => simp [T', hxn, Finset.erase_insert hpN_not_T]
  have hpreSet' : ∀ w ∈ Sw, w ∈ openNbPlane M.X (T'.erase pNext) → w ∈ pre' := by
    intro w hw hwnb
    rw [hT'_erase] at hwnb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwnb, hw⟩), ?_⟩
    have hw_not_T : w ∉ T := (Finset.mem_filter.mp hwnb).2.1
    cases hxn : xp_n with
    | false => simpa [T', hxn] using hw_not_T
    | true =>
      simp only [T', hxn, ↓reduceIte, Finset.mem_insert, not_or]
      exact ⟨fun h => hpN_not_ch (h ▸ hSw_sub hw), hw_not_T⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, fun _ h => (by cases h), hpreSet', ?_⟩
  have hres2 : res.2 =
      d0.get s + (if xp_n then W_S + (ext_next : Int) * W_N else 0) +
      (if !s.xp && (s.cp || xp_n) then W_N else 0) +
      (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [Frontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_all : ((openNbPlane M.X T' ∩ (chNext ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) +
      (if xp_n then (ext_next : Int) else 0) +
      (if !s.xp && (s.cp || xp_n) then (1 : Int) else 0) +
      (if !merge_q && prev_q_alive && (s.cq || s.xp) then (1 : Int) else 0) := by
    linarith
  have hm_nb := mul_le_mul_of_nonpos_left hnb_all hWN
  have h1 : (if xp_n then W_S + (ext_next : Int) * W_N else 0) =
      W_S * (if xp_n then (1 : Int) else 0) + W_N * (if xp_n then (ext_next : Int) else 0) := by
    cases xp_n <;> simp [mul_comm]
  have h2 : (if !s.xp && (s.cp || xp_n) then W_N else 0) =
      W_N * (if !s.xp && (s.cp || xp_n) then (1 : Int) else 0) := by
    cases (!s.xp && (s.cp || xp_n)) <;> simp
  have h3 : (if !merge_q && prev_q_alive && (s.cq || s.xp) then W_N else 0) =
      W_N * (if !merge_q && prev_q_alive && (s.cq || s.xp) then (1 : Int) else 0) := by
    cases (!merge_q && prev_q_alive && (s.cq || s.xp)) <;> simp
  linarith


/-- Closing an M1 output records its third neighbor as a prepaid marker. -/
noncomputable def closeM1PaidFrontier {M : MinimalCounterexample19_72}
    (F : M1OutFrontier M) (q : Plane) : Frontier M :=
  { m1BaseFrontier F with preSet := {q} }

/-- The exact close pool preserves payment for the incoming left apex's
possible neighbor, without charging the selected boundary vertex again. -/
theorem closeM1_paid_sound {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {d : DP14} (q : Plane) (hqn : q ∉ F.proc)
    (hqonly : ∀ x ∈ F.proc, dist x q = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hd : SoundM1Out F d) : SoundDP13 (closeM1PaidFrontier F q) (closeM1NonTri d) := by
  classical
  intro st hst
  obtain ⟨T, pre, hsub, hp, hind, hne, hxp, hcp, hpaid, _, hsc⟩ :=
    SoundM1Out.closeNonTri_realizes (some q) hd st hst
  refine ⟨T, pre, hsub, hp, hind, hne, hxp, hcp,
    (fun _ h => by cases h), (fun _ h => by cases h), ?_, hsc⟩
  intro w hw hn
  have he : w = q := Finset.mem_singleton.mp hw
  subst w
  obtain ⟨hqX, _, x, hx, hdq⟩ := Finset.mem_filter.mp hn
  have hxT := (Finset.mem_erase.mp hx).2
  rcases hqonly x (hsub hxT) hdq with he | he
  · exact False.elim ((Finset.mem_erase.mp hx).1 he)
  · exact hpaid q rfl x he hxT
      (Finset.mem_filter.mpr ⟨hqX, fun hh => hqn (hsub hh), x, hxT, hdq⟩)

/-- Pool-level close with the exact certificate combinator. -/
theorem closeM1_paid_pool {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {P : List DP14} (q : Plane) (hqn : q ∉ F.proc)
    (hqonly : ∀ x ∈ F.proc, dist x q = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hP : SoundPoolM1Out F P) :
    SoundPool13 (closeM1PaidFrontier F q) (poolCloseM1NonTri P) :=
  SoundPool13.paretoMap_from14 (fun _ hd => closeM1_paid_sound q hqn hqonly hd) hP

/-- The close-then-plain triangular M1 entry, with a general external budget.
The new apex can meet the old left apex because that payment is retained. -/
theorem m1_closed_tri_step {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {P : List DP14} (p q : Plane) (ext : ℕ)
    (hpX : p ∈ M.X) (hpn : p ∉ F.proc) (hpc : p ∉ F.charged)
    (hpq : ∀ u, F.qLeft = some u → u ≠ p)
    (hponly : ∀ x ∈ F.proc, dist x p = 1 → x = F.pCur)
    (hpext : (unitNbs M.X p ∩ insOpt F.qLeft F.charged).card ≤ ext)
    (hqX : q ∈ M.X) (hqn : q ∉ F.proc) (hqp : q ≠ p) (hqc : q ∉ F.charged)
    (hqq : ∀ u, F.qLeft = some u → u ≠ q)
    (hqonly : ∀ x ∈ F.proc, dist x q = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hP : SoundPoolM1Out F P) :
    ∃ G : Frontier M,
      G.proc = insert p F.proc ∧ G.pCur = p ∧ G.qCur = some q ∧ G.sCur = none ∧
      G.charged = insert F.pCur (insOpt F.qLeft F.charged) ∧ G.preSet = ∅ ∧
      SoundPool13 G (poolStepPlain13 ext true false false (poolCloseM1NonTri P)) := by
  classical
  let G : Frontier M :=
    { proc := insert p F.proc
      hproc_sub := Finset.insert_subset hpX F.hproc_sub
      charged := insert F.pCur (insOpt F.qLeft F.charged)
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem)
        (insOpt_subset F.hcharged_sub (fun u hu => (F.hq_sub u hu).1))
      pCur := p
      hp_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun he => hpn (he ▸ F.hp_mem), notMem_insOpt hpc hpq⟩
      qCur := some q
      sCur := none
      hq_sub := fun u hu => by
        cases hu
        refine ⟨hqX, ?_, ?_⟩
        · simp only [Finset.mem_insert, not_or]; exact ⟨hqp, hqn⟩
        · simp only [Finset.mem_insert, not_or]
          exact ⟨fun he => hqn (he ▸ F.hp_mem), notMem_insOpt hqc hqq⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply SoundPool13.paretoMap_from13 (F₁ := closeM1PaidFrontier F q)
    (P := poolCloseM1NonTri P) (f := fun d => d.stepPlain ext true false false) ?_
    (closeM1_paid_pool q hqn hqonly hP)
  intro d hd
  have hs := stepPlain_paid_apex (F := closeM1PaidFrontier F q) rfl p hpX hpn
    (notMem_insOpt hpc hpq) hponly ∅ (Finset.empty_subset _) ext
    (by simpa only [closeM1PaidFrontier, m1BaseFrontier, Finset.sdiff_empty] using hpext)
    (some q) true false false rfl rfl (fun h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun u hu => by
      cases hu
      refine ⟨hqX, ?_, ?_, fun _ => ⟨notMem_insOpt hqc hqq, (fun _ h => by cases h), ?_⟩⟩
      · simp only [closeM1PaidFrontier, m1BaseFrontier, Finset.mem_insert, not_or]; exact ⟨hqp, hqn⟩
      · exact fun he => hqn (he ▸ F.hp_mem)
      · intro x hx hxq
        exact Or.inr (Finset.mem_singleton_self _)) hd
  simpa [closeM1PaidFrontier, m1BaseFrontier, G] using hs

private lemma leftEndpoint_p1_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .p1 x) :
    x = C.poly.v (shiftVert C i₀ (aHi - 1)) := by
  cases hx; rfl

private lemma leftEndpoint_q0_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .q0 x) :
    x = qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)) ∧
    (b.tL = true ∨ b.isAnc = true) := by
  cases hx with | q0 _ htr => exact ⟨rfl, htr⟩


private lemma mx_qLeft_sep_right {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length) (ht_pos : 0 < t)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1)
    (hnt : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    {q : Plane} (hb2 : 1 < blockOf rule.la t)
    (hbl2 : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hxL : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl2) .q0 q)
    {j : Nat} (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hbj : blockOf rule.la t ≤ j) {kR : EndKind} (hkR : kR ≠ .q0) {y : Plane}
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hbj' : b ≤ j := hbj
  have hb2' : 1 < b := hb2
  have hj' : j < blocks.length := hj
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hlt2 : b - 2 < b := by omega
  have hxL_idx : LeftEndpoint C i₀ (off (b - 2)) (off (b - 2 + 1)) (blocks[b - 2]'hbl2) .q0 q := by
    rwa [show b - 2 + 1 = b - 1 by omega]
  obtain ⟨i', hi', kL', _, hib', hxL', hmax'⟩ := leftEndpoint_max_rep hg hlt2 (by omega) hxL_idx
  have hi'_ne : i' ≠ b - 1 := by
    intro heq
    have hbm1_lt : b - 1 < blocks.length := by omega
    have hbm1_eq : blockOf rule.la (t - 1) = b - 1 := by
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
    have hstep1 : off b = off (b - 1) + 1 := by
      have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length)
        (t := t - 1) (by omega)
      rwa [hbm1_eq, show b - 1 + 1 = b by omega, hl1] at h1
    have hxL'' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm1_lt) kL' q := by
      subst heq; rwa [show b - 1 + 1 = b by omega] at hxL'
    cases hk' : kL' with
    | p1 =>
      rw [hk'] at hxL''
      have heq1 := leftEndpoint_p1_eq hxL''
      obtain ⟨heq2, _⟩ := leftEndpoint_q0_eq hxL
      have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
        have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
      have hd1 := (qInt_dists (C.edge_dist_one (shiftVert C i₀ (off (b - 1) - 1)))).2
      rw [shiftVert_next, show off (b - 1) - 1 + 1 = off (b - 1) by omega, ← heq2] at hd1
      rw [show off b - 1 = off (b - 1) by omega] at heq1
      rw [heq1, dist_self] at hd1; norm_num at hd1
    | q0 =>
      rw [hk'] at hxL''
      obtain ⟨_, htr⟩ := leftEndpoint_q0_eq hxL''
      have htr_in := ruleWindowGeom_tri_of_tL hg hbm1_lt htr
      dsimp only at htr_in
      rw [show b - 1 + 1 = b by omega, hsh_b] at htr_in
      have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
        dsimp only [iCur, r]
        have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
        rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
      rw [hprev_eq] at htr_in; exact hnt htr_in
    | deep =>
      rw [hk'] at hxL''
      cases hxL'' with
      | pDeep _ h1 h2 _ _ => omega
      | qDeep _ h1 h2 _ _ _ => omega
      | tApex _ _ h1 h2 _ _ _ _ _ => omega
      | intNbTri _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ => omega
      | intNbMidNt _ _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ => omega
  have hnm : NonModeledPair blocks i' j kL' kR := by
    unfold NonModeledPair
    have hne_adj : j ≠ i' + 1 := by omega
    simp only [hne_adj, ↓reduceIte]
    split_ifs with h3
    · intro h; exact hkR h.2
    · exact ⟨fun hq => hmax' (by omega) hq, fun hq => absurd hq hkR⟩
  exact hcf (by omega) hj hxL' hy hnm

/-- Exact close-then-plain M1 entry with the same geometric frontier
and coverage as the direct triangular entry. -/
theorem m1_closed_tri_entry_exact {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hD : 2 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C r 1))
    (hp2_free : ivP C r 2 ∉ insOpt F.qLeft F.charged)
    (hq1_free : ivQ C r 1 ∉ insOpt F.qLeft F.charged)
    (hqB_not_proc : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc)
    (hqB_not_ch : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))))
    (hqB_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 →
      x = F.pCur ∨ F.qLeft = some x) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (deg3Idx C r))) F.proc ∧
      F'.pCur = C.poly.v (C.poly.next (deg3Idx C r)) ∧
      F'.qCur = some (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) ∧
      F'.sCur = none ∧
      F'.charged = insert F.pCur (insOpt F.qLeft F.charged) ∧ F'.preSet = ∅ ∧
      FrontierCov C F' (C.poly.next (deg3Idx C r)) ∧
      SoundPool13 F' (poolStepPlain13 1 true false false (poolCloseM1NonTri P)) := by
  classical
  have hnext : intVert C r 1 = C.poly.next (deg3Idx C r) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← intVert_next, intVert_zero]
  have hp1_ext : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) ∩
      insOpt F.qLeft F.charged).card ≤ 1 := by
    have htri0 : isTriEdge M.X C (intVert C r 0) := by simpa only [intVert_zero] using htri
    have hext := endpoint_defect_external_le_one C r hT (j := 0) hD htri0 (Or.inr ⟨htri1, hdeg1⟩)
    have hp0_free : ivP C r 0 ∉ insOpt F.qLeft F.charged := by
      rw [ivP, intVert_zero, ← hcov.hpCur]
      exact notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)
    have hq0_free : ivQ C r 0 ∉ insOpt F.qLeft F.charged := by
      simpa only [ivQ, Nat.zero_add, hnext, intVert_zero] using
        (notMem_insOpt hqB_not_ch hqB_ne_qL)
    calc
      _ ≤ (unitNbs M.X (ivP C r 1) \ {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1}).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · simpa only [ivP, hnext] using hnb
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl)
          · exact hp0_free hc
          · exact hp2_free hc
          · exact hq0_free hc
          · exact hq1_free hc
      _ ≤ 1 := hext
  let i := deg3Idx C r
  let p1 := C.poly.v (C.poly.next i)
  let qB := qInt (C.poly.v i) p1
  have htri_out := deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri
  have hqB_ne_p1 : qB ≠ p1 := htri_out.2.2.1
  have hnbs_pB : unitNbs M.X F.pCur = {C.poly.v (C.poly.prev i), p1, qB} := by
    rw [hcov.hpCur]; exact htri_out.2.2.2.2
  let F' : Frontier M :=
    { proc := insert p1 F.proc
      hproc_sub := Finset.insert_subset (C.mem_X _) F.hproc_sub
      charged := insert F.pCur (insOpt F.qLeft F.charged)
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem)
        (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
      pCur := p1
      hp_mem := Finset.mem_insert_self p1 F.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hp1_not_proc (by change p1 ∈ F.proc; rw [h]; exact F.hp_mem), notMem_insOpt hp1_not_ch hp1_ne_qL⟩
      qCur := some qB
      sCur := none
      hq_sub := fun q hq => by
        cases hq
        refine ⟨htri, by rw [Finset.mem_insert]; push Not; exact ⟨hqB_ne_p1, hqB_not_proc⟩, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hqB_not_proc (by change qB ∈ F.proc; rw [h]; exact F.hp_mem), notMem_insOpt hqB_not_ch hqB_ne_qL⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, Finset.empty_subset _, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri, rfl⟩
  · intro x hx hne v hv
    refine Finset.mem_union_left _ ?_
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr hcov.hpPrev_ch)))
      · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inr (Or.inl rfl)))
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hL | hR
      · exact Finset.mem_union_left _ hL
      · rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr hcov.hpPrev_ch)))
        · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inr (Or.inl rfl)))
  · obtain ⟨G, hGp, hGpc, hGq, hGs, hGc, hGpre, hGP⟩ :=
      m1_closed_tri_step p1 qB 1 (C.mem_X _) hp1_not_proc hp1_not_ch hp1_ne_qL
        hp1_only_pB hp1_ext htri hqB_not_proc hqB_ne_p1 hqB_not_ch hqB_ne_qL hqB_only hP
    have he : G = F' := by
      cases G
      simp_all [F']
    rwa [he] at hGP


/-- Exact close-then-plain M1 entry with the same geometric frontier
and coverage as the direct triangular entry. -/
theorem m1_closed_tri_entry_compl {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hD : 2 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C r 1))
    (hp2_free : ivP C r 2 ∉ insOpt F.qLeft F.charged)
    (hq1_free : ivQ C r 1 ∉ insOpt F.qLeft F.charged)
    (hqB_not_proc : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc)
    (hqB_not_ch : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))))
    (hqB_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 →
      x = F.pCur ∨ F.qLeft = some x)
    (W : Finset Plane)
    (hp1W : ivP C r 1 ∈ W) (hp2W : ivP C r 2 ∈ W)
    (hq0W : ivQ C r 0 ∈ W) (hq1W : ivQ C r 1 ∈ W) :
    ∃ G : Frontier M,
      G.proc = insert (ivP C r 1) F.proc ∧ G.pCur = ivP C r 1 ∧
      G.qCur = some (ivQ C r 0) ∧ G.sCur = none ∧ G.preSet = ∅ ∧
      FrontierCov C G (intVert C r 1) ∧
      (∀ v ∈ M.X, v ∉ W → v ∉ G.proc → v ∈ G.charged ∪ G.deferred) ∧
      (∀ v ∈ W, v ∈ G.charged → v = F.pCur ∨ F.qLeft = some v ∨ v ∈ F.charged) ∧
      SoundPool13 G (poolStepPlain13 1 true false false (poolCloseM1NonTri P)) := by
  classical
  have hn : intVert C r 1 = C.poly.next (deg3Idx C r) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← intVert_next, intVert_zero]
  have hp1W' : C.poly.v (C.poly.next (deg3Idx C r)) ∈ W := by
    simpa only [ivP, hn] using hp1W
  have hq0W' : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∈ W := by
    simpa only [ivQ, Nat.zero_add, hn, intVert_zero] using hq0W
  obtain ⟨Fw, hwp, hwc, hwpc, hwq, _, hwcov, hwP, hwcompl⟩ := outer_complChargeM1Out C hcov hP W
  have hw_notch : ∀ v ∈ W, v ∉ F.charged → v ∉ Fw.charged := by
    intro v hv hn hc
    rw [hwc] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hn hc
    · exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hv)))
  have hw_opt : ∀ v ∈ W, v ∉ insOpt F.qLeft F.charged → v ∉ insOpt Fw.qLeft Fw.charged := by
    intro v hv hn hc
    rcases mem_insOpt_iff.mp hc with hq | hc
    · rw [hwq] at hq
      exact hn (mem_insOpt_iff.mpr (Or.inl hq))
    · exact hw_notch v hv (fun hh => hn (mem_insOpt_iff.mpr (Or.inr hh))) hc
  obtain ⟨G, hgp, hgpc, hgq, hgs, hgc, hgpre, hgcov, hgP⟩ :=
    m1_closed_tri_entry_exact C r htri hwcov hwP
      (by rwa [hwp]) (hw_notch _ hp1W' hp1_not_ch)
      (fun q hq => hp1_ne_qL q (by rwa [hwq] at hq))
      (fun x hx hd => by rw [hwpc]; exact hp1_only_pB x (by rwa [hwp] at hx) hd)
      hT hD hdeg1 htri1 (hw_opt _ hp2W hp2_free) (hw_opt _ hq1W hq1_free)
      (by rwa [hwp]) (hw_notch _ hq0W' hqB_not_ch)
      (fun q hq => hqB_ne_qL q (by rwa [hwq] at hq))
      (fun x hx hd => by rw [hwpc, hwq]; exact hqB_only x (by rwa [hwp] at hx) hd)
  refine ⟨G, ?_, ?_, ?_, hgs, hgpre, ?_, ?_, ?_, hgP⟩
  · simpa only [ivP, hn, hwp] using hgp
  · simpa only [ivP, hn] using hgpc
  · simpa only [ivQ, Nat.zero_add, hn, intVert_zero] using hgq
  · rwa [hn]
  · intro v hvX hvW hvP
    have hvP0 : v ∉ Fw.proc := fun hh => hvP (by rw [hgp]; exact Finset.mem_insert_of_mem hh)
    rcases Finset.mem_union.mp (hwcompl v hvX hvW hvP0) with hk | hnb
    · exact Finset.mem_union_left _ (by rwa [hgc])
    · have hnb0 := (deg3_unitNbs_of_tri_out C (deg3Idx C r) (deg3Idx_deg C r) htri).2.2.2.2
      rw [hwcov.hpCur, hnb0] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · apply Finset.mem_union_left
        rw [hgc]
        exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr hwcov.hpPrev_ch))
      · exact False.elim (hvW hp1W')
      · exact False.elim (hvW hq0W')
  · intro v hv hc
    rw [hgc, hwpc, hwq, hwc] at hc
    rcases Finset.mem_insert.mp hc with he | hc
    · exact Or.inl he
    rcases mem_insOpt_iff.mp hc with hq | hc
    · exact Or.inr (Or.inl hq)
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Or.inr (Or.inr hc)
    · exact False.elim ((Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hv))))

/-- Exact close-then-plain M1 entry with the same geometric frontier
and coverage as the direct triangular entry. -/
theorem m1_closed_tri_window_compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (W : Finset Plane)
    (hp1W : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W)
    (hp2W : ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∈ W)
    (hq0W : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈ W)
    (hq1W : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W) :
    ∃ F1 : Frontier M,
      F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc ∧ F1.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∧ F1.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1)))) ∧
      F1.sCur = none ∧
      F1.preSet = ∅ ∧
      FrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      (∀ v ∈ M.X, v ∉ W → v ∉ F1.proc → v ∈ F1.charged ∪ F1.deferred) ∧
      (∀ v ∈ W, v ∈ F1.charged → v = Fm.pCur ∨ Fm.qLeft = some v ∨ v ∈ Fm.charged) ∧
      SoundPool13 F1 (poolStepPlain13 1 true false false (poolCloseM1NonTri P)) := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let pN := C.poly.v (C.poly.next iCur)
  let qB := qInt (C.poly.v iCur) pN
  have hb_lt : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have htri : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hnot_m1In : ∀ Fmi, JuncFrontier.m1 Fm ≠ .m1In Fmi := fun _ h => by cases h
  have hqB_fut : qB ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qB, pN]; rw [← hsh_n, ← hsh_b]
         exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hpN_fut : pN ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pN]; rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) := hinv.hinv.hch_disj hnot_m1In
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => absurd hF (hnot_m1In Fmi))
  have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcov
    hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.2.2.2.2)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF;
      ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot_m1In
  have hm := hinv.hinv.hm1 Fm rfl
  have hdeep_free : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .deep y →
      y ∉ insOpt Fm.qLeft Fm.charged := by
    intro y hyX hyR hy
    rcases mem_insOpt_iff.mp hy with hq | hc
    · obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 y hq
      exact (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL
        hb_lt le_rfl (by intro h; cases h) hyR).2.2 rfl
    · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot_m1In hyX hyR).1 hc
  have hp2_free : ivP C r 2 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl (by omega))
  have hq1_free : ivQ C r 1 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (ivQ_mem_X C r htri1)
      (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hFcov1, hcompl1, hWch1, hP1⟩ :=
    m1_closed_tri_entry_compl C r htri hcov.1 hP
      hpN_fr.1
      (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => (hpN_fr.2.1 Fm rfl q hq).1)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
      (hg.hT_bound t ht hnm1) (by dsimp [r]; omega) hdeg1 htri1 hp2_free hq1_free
      hqN_fr.1
      (Finset.disjoint_right.mp hch_d hqB_fut)
      (fun q hq => hqN_fr.2.1 Fm rfl q hq)
      (fun x hx hd => by
        rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
        · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
        · cases hEq; exact Or.inr hqL) W hp1W hp2W hq0W hq1W
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fm.proc :=
    ownedBefore_succ hg ht hnm1 hinv.hinv.hown
  refine ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hFcov1, ?_, hcompl1, hWch1, hP1⟩
  rw [h1p]
  exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hown0


/-- Exact close-then-plain M1 entry with the same geometric frontier
and coverage as the direct triangular entry. -/
theorem m1_closed_tri_plainMid_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) :
    ∃ F1 : Frontier M,
      PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) ∧
      PlainMid C r0 t W (m1BaseFrontier Fm) 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (poolStepPlain13 1 true false false (poolCloseM1NonTri P)) := by
  classical
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hm := hinv.hinv.hm1 Fm rfl
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
    rw [h0]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
        1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hdeepF : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep y →
      y ∉ Fm.charged ∧ (∀ x ∈ Fm.proc, 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y) :=
    fun hyX hyR => winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot hyX hyR
  -- the base frontier
  have hbase : PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) := by
    refine ⟨hcov.1.hpCur, rfl, ?_, ?_, ?_⟩
    · intro _ y hyX hyR
      have h := hdeepF hyX hyR
      refine ⟨fun hc => ?_, h.2⟩
      rcases mem_insOpt_iff.mp hc with hq | hc
      · exact (hqsep y hq _ hb le_rfl .deep (by intro h; cases h) _ hyR).2.2 rfl
      · exact h.1 hc
    · intro x hx hd
      show x = Fm.pCur
      rw [hcov.1.hpCur]; exact hpN.2.2 x hx hd
    · intro v hc hfut hd
      rcases mem_insOpt_iff.mp hc with hq | hc
      · exact (ne_of_gt (m1_qLeft_junc_sep hg hcf ht hnm1 (by omega) hinv hq))
          (by simpa only [dist_comm] using hd)
      · exact Finset.disjoint_left.mp hdisj hc
          (futureSelSet_anti C _ _ _ (by rw [blockOf_succ]; omega) hfut)
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hcov1, hown1, hcompl1, hWch1, hP1⟩ :=
    m1_closed_tri_window_compl hg hcf ht hnm1 ht0 hD hdeg1 htri1 hcov hP hinv W
      (hW.hp 1 le_rfl (by omega)) (hW.hp 2 (by omega) (by omega))
      (hW.hq 0 (by omega) htri0) (hW.hq 1 (by omega) htri1)
  refine ⟨F1, hbase, ?_, hown1, hP1⟩
  refine ⟨hcov1, h1s, h1pre, ?_, ?_, ?_, hcompl1⟩
  · intro k hk _
    have he : k = 0 := by omega
    subst k; exact h1q
  · intro x hx
    rw [h1p] at hx
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inr ⟨1, le_rfl, le_rfl, he⟩
    · exact Or.inl hx
  · intro v hv
    by_cases hVW : v ∈ W
    · rcases hWch1 v hVW hv with hp | hq | hc
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by simpa only [intVert_zero] using hp.trans hcov.1.hpCur⟩)))
      · exact Or.inl (mem_insOpt_iff.mpr (Or.inl hq))
      · exact Or.inl (mem_insOpt_iff.mpr (Or.inr hc))
    · exact Or.inr (Or.inr (Or.inl ⟨F1.hcharged_sub hv, hVW⟩))


/-- Exact triangular-start M1 initialization for a long double-defect family. -/
theorem m1_tri_protected_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      5)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTCore C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) 2
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t)))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
            (cleanWx C nodeGeom r0 rule t))) ∅ G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) ∉ G.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) ∉ G.proc ∧
      SoundPool10 G (poolInitRunFromFrontier true false r1.isSome qe
        (poolStepPlain13 1 true false false (poolCloseM1NonTri P))) := by
  obtain ⟨F1, hb, hm, ho, hP1⟩ := m1_closed_tri_plainMid_exact hg hcf ht hnm1 ht0 (by omega)
    hcov hP hinv (endpoint_plainW hg hcf ht hnm1) hdeg1 (htri 1 (by omega) (by omega))
  obtain ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hown, hpD, hqD, hPG⟩ :=
    plainB_protected_clean_run_entry hg hcf ht hnm1 hb hm ho hP1 hD hdeg2 htri r1
      (fun v hv => plainB_initial_flank_reserved hg hcf ht hnm1 hb hm (by omega)
        (htri 2 (by omega) (by omega)) (hr v hv).1)
      (fun v hv => (hr v hv).2)
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
    rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hq : F1.qCur.isSome = true := by rw [hm.hq_some 0 rfl htri0]; rfl
  exact ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hown, hpD, hqD, by rwa [hq] at hPG⟩

/-- Exact triangular-start M1 double-defect composition, preserving
close-then-plain preparation and the final edge flag. -/
theorem double_defect_m1_tri_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) 2
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ G →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc →
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ G.proc →
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ G.proc →
      SoundPool10 G (poolInitRunFromFrontier true false r1.isSome qe
        (poolStepPlain13 1 true false false (poolCloseM1NonTri P))) →
      ∃ H : RunFrontier M,
        MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ H ∧
        OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) H.proc ∧
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ H.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ H.proc ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨qe, G, hqe, hrG, htG, hsG, hnG, hiG, hoG, hpG, hqG, hPG⟩ :=
    m1_tri_protected_entry hg hcf ht hnm1 ht0 hD hdeg1 hdeg2 htri hcov hP hinv r1 hr
  rw [← hlen] at hiG hpG hqG
  rw [show m + 3 - 1 = m + 2 from by omega] at hiG hqG
  obtain ⟨H, hiH, hoH, hpH, hqH, hPH, htH, hsH, hrH, hSM⟩ :=
    hclean qe G hqe hrG htG hsG hnG hiG hoG hpG hqG hPG
  obtain ⟨B, hB, hPB, hWB⟩ := endpoint_defect_bridge_cut hg hcf ht hnm1 hiH hoH hpH hqH hPH
    hlen hdeg (htri m (by omega) (by omega)) (htri (m + 1) (by omega) (by omega))
    hdefect sM hSM M_ge_2 has_R_Mm1 has_L_M st3 (by rwa [htH]) (by rwa [htH])
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- Reserved geometry can be represented by any set agreeing on actual
vertices, provided the geometric separation of the new representation holds. -/
theorem mergedTCore_change_Wx_on_X {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx Z U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F)
    (he : ∀ y ∈ M.X, y ∈ Z ↔ y ∈ Wx)
    (hsep : ∀ y ∈ Z, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y)) : MergedTCore C r E m Z U F := by
  refine { h with
    htPrev_spec := ?_
    hsPrev_spec := ?_
    hrCur_spec := ?_
    hcompl := ?_
    hU := ?_
    hWx_sep := hsep
    hWx_ch := ?_ }
  · intro u hu
    exact ⟨fun hz => (h.htPrev_spec u hu).1 ((he u (F.hproc_sub (F.ht_mem u hu).1)).mp hz),
      (h.htPrev_spec u hu).2⟩
  · intro u hu
    exact ⟨fun hz => (h.hsPrev_spec u hu).1 ((he u (F.hs_sub u hu).1).mp hz),
      (h.hsPrev_spec u hu).2⟩
  · intro u hu
    exact ⟨fun hz => (h.hrCur_spec u hu).1 ((he u (F.hr_sub u hu).1).mp hz),
      (h.hrCur_spec u hu).2⟩
  · intro y hyX hyW hyP
    apply h.hcompl y hyX ?_ hyP
    simpa only [Finset.mem_union, ← he y hyX] using hyW
  · intro u hu
    obtain ⟨hx, hp, hc, hd, hw, hf⟩ := h.hU u hu
    exact ⟨hx, hp, hc, hd, fun hz => hw ((he u hx).mp hz), hf⟩
  · intro y hy hc
    exact h.hWx_ch y ((he y (F.hcharged_sub hc)).mp hy) hc

/-- Separation of the two protected endpoints from every earlier clean column. -/
theorem endpoint_tail_reserved_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E : ℕ} (hE : E + 1 ≤ intLen C r)
    (hT : intTEff C r ≤ 5 * Real.pi / 6) {y : Plane}
    (hy : y = ivP C r (E + 1) ∨ y = ivQ C r E) :
    (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y) := by
  rcases hy with rfl | rfl
  · exact ⟨fun j hj => (interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := E + 1)
      (by omega) hE).2, fun j hj => cut_ex_ivP_ne C r (by omega) (by omega)⟩
  · refine ⟨fun j hj => (interval_q_q_dist_gt_one C r hT (j₁ := j) (j₂ := E)
      (by omega) (by omega)).2, fun j hj => ?_⟩
    by_cases he : j = E
    · rw [he]; exact (cut_ex_ivQ_ne_base C r E).1.symm
    · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := j) (j₂ := E)
        (by omega) (by omega)).2.2

/-- Standard clean-strip entry for m5e/mnte, protecting the final defect and
allowing its outgoing edge to be non-triangular. -/
theorem end_defect_std_protected_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P : List DP13}
    (hpre : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    {E : ℕ} (hED : E + 1 = intLen C (cycShift (numIntervals_pos C) r0 t)) (hE : 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (r1 : Option Plane)
    (hr1 : ∀ v, r1 = some v → F.sCur = some v ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) v ≠ 1)
    (hr0 : r1 = none → ∀ v, F.sCur = some v →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) E 1
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (E + 1))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) E)
            (cleanWx C nodeGeom r0 rule t))) ∅ G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t) (E + 1) ∉ G.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) E ∉ G.proc ∧
      SoundPool10 G (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome qe P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let R : Finset Plane := {ivP C r (E + 1), ivQ C r E} ∩ M.X
  have hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y := by
    intro y hy
    obtain ⟨hy, hyX⟩ := Finset.mem_inter.mp hy
    refine ⟨hyX, ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact interval_p_rightDeep hg ht hnm1 (by omega) hED.le
    have he : y = ivQ C r E := Finset.mem_singleton.mp hy
    subst y
    have htr : isTriEdge M.X C (intVert C r E) := by
      change qInt (C.poly.v (intVert C r E)) (C.poly.v (C.poly.next (intVert C r E))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact interval_q_rightDeep hg ht hnm1 (by omega) (by omega) htr
  have hRsep := fun y (hy : y ∈ R) => endpoint_tail_reserved_sep hED.le
    (hg.hT_bound t ht hnm1) (by simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_inter.mp hy).1)
  obtain ⟨qe, G, hqe, hGr, hG, hPG⟩ := mnti_init_fromFrontier hg hcf ht hnm1 hpre hP
    (by omega) hE hR hRsep hdeg1 hdeg2 htri r1 hr1 hr0
  have hZeq : ∀ y ∈ M.X,
      y ∈ insert (ivP C r (E + 1)) (insert (ivQ C r E) (cleanWx C nodeGeom r0 rule t)) ↔
        y ∈ cleanWx C nodeGeom r0 rule t ∪ R := by
    intro y hy
    simp only [R, Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, hy, and_true]
    tauto
  have hsep : ∀ y ∈ insert (ivP C r (E + 1)) (insert (ivQ C r E) (cleanWx C nodeGeom r0 rule t)),
      (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with he | hy
    · exact endpoint_tail_reserved_sep hED.le (hg.hT_bound t ht hnm1) (Or.inl he)
    rcases Finset.mem_insert.mp hy with he | hy
    · exact endpoint_tail_reserved_sep hED.le (hg.hT_bound t ht hnm1) (Or.inr he)
    · exact hG.core.hWx_sep y (Finset.mem_union_left _ hy)
  have hc := mergedTCore_change_Wx_on_X (mergedTCore_of_clean hG.core) hZeq hsep
  have hnp : ∀ y ∈ R, y ∉ G.proc := hG.hres
  refine ⟨qe, G, hqe, hGr, hG.core.htPrev_spec, hG.core.hsPrev_spec, hG.core.hrNext_spec,
    hc, ?_, ?_, ?_, hPG⟩
  · rw [blockOf_succ]; exact hG.hown
  · exact hnp _ (Finset.mem_inter.mpr ⟨by simp [r], C.mem_X _⟩)
  · intro hp
    exact hnp _ (Finset.mem_inter.mpr ⟨by simp [r], G.hproc_sub hp⟩) hp

/-- Exact long m5e/mnte standard-entry composition. Only the clean strip
is abstract; both the protected entry and final two steps are constructed. -/
theorem end_defect_std_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P)
    (r1 sM : Option Plane)
    (hr1 : ∀ v, r1 = some v → F.sCur = some v ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) v ≠ 1)
    (hr0 : r1 = none → ∀ v, F.sCur = some v →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) v ≠ 1)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) 1
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ G →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc →
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ G.proc →
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ G.proc →
      SoundPool10 G (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome qe P) →
      ∃ H : RunFrontier M,
        MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ H ∧
        OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) H.proc ∧
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ H.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ H.proc ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨qe, G, hqe, hrG, htG, hsG, hnG, hiG, hoG, hpG, hqG, hPG⟩ :=
    end_defect_std_protected_entry hg hcf ht hnm1 hpre hP (E := m + 2)
      (by simpa only [Nat.add_assoc] using hlen) (by omega) hdeg1 hdeg2
      (fun j hj => htri j (by omega)) r1 hr1 hr0
  obtain ⟨H, hiH, hoH, hpH, hqH, hPH, htH, hsH, hrH, hSM⟩ :=
    hclean qe G hqe hrG htG hsG hnG hiG hoG hpG hqG hPG
  obtain ⟨B, hB, hPB, hWB⟩ := endpoint_defect_bridge_cut hg hcf ht hnm1 hiH hoH hpH hqH hPH
    hlen hdeg (htri m (by omega)) (htri (m + 1) (by omega))
    hdefect sM hSM M_ge_2 has_R_Mm1 has_L_M st3 (by rwa [htH]) (by rwa [htH])
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- Exact M1 entry into the protected clean strip preceding m5e/mnte. -/
theorem end_defect_m1_protected_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {E : ℕ} (hED : E + 1 = intLen C (cycShift (numIntervals_pos C) r0 t)) (hE : 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
          ivP C (cycShift (numIntervals_pos C) r0 t) 1,
          ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = none ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) E 1
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (E + 1))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) E)
            (cleanWx C nodeGeom r0 rule t))) ∅ G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t) (E + 1) ∉ G.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) E ∉ G.proc ∧
      SoundPool10 G (poolInitRunFromM1 in_m1_sel false st1_is_2 qe qb_ext P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let R : Finset Plane := {ivP C r (E + 1), ivQ C r E} ∩ M.X
  have hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y := by
    intro y hy
    obtain ⟨hy, hyX⟩ := Finset.mem_inter.mp hy
    refine ⟨hyX, ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact interval_p_rightDeep hg ht hnm1 (by omega) hED.le
    have he : y = ivQ C r E := Finset.mem_singleton.mp hy
    subst y
    have htr : isTriEdge M.X C (intVert C r E) := by
      change qInt (C.poly.v (intVert C r E)) (C.poly.v (C.poly.next (intVert C r E))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact interval_q_rightDeep hg ht hnm1 (by omega) (by omega) htr
  have hRsep := fun y (hy : y ∈ R) => endpoint_tail_reserved_sep hED.le
    (hg.hT_bound t ht hnm1) (by simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_inter.mp hy).1)
  obtain ⟨qe, G, hqe, hGr, hG, hPG⟩ := mnti_init_fromM1 hg hcf ht hnm1 hcov hP hinv
    (by omega) hE hR hRsep hdeg1 hdeg2 htri in_m1_sel st1_is_2 qb_ext hqb
  have hZeq : ∀ y ∈ M.X,
      y ∈ insert (ivP C r (E + 1)) (insert (ivQ C r E) (cleanWx C nodeGeom r0 rule t)) ↔
        y ∈ cleanWx C nodeGeom r0 rule t ∪ R := by
    intro y hy
    simp only [R, Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, hy, and_true]
    tauto
  have hsep : ∀ y ∈ insert (ivP C r (E + 1)) (insert (ivQ C r E) (cleanWx C nodeGeom r0 rule t)),
      (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with he | hy
    · exact endpoint_tail_reserved_sep hED.le (hg.hT_bound t ht hnm1) (Or.inl he)
    rcases Finset.mem_insert.mp hy with he | hy
    · exact endpoint_tail_reserved_sep hED.le (hg.hT_bound t ht hnm1) (Or.inr he)
    · exact hG.core.hWx_sep y (Finset.mem_union_left _ hy)
  have hc := mergedTCore_change_Wx_on_X (mergedTCore_of_clean hG.core) hZeq hsep
  have hnp : ∀ y ∈ R, y ∉ G.proc := hG.hres
  refine ⟨qe, G, hqe, hGr, hG.core.htPrev_spec, hG.core.hsPrev_spec, hG.core.hrNext_spec,
    hc, ?_, ?_, ?_, hPG⟩
  · rw [blockOf_succ]; exact hG.hown
  · exact hnp _ (Finset.mem_inter.mpr ⟨by simp [r], C.mem_X _⟩)
  · intro hp
    exact hnp _ (Finset.mem_inter.mpr ⟨by simp [r], G.hproc_sub hp⟩) hp

/-- Exact long m5e/mnte composition from an M1 junction. -/
theorem end_defect_m1_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
          ivP C (cycShift (numIntervals_pos C) r0 t) 1,
          ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (sM : Option Plane)
    {m : ℕ} (hlen : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = none →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) 1
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ G →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc →
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ G.proc →
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ G.proc →
      SoundPool10 G (poolInitRunFromM1 in_m1_sel false st1_is_2 qe qb_ext P) →
      ∃ H : RunFrontier M,
        MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
            (cleanWx C nodeGeom r0 rule t))) ∅ H ∧
        OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) H.proc ∧
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ H.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ H.proc ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 1 Q))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨qe, G, hqe, hrG, htG, hsG, hnG, hiG, hoG, hpG, hqG, hPG⟩ :=
    end_defect_m1_protected_entry hg hcf ht hnm1 hcov hP hinv (E := m + 2)
      (by simpa only [Nat.add_assoc] using hlen) (by omega) hdeg1 hdeg2
      (fun j hj => htri j (by omega)) in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨H, hiH, hoH, hpH, hqH, hPH, htH, hsH, hrH, hSM⟩ :=
    hclean qe G hqe hrG htG hsG hnG hiG hoG hpG hqG hPG
  obtain ⟨B, hB, hPB, hWB⟩ := endpoint_defect_bridge_cut hg hcf ht hnm1 hiH hoH hpH hqH hPH
    hlen hdeg (htri m (by omega)) (htri (m + 1) (by omega))
    hdefect sM hSM M_ge_2 has_R_Mm1 has_L_M st3 (by rwa [htH]) (by rwa [htH])
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-! ## Interior non-triangular corners -/

/-- Across the missing triangle, the only future neighbor of the left apex is
its already modeled boundary endpoint. This also applies when the left side is empty. -/
theorem mnti_left_apex_future {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : MntiCornerData C r m wA wB)
    {v : Plane} (hv : v ∈ runFutureSet C r (intLen C r) m)
    (hn : dist (ivQ C r m) v = 1) : v = ivP C r (m + 1) := by
  obtain ⟨hvX, hj | hj⟩ := (mem_runFutureSet_iff C r (intLen C r) m).mp hv
  · obtain ⟨j, hj, hjD, rfl⟩ := hj
    by_cases he : j = m + 1
    · exact congrArg (ivP C r) he
    · by_cases he2 : j = m + 2
      · subst j
        apply False.elim
        apply d.hnt
        apply (isTriEdge_iff_exists_common_nb C _).mpr
        refine ⟨ivQ C r m, ivQ_mem_X C r d.htriA, (ivQ_dists C r m).2, ?_⟩
        simpa only [ivP, next_intVert, dist_comm] using hn
      · exact False.elim ((interval_p_q_dist_gt_one_left C r hT
          (j₁ := m) (j₂ := j) (by omega) hjD).2.1 hn)
  · obtain ⟨j, hj, hjD, rfl⟩ := hj
    by_cases he : j = m + 1
    · subst j
      exact False.elim (d.hnt (by simpa only [isTriEdge, ivQ, next_intVert] using hvX))
    · exact False.elim ((interval_q_q_dist_gt_one C r hT
        (j₁ := m) (j₂ := j) (by omega) hjD).2.1 hn)

/-- The complement condition needed by phase A follows from the processed-apex
invariant and the actual interval geometry. No bound on outward-neighbor counts is used. -/
theorem mnti_stepA_known {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0}
    (_hcov : Open6Cov C F (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (hq : F.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m))
    (hpN : unitNbs M.X F.pM ⊆ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))
      (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) m) F.charged))
    (hqN : ∀ x ∈ F.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 →
      x = F.pM ∨ x ∈ F.charged) :
    ∀ x, (x = F.pM ∨ F.qM = some x) → ∀ v ∈ unitNbs M.X x,
      v ∈ insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t)) m)) ∨ v ∈ F.proc →
      v ∈ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))
        (insert wA (insert F.pM (insOpt F.qM (insOpt F.sM F.charged)))) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hd := d.hlen
  intro x hx v hv hwhere
  have hch : v ∈ F.charged → v ∈ insert (ivP C r (m + 1))
      (insert wA (insert F.pM (insOpt F.qM (insOpt F.sM F.charged)))) := by
    intro hh
    simp only [hq, insOpt, Finset.mem_insert]
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    cases F.sM <;> simp_all
  rcases hx with rfl | hx
  · rcases Finset.mem_insert.mp (hpN hv) with he | hh
    · exact Finset.mem_insert.mpr (Or.inl he)
    · rcases Finset.mem_insert.mp hh with he | hh
      · simp [he, hq, insOpt]
      · exact hch hh
  · have he : x = ivQ C r m := by simpa only [hq, Option.some.injEq] using hx.symm
    subst x
    have hvd := (Finset.mem_filter.mp hv).2
    rcases hwhere with hw | hproc
    · simp only [Finset.mem_insert, Finset.mem_union] at hw
      rcases hw with rfl | rfl | hwx | hfut
      · simp
      · exact False.elim ((ne_of_gt (mnti_data_hwB_qL hT d (le_refl m))) (by simpa only [dist_comm] using hvd))
      · exact False.elim ((deep_cleanWx_sep hcf ht hnm1
          (interval_q_leftDeep hg ht hnm1 (by omega) d.htriA) hwx).2.1 hvd)
      · exact Finset.mem_insert.mpr (Or.inl (mnti_left_apex_future hT d hfut hvd))
    · rcases hqN v hproc (by simpa only [dist_comm] using hvd) with he | hh
      · simp [he]
      · exact hch hh

/-- Data preserved by a clean-side exit. The missing triangle is not inserted
into a clean-run invariant: its two new corner vertices remain outside `proc`. -/
structure MntiOpenInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ) (wA wB : Plane) (Wx : Finset Plane)
    {L0 : Bool} (F : Open6Frontier M L0) : Prop where
  cov : Open6Cov C F (intVert C r m)
  qM : F.qM = some (ivQ C r m)
  compl : Open6Compl F (insert wA (insert wB (Wx ∪ runFutureSet C r (intLen C r) m)))
  p_nbs : unitNbs M.X F.pM ⊆ insert (ivP C r (m + 1)) (insert (ivQ C r m) F.charged)
  q_proc : ∀ x ∈ F.proc, dist x (ivQ C r m) = 1 → x = F.pM ∨ x ∈ F.charged
  future : ∀ y ∈ runFutureSet C r (intLen C r) m,
    y ∉ F.proc ∧ y ∉ F.charged ∧ F.sM ≠ some y
  wx : ∀ y ∈ Wx, y ∉ F.charged ∧ F.sM ≠ some y
  wA_fresh : wA ∉ F.proc ∧ wA ∉ F.charged ∧ F.sM ≠ some wA
  wB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged ∧ F.sM ≠ some wB

/-- Exact phase A from the clean-side exit invariant. All fourth-neighbor,
reserved-neighbor, complement, and charged-count obligations are derived. -/
theorem mnti_open_stepA {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0} {P : List DP6}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) m wA wB (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (aqL sa aw low : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hS : (∃ s, F.sM = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hlow : low = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2) :
    ∃ S : MidNtStepA F F.sM.isSome aqL sa
      (if low then min (2 - (if sa then 1 else 0))
        (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
       else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)),
      S.pA = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧ S.wA = wA ∧
      MidNtCov C S.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∧
      MidNtCompl S.nextFrontier (insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) m))) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc ∧
      SoundPoolMidNt S.nextFrontier (poolBridgeMidNtStepA L0 F.sM.isSome aqL sa
        (if low then min (2 - (if sa then 1 else 0))
          (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
         else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hD := d.hlen
  have hpA := hI.future (ivP C r (m + 1)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 1, by omega, by omega, rfl⟩⟩)
  have hpB := hI.future (ivP C r (m + 2)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 2, by omega, by omega, rfl⟩⟩)
  have hwA_ne_pa : wA ≠ ivP C r (m + 1) := by
    intro he
    have hh := (Finset.mem_filter.mp d.hA).2
    rw [he, dist_self] at hh
    norm_num at hh
  have hqne : ∀ q, F.qM = some q → q ≠ wA := by
    intro q hh
    have he : q = ivQ C r m := by simpa only [hI.qM, Option.some.injEq] using hh.symm
    exact he ▸ d.hneA.2.1.symm
  have hsout : sa = true → ∃ s ∈ mntiOutA C r m wA wB, s ∉ F.charged := by
    intro hs
    obtain ⟨s, hs, hd⟩ := hS.mpr hs
    have hss := F.hsM_spec s hs
    refine ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hss.1, hd⟩, ?_⟩, hss.2.2.1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hpA.2.2 hs
    · exact hss.2.2.2 _ hI.qM rfl
    · exact hI.wB_fresh.2.2 hs
  have hpA_s : ∀ s, F.sM = some s → dist (ivP C r (m + 1)) s ≠ 1 := by
    intro s hs hd
    have hn : s ∈ unitNbs M.X (ivP C r (m + 1)) :=
      Finset.mem_filter.mpr ⟨(F.hsM_spec s hs).1, hd⟩
    rw [mnti_data_neighborsA d] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with he | rfl | rfl | rfl
    · apply (F.hsM_spec s hs).2.1
      rw [he, ivP, ← hI.cov.hpM]
      exact F.hpM_mem
    · exact hpB.2.2 hs
    · exact (F.hsM_spec _ hs).2.2.2 _ hI.qM rfl
    · exact hI.wA_fresh.2.2 hs
  have hresult := mnti_stepA_compl_exact hg ht hnm1 d.hlen rfl rfl rfl
    hI.cov hI.compl hown hP rfl
    (by simpa only [ivP, next_intVert] using d.hdegA) d.htriA
    (by simpa only [next_intVert] using d.hnt)
    (by simpa only [next_intVert, Nat.add_assoc] using d.htriB)
    (by simpa only [ivQ, next_intVert] using hI.qM) wA wB d hL.mpr hW.mpr
    hI.wB_fresh.2.1 hsout hlow
    (by simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using mnti_data_neighborsA d)
    (by simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using
      And.intro d.hneA.1 (And.intro hwA_ne_pa (And.intro d.hneA.2.2 d.hneA.2.1)))
    (by simpa only [ivP, next_intVert] using
      And.intro hpA.1 (And.intro hpA.2.1
        (show ∀ s, F.sM = some s → s ≠ ivP C r (m + 1) from fun s hs he => hpA.2.2 (he ▸ hs))))
    (by simpa only [ivP, next_intVert, Nat.add_assoc] using And.intro hpB.1 hpB.2.1)
    ⟨hI.wA_fresh.1, hI.wA_fresh.2.1, hqne, fun s hs he => hI.wA_fresh.2.2 (he ▸ hs)⟩
    (by simpa only [ivP, next_intVert] using hpA_s)
    (by intro q hq hd; have he : q = ivQ C r m := by simpa only [hI.qM, Option.some.injEq] using hq.symm
        exact hL.mp (he ▸ hd))
    (fun s hs hd => hS.mp ⟨s, hs, hd⟩)
    (by simpa only [ivP, next_intVert] using mnti_stepA_known hg hcf ht hnm1 d hI.cov hI.qM hI.p_nbs hI.q_proc)
  simpa only [ivP, next_intVert] using hresult

private lemma corner_future_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {m : ℕ}
    {y : Plane} (hy : y ∈ runFutureSet C r (intLen C r) m) :
    y ≠ ivP C r m ∧ y ≠ ivQ C r m := by
  obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r (intLen C r) m).mp hy
  · obtain ⟨j, hj, hjD, rfl⟩ := hj
    by_cases he : j = m + 1
    · subst j
      refine ⟨?_, ?_⟩
      · have hn := C.poly.v_ne_next (intVert C r m)
        simpa only [next_intVert] using hn.symm
      · intro he
        have hd := (ivQ_dists C r m).2
        rw [he, dist_self] at hd
        norm_num at hd
    · exact ⟨(interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := j) (by omega) hjD).2.2.symm,
        (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := j) (by omega) hjD).2.2.symm⟩
  · obtain ⟨j, hj, hjD, rfl⟩ := hj
    refine ⟨(interval_p_q_dist_gt_one_right C r hT (j₁ := m) (j₂ := j) (by omega) hjD).2.2.symm, ?_⟩
    by_cases he : j = m + 1
    · subst j
      exact (ivQ_succ_ne C r hT (k := m) (by omega)).symm
    · exact (interval_q_q_dist_gt_one C r hT (j₁ := m) (j₂ := j) (by omega) hjD).2.2.symm

/-- Phase A preserves every vertex needed on the right, including the actual
last apex in a zero-column exit. -/
theorem mnti_stepA_right_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : MntiCornerData C r m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0} {Wx : Finset Plane}
    (hI : MntiOpenInv C r m wA wB Wx F)
    {hs aq sa : Bool} {ext : ℕ} (A : MidNtStepA F hs aq sa ext)
    (hp : A.pA = ivP C r (m + 1)) (hw : A.wA = wA) :
    (∀ y ∈ runFutureSet C r (intLen C r) (m + 1),
      y ∉ A.nextFrontier.proc ∧ y ∉ A.nextFrontier.charged) ∧
    (wB ∉ A.nextFrontier.proc ∧ wB ∉ A.nextFrontier.charged) := by
  classical
  have fresh : ∀ y, y ∉ F.proc → y ∉ F.charged → F.sM ≠ some y →
      y ≠ ivP C r (m + 1) → y ≠ wA → y ≠ ivQ C r m →
      y ∉ A.nextFrontier.proc ∧ y ∉ A.nextFrontier.charged := by
    intro y hyp hyc hys hya hyw hyq
    constructor
    · simpa only [MidNtStepA.nextFrontier, hp, hw, Finset.mem_insert, not_or] using ⟨hya, hyw, hyp⟩
    · change y ∉ insert F.pM (insOpt F.qM (insOpt F.sM F.charged))
      rw [Finset.mem_insert]
      push Not
      refine ⟨fun he => hyp (he ▸ F.hpM_mem), ?_⟩
      rw [hI.qM]
      simp only [insOpt, Finset.mem_insert, not_or]
      exact ⟨hyq, notMem_insOpt hyc (fun s hs he => hys (he.symm ▸ hs))⟩
  constructor
  · intro y hy
    have hy0 : y ∈ runFutureSet C r (intLen C r) m := by
      obtain ⟨hx, hp | hq⟩ := (mem_runFutureSet_iff C r _ _).mp hy
      · obtain ⟨j, hj, hjD, he⟩ := hp
        exact (mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inl ⟨j, by omega, hjD, he⟩⟩
      · obtain ⟨j, hj, hjD, he⟩ := hq
        exact (mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inr ⟨j, by omega, hjD, he⟩⟩
    have hh := hI.future y hy0
    apply fresh y hh.1 hh.2.1 hh.2.2 (corner_future_ne C r hT hy).1 _ (corner_future_ne C r hT hy0).2
    obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hy
    · obtain ⟨j, hj, hjD, rfl⟩ := hj
      by_cases he : j = m + 2
      · exact he ▸ d.hneA.2.2.symm
      · intro he
        have hd := mnti_data_hwA_pR hT d (by omega : m + 3 ≤ j) hjD
        rw [he, dist_self] at hd
        norm_num at hd
    · obtain ⟨j, hj, hjD, rfl⟩ := hj
      intro he
      have hd := mnti_data_hwA_qR hT d (by omega : m + 2 ≤ j) hjD
      rw [he, dist_self] at hd
      norm_num at hd
  · apply fresh wB hI.wB_fresh.1 hI.wB_fresh.2.1 hI.wB_fresh.2.2
      d.hneB.2.2 d.cross_nonadjacent.2.2.symm
    intro he
    have hd := mnti_data_hwB_qL hT d (le_refl m)
    rw [he, dist_self] at hd
    norm_num at hd

/-- A complete zero-right-side bridge, with the unchanged certified phase-A
and R0 pool operations. The left clean side is supplied through `MntiOpenInv`. -/
theorem mnti_open_R0_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {m : ℕ} (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = m + 3) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0} {P : List DP6}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) m wA wB (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (aqL sa aw aqR lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hS : (∃ s, F.sM = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR
        (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
        (poolBridgeMidNtStepA L0 F.sM.isSome aqL sa
          (if lowA then min (2 - (if sa then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) P))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨A, hpA, hwA, hcov, hcompl, ho, hPA⟩ :=
    mnti_open_stepA hg hcf ht hnm1 d hI hown hP aqL sa aw lowA hL hS hW hlowA
  have hf := mnti_stepA_right_fresh (hg.hT_bound t ht hnm1) d hI A hpA hwA
  have hpB := hf.1 (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))
    ((mem_runFutureSet_iff C _ _ _).mpr ⟨C.mem_X _, Or.inl ⟨m + 2, by omega, by omega, rfl⟩⟩)
  have hpD := hf.1 (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
    ((mem_runFutureSet_iff C _ _ _).mpr ⟨C.mem_X _, Or.inl ⟨m + 3, by omega, by omega, rfl⟩⟩)
  have hqB := hf.1 (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
    ((mem_runFutureSet_iff C _ _ _).mpr ⟨ivQ_mem_X C _ d.htriB, Or.inr ⟨m + 2, by omega, by omega, rfl⟩⟩)
  exact mnti_R0_finish_after_stepA hg hcf ht hnm1 htL hD A
    (by simpa only [hwA] using d) hcov (by simpa only [hwA, hD] using hcompl) ho hPA
    aw aqR lowB (by simpa only [hwA] using hW) hR (by simpa only [hwA] using hlowB)
    hpB hpD hf.2 hqB

/-- The whole right phase has exactly five modeled live neighbors. In particular,
no extra edge to a future column or to the next window block is assumed absent. -/
theorem mnti_stepB_known {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {L0 : Bool} {F : Open6Frontier M L0} {hs aq sa : Bool} {ext : ℕ}
    (A : MidNtStepA F hs aq sa ext) {wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m A.wA wB)
    (hcov : MidNtCov C A.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hwb : wB ∉ A.nextFrontier.proc ∧ wB ∉ A.nextFrontier.charged) :
    ∀ x, (x = A.pA ∨ x = A.wA ∨ x = wB) → ∀ v ∈ unitNbs M.X x,
      v ∈ insert A.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t)) m)) ∨ v ∈ A.nextFrontier.proc →
      v = A.pA ∨ v = A.wA ∨ v = wB ∨
      v = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∨
      v = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∨ v ∈ A.nextFrontier.charged := by
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hpA : A.pA = ivP C r (m + 1) := hcov.hpA
  intro x hx v hv hwhere
  have hd := (Finset.mem_filter.mp hv).2
  rcases hwhere with hw | hp
  · simp only [Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with he | he | hwx | hfut
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · obtain ⟨h1, h2, _, h4⟩ := mnti_data_Wx_sep hg hcf ht hnm1 d v hwx
      rcases hx with he | he | he
      · exact False.elim (h1 (by simpa only [he, hpA] using hd))
      · exact False.elim (h2 (he ▸ hd))
      · exact False.elim (h4 (he ▸ hd))
    · obtain ⟨hvX, hj | hj⟩ := (mem_runFutureSet_iff C r _ m).mp hfut
      · obtain ⟨j, hj, hjD, rfl⟩ := hj
        by_cases h1 : j = m + 1
        · exact Or.inl ((congrArg (ivP C r) h1).trans hpA.symm)
        by_cases h2 : j = m + 2
        · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg (ivP C r) h2))))
        have hj3 : m + 3 ≤ j := by omega
        apply False.elim
        rcases hx with he | he | he
        · exact (interval_p_p_dist_gt_one C r (j₁ := m + 1) (j₂ := j) (by omega) hjD).2.1
            (by simpa only [he, hpA] using hd)
        · exact (ne_of_gt (mnti_data_hwA_pR hT d hj3 hjD)) (he ▸ hd)
        · exact (ne_of_gt (mnti_data_hwB_pR hT d hj3 hjD)) (he ▸ hd)
      · obtain ⟨j, hj, hjD, rfl⟩ := hj
        by_cases h1 : j = m + 1
        · subst j
          exact False.elim (d.hnt (by simpa only [isTriEdge, ivQ, next_intVert] using hvX))
        by_cases h2 : j = m + 2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (ivQ C r) h2)))))
        have hj3 : m + 3 ≤ j := by omega
        apply False.elim
        rcases hx with he | he | he
        · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := j) (by omega) hjD).2.1
            (by simpa only [he, hpA] using hd)
        · exact (ne_of_gt (mnti_data_hwA_qR hT d (by omega) hjD)) (he ▸ hd)
        · exact (ne_of_gt (mnti_data_hwB_qR hT d hj3 hjD)) (he ▸ hd)
  · rcases hx with he | he | he
    · rcases midnt_stepA_processed_cover A x (Or.inl he) v hp hd with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh))))
    · rcases midnt_stepA_processed_cover A x (Or.inr he) v hp hd with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh))))
    · by_cases hvw : v = A.wA
      · exact Or.inr (Or.inl hvw)
      have hvp : v ≠ A.pA := by
        intro hh
        exact d.cross_nonadjacent.2.1 (by simpa only [he, hh, hpA] using hd)
      have hh := hcov.hcov_inner v hp hvp hvw
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.hB).1, by simpa only [he, dist_comm] using hd⟩)
      simp only [Finset.mem_insert] at hh
      rcases hh with hh | hh | hh
      · exact False.elim (hwb.1 (hh ▸ A.nextFrontier.hpA_mem))
      · exact False.elim (hwb.1 (hh ▸ A.nextFrontier.hwA_mem))
      · exact False.elim (hwb.2 hh)

/-- Right-apex separation from the processed set uses coverage and corner
geometry, so it also holds for an arbitrary merged clean-side history. -/
theorem mnti_right_apex_no_proc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {F : MidNtFrontier M} {wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : MntiCornerData C r m F.wA wB)
    (hcov : MidNtCov C F (intVert C r (m + 1)))
    (hq : ivQ C r (m + 2) ∉ F.proc ∧ ivQ C r (m + 2) ∉ F.charged) :
    ∀ x ∈ F.proc, dist x (ivQ C r (m + 2)) ≠ 1 := by
  intro x hx hd
  by_cases hp : x = F.pA
  · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := m + 2)
      (by omega) (by have := d.hlen; omega)).2.1 (by simpa only [hp, hcov.hpA] using hd)
  by_cases hw : x = F.wA
  · exact (ne_of_gt (mnti_data_hwA_qR hT d (le_refl _) (by have := d.hlen; omega))) (hw ▸ hd)
  have hh := hcov.hcov_inner x hx hp hw (Finset.mem_filter.mpr ⟨ivQ_mem_X C r d.htriB, hd⟩)
  simp only [Finset.mem_insert] at hh
  rcases hh with hh | hh | hh
  · exact hq.1 (hh ▸ F.hpA_mem)
  · exact hq.1 (hh ▸ F.hwA_mem)
  · exact hq.2 hh

/-- Actual right-corner step with the chosen reservation retained in the result.
The right flank is a charged, unprocessed vertex, as in the clean-run extraction interface. -/
theorem mnti_right_step_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {F : MidNtFrontier M} {wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : MntiCornerData C r m F.wA wB)
    (hcov : MidNtCov C F (intVert C r (m + 1)))
    (hpB : ivP C r (m + 2) ∉ F.proc ∧ ivP C r (m + 2) ∉ F.charged)
    (hpN : ivP C r (m + 3) ∉ F.proc ∧ ivP C r (m + 3) ∉ F.charged)
    (hqB : ivQ C r (m + 2) ∉ F.proc ∧ ivQ C r (m + 2) ∉ F.charged)
    (hwB : wB ∉ F.proc ∧ wB ∉ F.charged)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc)
    (aw aqR ra low : Bool)
    (hW : dist F.wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C r (m + 2)) = 1 ↔ aqR = true)
    (hS : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlow : low = true → (mntiOutB C r m F.wA wB).card ≤ 2)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C r (m + 2)) ∩ (F.charged \ insOpt r1 ∅)).card ≤ qe) :
    ∃ S : MidNtToRunStep F r1.isSome aw aqR ra
      (if low then min (2 - (if ra then 1 else 0))
        (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
       else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe,
      S.pB = ivP C r (m + 2) ∧ S.wB = wB ∧ S.qB = ivQ C r (m + 2) ∧ S.r1 = r1 := by
  classical
  have hn := mnti_data_neighborsB d
  have hpA : F.pA = ivP C r (m + 1) := hcov.hpA
  have hp_ch : ∀ s ∈ F.charged, dist (ivP C r (m + 2)) s ≠ 1 := by
    intro s hs hd
    have hh : s ∈ unitNbs M.X (ivP C r (m + 2)) := Finset.mem_filter.mpr ⟨F.hcharged_sub hs, hd⟩
    rw [hn] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with he | he | he | he
    · exact F.hpA_not_ch (hpA.symm ▸ (he ▸ hs))
    · exact hpN.2 (he ▸ hs)
    · exact hqB.2 (he ▸ hs)
    · exact hwB.2 (he ▸ hs)
  have hwb_only : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA := by
    intro x hx hd
    by_cases hw : x = F.wA
    · exact ⟨hW.mp (hw ▸ hd), hw⟩
    have hp : x ≠ F.pA := by
      intro he
      exact d.cross_nonadjacent.2.1 (by simpa only [he, hpA, dist_comm] using hd)
    have hh := hcov.hcov_inner x hx hp hw (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.hB).1, hd⟩)
    simp only [Finset.mem_insert] at hh
    rcases hh with hh | hh | hh
    · exact False.elim (hwB.1 (hh ▸ F.hpA_mem))
    · exact False.elim (hwB.1 (hh ▸ F.hwA_mem))
    · exact False.elim (hwB.2 hh)
  have hreserved : ra = true → ∃ s ∈ mntiOutB C r m F.wA wB, s ∉ F.charged \ insOpt r1 ∅ := by
    intro h
    obtain ⟨s, hs, hd⟩ := hS.mpr h
    have hsc := (hr s hs).1
    refine ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨F.hcharged_sub hsc, hd⟩, ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hpB.2 hsc
      · exact hqB.2 hsc
      · exact F.hwA_not_ch hsc
    · intro hh
      exact (Finset.mem_sdiff.mp hh).2 (by simp [hs, insOpt])
  have hbudget := mnti_right_mode_budget d aqR aw ra low hR.mpr hW.mpr
    (fun h => hpB.2 (Finset.mem_sdiff.mp h).1)
    (fun h => hqB.2 (Finset.mem_sdiff.mp h).1)
    (fun h => F.hwA_not_ch (Finset.mem_sdiff.mp h).1) hreserved hlow
  have hpw : ivP C r (m + 2) ≠ wB := by
    intro he
    have hh := (Finset.mem_filter.mp d.hB).2
    rw [he, dist_self] at hh
    norm_num at hh
  let S : MidNtToRunStep F r1.isSome aw aqR ra
      (if low then min (2 - (if ra then 1 else 0))
        (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
       else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe :=
    { pB := ivP C r (m + 2)
      wB := wB
      qB := ivQ C r (m + 2)
      r1 := r1
      hpB_X := C.mem_X _
      hwB_X := (Finset.mem_filter.mp d.hB).1
      hqB_X := ivQ_mem_X C r d.htriB
      hr1_eq := rfl
      hpB_fresh := ⟨hpB.1, hpB.2, hpw, (cut_ex_ivQ_ne_base C r (m + 2)).1.symm⟩
      hwB_fresh := ⟨hwB.1, hwB.2, d.hneB.2.1⟩
      hqB_fresh := hqB
      hpB_only_pA := by
        intro x hx hd
        have hh : x ∈ unitNbs M.X (ivP C r (m + 2)) :=
          Finset.mem_filter.mpr ⟨F.hproc_sub hx, by simpa only [dist_comm] using hd⟩
        rw [hn] at hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with he | he | he | he
        · exact he.trans hpA.symm
        · exact False.elim (hpN.1 (he ▸ hx))
        · exact False.elim (hqB.1 (he ▸ hx))
        · exact False.elim (hwB.1 (he ▸ hx))
      hpB_ext := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hp_ch x (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
          (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      hwB_only_wA := hwb_only
      hwB_ext := hbudget
      hqB_no_proc := mnti_right_apex_no_proc hT d hcov hqB
      hqB_ext := hqe
      hwB_qB := hR.mp
      hr1_spec := by
        intro s hs
        obtain ⟨hsc, hsp⟩ := hr s hs
        refine ⟨F.hcharged_sub hsc, ?_, ?_, fun hd => hS.mp ⟨s, hs, hd⟩⟩
        · simp only [Finset.mem_insert]
          rintro (rfl | rfl | rfl | hh)
          · exact hpB.2 hsc
          · exact hqB.2 hsc
          · exact hwB.2 hsc
          · exact hsp hh
        · intro x hx hd
          rcases Finset.mem_insert.mp hx with he | hx
          · exact False.elim (hp_ch s hsc (he ▸ hd))
          · rcases Finset.mem_insert.mp hx with he | hx
            · exact Or.inl he
            · exact Or.inr ⟨hx, hsc⟩ }
  exact ⟨S, rfl, rfl, rfl, rfl⟩

/-- Positive-right-side phase B, retaining the actual right-flank identity.
No generic corner separation or neighbor-count oracle is required. -/
theorem mnti_stepB_compl_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hD : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {L0 : Bool} {F : Open6Frontier M L0} {hs aq sa : Bool} {ext : ℕ}
    (A : MidNtStepA F hs aq sa ext) {wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m A.wA wB)
    (hcov : MidNtCov C A.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hcompl : MidNtCompl A.nextFrontier (insert A.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
      runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) m))))
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) A.nextFrontier.proc)
    {P : List DPMidNt} (hP : SoundPoolMidNt A.nextFrontier P)
    (hf : ∀ y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1),
      y ∉ A.nextFrontier.proc ∧ y ∉ A.nextFrontier.charged)
    (hwB : wB ∉ A.nextFrontier.proc ∧ wB ∉ A.nextFrontier.charged)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ A.nextFrontier.charged ∧ s ∉ A.nextFrontier.proc)
    (aw aqR ra low : Bool)
    (hW : dist A.wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (hS : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlow : low = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m A.wA wB).card ≤ 2)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∩
      (A.nextFrontier.charged \ insOpt r1 ∅)).card ≤ qe) :
    ∃ S : MidNtToRunStep A.nextFrontier r1.isSome aw aqR ra
      (if low then min (2 - (if ra then 1 else 0))
        (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
       else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe,
      S.pB = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∧ S.wB = wB ∧
      S.qB = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∧ S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      RunCompl S.nextFrontier (insert A.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) m))) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc ∧
      (unitNbs M.X S.pB ⊆ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
        (insert S.qB S.nextFrontier.charged)) ∧
      SoundPool10 S.nextFrontier (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if low then min (2 - (if ra then 1 else 0))
          (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hpA : A.nextFrontier.pA = ivP C r (m + 1) := hcov.hpA
  have hpB := hf (ivP C r (m + 2)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 2, by omega, by omega, rfl⟩⟩)
  have hpN := hf (ivP C r (m + 3)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 3, by omega, by omega, rfl⟩⟩)
  have hqB := hf (ivQ C r (m + 2)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨ivQ_mem_X C r d.htriB, Or.inr ⟨m + 2, by omega, by omega, rfl⟩⟩)
  obtain ⟨S, hSp, hSw, hSq, hSr⟩ := mnti_right_step_reserved (hg.hT_bound t ht hnm1) d hcov
    hpB hpN hqB hwB r1 hr aw aqR ra low hW hR hS hlow qe hqe
  have hclosed : ∀ v, (v = A.pA ∨ v = A.wA ∨ v = wB ∨ v = ivP C r (m + 2) ∨
      v = ivQ C r (m + 2) ∨ v ∈ A.nextFrontier.charged) →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    by_cases hvr : S.r1 = some v
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvr))))))
    have hvn : v ∉ insOpt S.r1 ∅ := by simp [mem_insOpt_iff, hvr]
    rcases hv with he | he | he | he | he | hc
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [MidNtStepA.nextFrontier, he], hvn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [MidNtStepA.nextFrontier, he], hvn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [← hSw, he], hvn⟩)
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr (Or.inl (he.trans hSp.symm)))
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr (Or.inr (Or.inl (he.trans hSq.symm))))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by simp [hc], hvn⟩)
  have hclose : ∀ x, (x = A.nextFrontier.pA ∨ x = A.nextFrontier.wA ∨ x = S.wB) →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro x hx
    apply unitNbs_subset_of_midNtCompl hcompl (fun v hv => hclosed v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))
    intro v hv hw
    exact hclosed v (mnti_stepB_known hg hcf ht hnm1 A d hcov hwB x (by simpa only [hSw, MidNtStepA.nextFrontier] using hx) v hv hw)
  obtain ⟨hc, hPS⟩ := outer_bridgeMidNtToRun_cov C hcov hP S
    (by simpa only [next_intVert, Nat.add_assoc] using hSp) hclose
  refine ⟨S, hSp, hSw, hSq, hSr, by simpa only [next_intVert, Nat.add_assoc] using hc,
    runCompl_midNtToRun S hcompl, ?_, ?_, hPS⟩
  · change OwnedBefore _ _ _ _ _ (insert S.pB (insert S.qB (insert S.wB A.nextFrontier.proc)))
    rw [hSp, hSq, hSw]
    apply ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (by omega))
    apply ownedBefore_succ_insert ht (interval_q_leftDeep hg ht hnm1 (by omega) d.htriB)
    have hb : wB ∈ bdIntNbs M.X C (intVert C r (m + 2)) := by
      unfold bdIntNbs
      rw [prev_intVert_succ, next_intVert]
      exact Finset.mem_erase.mpr ⟨d.hneB.2.2, Finset.mem_erase.mpr ⟨d.hneB.1, d.hB⟩⟩
    have hL := interval_midnt_wB_leftDeep hg ht hnm1 (e := m + 1) (by omega) (by omega) d.hnt
      (by simpa only [Nat.add_sub_cancel] using d.htriA) d.htriB
      (by simpa only [Nat.add_assoc] using hb) (by simpa only [Nat.add_assoc] using d.hneB.2.1)
    exact ownedBefore_succ_insert ht hL hown
  · intro v hv
    rw [hSp, mnti_data_neighborsB d] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    obtain ⟨hwb_ch, hpa_ch, _⟩ := midNtToRun_next_charged_mem S
    rcases hv with he | he | he | he
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he ▸ (hpA ▸ hpa_ch)))
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (he.trans hSq.symm)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he ▸ (hSw ▸ hwb_ch)))

/-- The next-window marker is separated from every earlier apex, including a
phantom apex over a non-triangular edge. Only the last inner edge must be triangular. -/
theorem window_cleanWx_sep_all {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hlast : ∀ j, j + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      (∀ j, j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
        ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
        ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y) := by
  intro y hy
  obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hlastj : j + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)
    · exact (deep_cleanWx_sep hcf ht hnm1 (interval_q_leftDeep hg ht hnm1 hj (hlast j hlastj)) hy).2
    have hA := deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := j) (by omega)) hy
    have hB := deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := j + 1) (by omega)) hy
    refine ⟨?_, fun he => ?_⟩
    · rw [hye]
      exact interval_phantom_apex_sep C _ (hg.hT_bound t ht hnm1) hj
        (by rw [dist_comm, ← hye]; exact hA.1) (by rw [dist_comm, ← hye]; exact hB.1)
    · have hd := (ivQ_dists C (cycShift (numIntervals_pos C) r0 t) j).1
      rw [he] at hd
      exact hA.2.1 hd
  · rw [hye]
    exact cut_ex_ivP_ne C _ (by omega) le_rfl

/-- Phase A preserves the next-window marker's uncharged status. -/
theorem mnti_stepA_Wx_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) m wA wB (cleanWx C nodeGeom r0 rule t) F)
    {hs aq sa : Bool} {ext : ℕ} (A : MidNtStepA F hs aq sa ext) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ A.nextFrontier.charged := by
  intro y hy
  have hD := d.hlen
  have hpsep := deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := m) (by omega)) hy
  have hqsep := deep_cleanWx_sep hcf ht hnm1 (interval_q_leftDeep hg ht hnm1 (by omega) d.htriA) hy
  change y ∉ insert F.pM (insOpt F.qM (insOpt F.sM F.charged))
  simp only [Finset.mem_insert, not_or]
  refine ⟨?_, ?_⟩
  · intro he
    exact hpsep.2.2 (by simpa only [hI.cov.hpM] using he.symm)
  · rw [hI.qM]
    simp only [insOpt, Finset.mem_insert, not_or]
    refine ⟨hqsep.2.2.symm, ?_⟩
    exact notMem_insOpt (hI.wx y hy).1 (fun s hs he => (hI.wx y hy).2 (he.symm ▸ hs))

/-- Right-side merged invariant after an actual non-triangular corner.
Only the chosen right-flank state and the subsequent triangular strip are inputs. -/
theorem mnti_right_reentry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hD : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : MidNtFrontier M} {wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m F.wA wB)
    (hcov : MidNtCov C F (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    {has_rR aw aqR ra : Bool} {ext qe : ℕ} (S : MidNtToRunStep F has_rR aw aqR ra ext qe)
    (hp : S.pB = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) (hw : S.wB = wB)
    (hq : S.qB = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
    (hc : RunFrontierCov C S.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))
    (hcompl : RunCompl S.nextFrontier (insert F.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
      runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) m))))
    (ho : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc)
    (hnbs : unitNbs M.X S.pB ⊆ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)) (insert S.qB S.nextFrontier.charged))
    (hf : ∀ y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1), y ∉ F.proc ∧ y ∉ F.charged)
    (hwx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F.charged)
    (hr : ∀ y, S.r1 = some y → y ∈ F.charged ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 3)) y ≠ 1)
    (htri : ∀ j, m + 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2) ∅ S.nextFrontier := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hpA : F.pA = ivP C r (m + 1) := hcov.hpA
  have hf' : ∀ y ∈ runFutureSet C r (intLen C r) (m + 2), y ∉ F.proc ∧ y ∉ F.charged := by
    intro y hy
    obtain ⟨hx, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hy
    · obtain ⟨j, hj, hjD, he⟩ := hj
      exact hf y ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inl ⟨j, by omega, hjD, he⟩⟩)
    · obtain ⟨j, hj, hjD, he⟩ := hj
      exact hf y ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inr ⟨j, by omega, hjD, he⟩⟩)
  have hW : ∀ v ∈ insert F.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) m)),
      v ∈ cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) (m + 2) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have hpold : F.proc ⊆ S.nextFrontier.proc := fun _ hh =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with he | he | hWx | hfu
    · exact Or.inr (Or.inl (he ▸ hpold F.hwA_mem))
    · exact Or.inr (Or.inl (by rw [he, ← hw]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    · exact Or.inl (Finset.mem_union_left _ hWx)
    · obtain ⟨hx, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hfu
      · obtain ⟨j, hj, hjD, he⟩ := hj
        by_cases h1 : j = m + 1
        · exact Or.inr (Or.inl (by rw [he, h1, ← hpA]; exact hpold F.hpA_mem))
        by_cases h2 : j = m + 2
        · exact Or.inr (Or.inl (by rw [he, h2, ← hp]; exact S.nextFrontier.hp_mem))
        · exact Or.inl (Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inl ⟨j, by omega, hjD, he⟩⟩))
      · obtain ⟨j, hj, hjD, he⟩ := hj
        by_cases h1 : j = m + 1
        · subst j
          exact False.elim (d.hnt (by simpa only [isTriEdge, ivQ, next_intVert] using (show ivQ C r (m + 1) ∈ M.X from he ▸ hx)))
        by_cases h2 : j = m + 2
        · exact Or.inr (Or.inl (by rw [he, h2, ← hq]; exact S.nextFrontier.hq_mem))
        · exact Or.inl (Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inr ⟨j, by omega, hjD, he⟩⟩))
  have hwbF : S.wB ∉ runFutureSet C r (intLen C r) (m + 2) := by
    rw [hw]
    intro hh
    obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hh
    · obtain ⟨j, hj, hjD, he⟩ := hj
      have hd := mnti_data_hwB_pR (hg.hT_bound t ht hnm1) d (by omega) hjD
      rw [← he, dist_self] at hd
      norm_num at hd
    · obtain ⟨j, hj, hjD, he⟩ := hj
      have hd := mnti_data_hwB_qR (hg.hT_bound t ht hnm1) d (by omega) hjD
      rw [← he, dist_self] at hd
      norm_num at hd
  have hwr : ∀ y, S.r1 = some y → y ∉ cleanWx C nodeGeom r0 rule t ∧
      y ∉ runFutureSet C r (intLen C r) (m + 2) ∧ dist (ivQ C r (m + 3)) y ≠ 1 := by
    intro y hy
    exact ⟨fun hh => hwx y hh (hr y hy).1, fun hh => (hf' y hh).2 (hr y hy).1, (hr y hy).2⟩
  have hWx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F.charged ∧ y ≠ S.wB ∧ y ≠ F.wA := by
    intro y hy
    obtain ⟨ha, _, hb, _⟩ := mnti_data_Wx_sep hg hcf ht hnm1 d y hy
    refine ⟨hwx y hy, ?_, ?_⟩
    · intro he
      exact hb (by rw [he, hw]; exact (Finset.mem_filter.mp d.hB).2)
    · intro he
      exact ha (by rw [he]; exact (Finset.mem_filter.mp d.hA).2)
  refine ⟨?_, by simpa only [blockOf_succ] using ho⟩
  simpa only [Nat.add_assoc] using mergedTCore_of_midnt_cov C r (hg.hT_bound t ht hnm1)
    S (c := m + 1) (by omega) (le_refl _) hpA
    (by simpa only [Nat.add_assoc] using hp) (by simpa only [Nat.add_assoc] using hq)
    (by simpa only [Nat.add_assoc] using hc) hcompl
    (by simpa only [Nat.add_assoc] using hW) (by simpa only [Nat.add_assoc] using hnbs)
    (by simpa only [Nat.add_assoc] using hf') (by simpa only [Nat.add_assoc] using hwbF)
    (by simpa only [Nat.add_assoc] using hwr) (window_cleanWx_sep_all hg hcf ht hnm1 (fun j hj => by
      by_cases he : j = m + 2
      · exact he ▸ d.htriB
      · exact htri j (by omega) (by omega))) hWx hcov
    (by simpa only [Nat.add_assoc] using htri)

/-- The exact charged set after phase A, independent of the proof chosen for that step. -/
noncomputable def mntiPhaseACharged {M : MinimalCounterexample19_72} {L0 : Bool}
    (F : Open6Frontier M L0) : Finset Plane :=
  insert F.pM (insOpt F.qM (insOpt F.sM F.charged))

/-- The two certified non-triangular steps re-enter the merged clean-run invariant.
Both low-side choices are optional and use the exact reserved-neighbor subtraction. -/
theorem mnti_open_to_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hD : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0} {P : List DP6}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) m wA wB (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (aqL sa aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hSL : (∃ s, F.sM = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ s, r1 = some s → s ∈ mntiPhaseACharged F ∧
      s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (insert wA F.proc) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 3)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∩
      (mntiPhaseACharged F \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ G : RunFrontier M, G.rCur = r1 ∧ G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2) ∅ G ∧
      SoundPool10 G (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0))
          (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA L0 F.sM.isSome aqL sa
          (if lowA then min (2 - (if sa then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) P)) := by
  obtain ⟨A, hpA, hwA, hcov, hcompl, ho, hPA⟩ :=
    mnti_open_stepA hg hcf ht hnm1 d hI hown hP aqL sa aw lowA hL hSL hW hlowA
  have hf := mnti_stepA_right_fresh (hg.hT_bound t ht hnm1) d hI A hpA hwA
  have dr : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m A.wA wB := by rwa [hwA]
  have hr' : ∀ s, r1 = some s → s ∈ A.nextFrontier.charged ∧ s ∉ A.nextFrontier.proc := by
    intro s hs
    exact ⟨(hr s hs).1, by simpa only [MidNtStepA.nextFrontier, hpA, hwA] using (hr s hs).2.1⟩
  obtain ⟨S, hSp, hSw, hSq, hSr, hc, hcomp, hoS, hnbs, hPS⟩ :=
    mnti_stepB_compl_reserved hg hcf ht hnm1 hD A dr hcov
      (by simpa only [hwA] using hcompl) ho hPA hf.1 hf.2 r1 hr' aw aqR ra lowB
      (by simpa only [hwA] using hW) hR hSR (by simpa only [hwA] using hlowB) qe hqe
  have hcore := mnti_right_reentry hg hcf ht hnm1 hD dr hcov S hSp hSw hSq hc hcomp hoS hnbs
    hf.1 (mnti_stepA_Wx_fresh hg hcf ht hnm1 d hI A)
    (fun s hs => ⟨(hr s (hSr ▸ hs)).1, (hr s (hSr ▸ hs)).2.2⟩) htri
  exact ⟨S.nextFrontier, hSr, rfl, rfl, rfl, hcore, hPS⟩
/-- Exact non-triangular corner composition followed by an abstract certified clean
run and the standard junction extraction. Zero-column right exits use `mnti_open_R0_bridge`. -/
theorem mnti_corner_bridge_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hD : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {L0 : Bool} {F : Open6Frontier M L0} {P : List DP6}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) m wA wB (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (aqL sa aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hSL : (∃ s, F.sM = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ s, r1 = some s → s ∈ mntiPhaseACharged F ∧
      s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (insert wA F.proc) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 3)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∩
      (mntiPhaseACharged F \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2) ∅ G →
      SoundPool10 G (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0))
          (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA L0 F.sM.isSome aqL sa
          (if lowA then min (2 - (if sa then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    mnti_open_to_merged hg hcf ht hnm1 hD d hI hown hP aqL sa aw aqR ra lowA lowB
      hL hSL hW hR r1 hr hSR hlowA hlowB qe hqe htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM⟩ := hclean G hrG htG hsG hnG hiG hPG
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 2
    · exact he ▸ d.htriB
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_std_gen hg hcf ht hnm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM false hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) (by decide : (0 : ℕ) ≠ 2) (by simp)
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- A future corner vertex outside the clean strip must be explicitly reserved.
An empty reservation set cannot supply the uncharged corner-entry contract. -/
theorem mergedT_corner_reservation_necessary {M : MinimalCounterexample19_72}
    {C : OuterBoundary M.X} {r : Fin (numIntervals C)} {E m : ℕ}
    {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) {y : Plane}
    (hyX : y ∈ M.X) (hyp : y ∉ F.proc) (hyc : y ∉ F.charged)
    (hyd : y ∉ runDeferred F) (hyWx : y ∉ Wx) (hyf : y ∉ runFutureSet C r E m) : y ∈ U := by
  by_contra hyU
  have hn : y ∉ Wx ∪ runFutureSet C r E m ∪ U := by
    simpa only [Finset.mem_union, not_or] using And.intro (And.intro hyWx hyf) hyU
  exact (Finset.mem_union.mp (h.hcompl y hyX hn hyp)).elim hyc hyd


private lemma cos_rev (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

/-- A corner sector separates its vertex from a merged apex to the left.
The two sector anchors may straddle a non-triangular edge. -/
theorem corner_sector_merged_left_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {a b c j : ℕ} {u : Plane} {γ : ℝ}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hja : j ≤ a) (haD : a < intLen C r) (hjb : j ≤ b) (hbD : b < intLen C r)
    (hjc : j + 2 ≤ c) (hcD : c ≤ intLen C r)
    (hu : u = ivP C r c + uVec γ)
    (hlo : walkAngle C (deg3Idx C r) b + 2 * Real.pi / 3 ≤ γ)
    (hhi : γ ≤ walkAngle C (deg3Idx C r) a + Real.pi / 3)
    (hdist : 1 ≤ dist u (ivQ C r (j + 1)))
    (hang : walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3) :
    1 < dist u (mergedApex C r j) := by
  have hpi := Real.pi_pos
  let θ := fun n => walkAngle C (deg3Idx C r) n
  have hedge : ∀ n, ivP C r (n + 1) - ivP C r n = uVec (θ n) :=
    fun n => edge_uVec_eq C (deg3Idx C r) n
  have hq : ivQ C r (j + 1) = ivP C r (j + 2) + uVec (θ (j + 1) + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (hedge (j + 1))
  have ht : mergedApex C r j - ivQ C r (j + 1) = uVec (θ j + 2 * Real.pi / 3) := by
    have h := qInt_eq_add_uVec_right (hedge j)
    change ivQ C r j = ivP C r (j + 1) + uVec (θ j + 2 * Real.pi / 3) at h
    unfold mergedApex
    rw [h]; abel
  have htne : mergedApex C r j ≠ ivQ C r (j + 1) := by
    intro he
    have h := mergedApex_dist_right C r j
    rw [he, dist_self] at h; norm_num at h
  refine one_lt_dist_of_dot_nonpos hdist htne ?_
  have hdiff : u - ivQ C r (j + 1) =
      (∑ n ∈ Finset.Ico (j + 2) c, uVec (θ n)) + uVec γ -
        uVec (θ (j + 1) + 2 * Real.pi / 3) := by
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j + 2 ≤ c)
    change ivP C r c - ivP C r (j + 2) = _ at hsum
    rw [hu, hq, ← hsum]; abel
  rw [hdiff, ht, dot2_sub_left, dot2_add_left]
  have hsum : dot2 (∑ n ∈ Finset.Ico (j + 2) c, uVec (θ n))
      (uVec (θ j + 2 * Real.pi / 3)) ≤ 0 := by
    rw [dot2_sum_left]
    refine Finset.sum_nonpos fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hb := interval_walkAngle_span C r hT (k₁ := j) (k₂ := n) (by omega) (by omega)
    rw [dot2_uVec_eq_cos, cos_rev]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hc1 : dot2 (uVec γ) (uVec (θ j + 2 * Real.pi / 3)) ≤ 1 / 2 := by
    rw [dot2_uVec_eq_cos, cos_rev, ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := a) (by omega) (by omega)
    have h2 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := b) (by omega) (by omega)
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    · dsimp [θ]; linarith
    · dsimp [θ]; linarith
  have hc2 : 1 / 2 ≤ dot2 (uVec (θ (j + 1) + 2 * Real.pi / 3))
      (uVec (θ j + 2 * Real.pi / 3)) := by
    rw [dot2_uVec_eq_cos, cos_rev,
      show θ j + 2 * Real.pi / 3 - (θ (j + 1) + 2 * Real.pi / 3) = θ j - θ (j + 1) by ring,
      ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) (by omega)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; linarith) (by linarith) hang
  linarith

/-- Both non-triangular corner neighbors are separated from the last merged apex.
The only clean-column hypothesis is the actual last left column. -/
theorem mnti_last_merged_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : MntiCornerData C r m wA wB)
    (hm : 1 ≤ m) (hclean : CleanAt C r (m - 1))
    (hmerge : Erdos1066.Lower19_72.OuterV10Geom.MergedAt C r (m - 1)) :
    1 < dist wA (mergedApex C r (m - 1)) ∧ 1 < dist wB (mergedApex C r (m - 1)) := by
  have hD := d.hlen
  have he : m - 1 + 1 = m := by omega
  have hang := (cleanAt_conc_le_600_of_merged hclean hmerge.1 hmerge.2).2
  rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
  have hdistA : 1 ≤ dist wA (ivQ C r (m - 1 + 1)) := by
    rw [he]
    exact M.hX (Finset.mem_filter.mp d.hA).1 (ivQ_mem_X C r d.htriA) d.hneA.2.1
  have hdistB : 1 ≤ dist wB (ivQ C r (m - 1 + 1)) := by
    rw [he]
    exact le_of_lt (mnti_data_hwB_qL hT d (le_refl m))
  obtain ⟨huA, _, hloA, hhiA⟩ := mnti_data_sectorA d
  obtain ⟨huB, hloB, _, hhiB⟩ := mnti_data_sectorB d
  exact ⟨corner_sector_merged_left_sep (a := m) (b := m + 2) (c := m + 1)
      hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      huA hloA hhiA hdistA hang,
    corner_sector_merged_left_sep (a := m) (b := m + 2) (c := m + 2)
      hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      huB hloB hhiB hdistB hang⟩

private lemma upper_not_adj_clean_boundary {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {s : Plane} (hm : 1 ≤ m) (hmD : m < intLen C r)
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (hc : CleanAt C r (m - 1))
    (hs : s ∈ v10Upper C r m) : dist (ivP C r m) s ≠ 1 := by
  classical
  have he : m - 1 + 1 = m := by omega
  have he2 : m - 1 + 2 = m + 1 := by omega
  rw [v10Upper_eq hm] at hs
  obtain ⟨hsN, hsout⟩ := Finset.mem_sdiff.mp hs
  have hn := (deg4_tri_tri_unitNbs C (intVert C r (m - 1 + 1)))
    hc.1 (by rw [prev_intVert_succ]; exact hc.2.2) hc.2.1
  have hn' := hn.2.2.2.2.2.2.2
  rw [prev_intVert_succ, next_intVert] at hn'
  change unitNbs M.X (ivP C r (m - 1 + 1)) =
    {ivP C r (m - 1), ivP C r (m - 1 + 2), ivQ C r (m - 1), ivQ C r (m - 1 + 1)} at hn'
  rw [he, he2] at hn'
  intro hd
  have hh : s ∈ unitNbs M.X (ivP C r m) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsN).1, hd⟩
  rw [hn'] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m - 1) (j₂ := m) (by omega) hmD).2.1
      (by simpa only [dist_comm] using (Finset.mem_filter.mp hsN).2)
  · exact hsout (by simp)
  · exact hsout (by simp)
  · have hh := (Finset.mem_filter.mp hsN).2
    rw [dist_self] at hh
    norm_num at hh

private lemma merged_flank_info {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hI : MergedTCore C r E m Wx U F) {s : Plane}
    (hs : s ∈ insOpt F.sPrev (insOpt F.rCur F.charged)) :
    s ∈ M.X ∧ s ∉ Wx ∧ s ∉ runFutureSet C r E m ∧ ∀ u ∈ U, s ≠ u := by
  have hc : s ∈ F.charged ∪ runDeferred F := by
    rcases mem_insOpt_iff.mp hs with hh | hh
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff F s).mpr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))
    · rcases mem_insOpt_iff.mp hh with hh | hh
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff F s).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
      · exact Finset.mem_union_left _ hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases mem_insOpt_iff.mp hs with hh | hh
    · exact (F.hs_sub s hh).1
    · rcases mem_insOpt_iff.mp hh with hh | hh
      · exact (F.hr_sub s hh).1
      · exact F.hcharged_sub hh
  · intro hw
    rcases mem_insOpt_iff.mp hs with hh | hh
    · exact (hI.hsPrev_spec s hh).1 hw
    · rcases mem_insOpt_iff.mp hh with hh | hh
      · exact (hI.hrCur_spec s hh).1 hw
      · exact hI.hWx_ch s hw hh
  · intro hf
    exact (Finset.mem_union.mp hc).elim (hI.hfresh s hf).2 (hI.fut_not_deferred hf)
  · intro u hu he
    have hh := hI.hU u hu
    exact (Finset.mem_union.mp (he ▸ hc)).elim hh.2.2.1 hh.2.2.2.1

/-- The provider's reserved-corner and merged-apex provenance contract yields
an exact open entry. The deferred merged apex is separated geometrically. -/
theorem mnti_open_of_merged_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {Wx : Finset Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : MntiCornerData C r m wA wB)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTCore C r (intLen C r) m Wx {wA, wB} F) (hP : SoundPool10 F P)
    (hclean : CleanAt C r (m - 1))
    (ht : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C r (m - 1) ∧ x = mergedApex C r (m - 1))
    (sM : Option Plane)
    (hsM : ∀ s, sM = some s → s ∈ v10Upper C r m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 has_R has_L : Bool)
    (hs : F.sPrev.isSome = (L4_ge_2 && has_R && !F.tPrev.isSome))
    (hr : F.rCur.isSome = (has_L && !F.tPrev.isSome)) :
    ∃ G : Open6Frontier M false, G.proc = F.proc ∧ G.sM = sM ∧
      G.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      MntiOpenInv C r m wA wB Wx G ∧
      SoundPool6 G (poolExtractRunToOpen6 L4_ge_2 has_R sM.isSome has_L F.tPrev.isSome P) := by
  classical
  have hD := d.hlen
  have hwa := hI.hU wA (by simp)
  have hwb := hI.hU wB (by simp)
  have htU : ∀ x, F.tPrev = some x → ∀ u ∈ ({wA, wB} : Finset Plane), dist x u ≠ 1 := by
    intro x hx u hu
    obtain ⟨hm, hmerge, rfl⟩ := ht x hx
    have hsep := mnti_last_merged_sep hT d (by omega) hclean hmerge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simpa only [dist_comm] using ne_of_gt hsep.1
    · simpa only [dist_comm] using ne_of_gt hsep.2
  have hsel := fun s hh => merged_flank_info hI (hsM s hh).2.1
  obtain ⟨G, hGp, hGpm, hGq, hGs, hGch, hGc, hGcompl, hPG⟩ :=
    mergedTCore_extract_open6Compl_any_flank C r hI hP sM
      (fun s hh => ⟨(hsel s hh).1, (hsM s hh).2.2,
        fun he => (hsel s hh).2.2.1 (he.symm ▸ ivP_mem_runFutureSet C r (by omega) (by omega))⟩)
      (fun x hx u hu hd => False.elim (htU x hx u hu hd)) hs hr
  have hch : ∀ y, y ∈ G.charged ↔
      (F.tPrev = some y ∨ F.sPrev = some y ∨ F.rCur = some y ∨ y ∈ F.charged) ∧ sM ≠ some y := by
    intro y
    rw [hGch]
    simp only [Finset.mem_sdiff, mem_insOpt_iff, Finset.notMem_empty, or_false]
  have hch_old : ∀ y ∈ F.charged, sM ≠ some y → y ∈ G.charged :=
    fun y hy hn => (hch y).mpr ⟨Or.inr (Or.inr (Or.inr hy)), hn⟩
  have hfree : ∀ y, y ∉ F.charged → y ∉ runDeferred F → y ∉ G.charged := by
    intro y hy hd hh
    rcases (hch y).mp hh |>.1 with hh | hh | hh | hh
    · exact hd ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inl hh))))
    · exact hd ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))
    · exact hd ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
    · exact hy hh
  refine ⟨G, hGp, hGs, hGch, ⟨hGc, hGq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hPG⟩
  · have he : insert wA (insert wB (Wx ∪ runFutureSet C r (intLen C r) m)) =
        Wx ∪ runFutureSet C r (intLen C r) m ∪ {wA, wB} := by ext; simp
    rwa [he]
  · intro y hy
    rw [hGpm, ← hI.hpPrev] at hy
    rcases Finset.mem_insert.mp (hI.hpPrev_nbs hy) with he | hh
    · exact Finset.mem_insert.mpr (Or.inl he)
    · rcases Finset.mem_insert.mp hh with he | hh
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (he.trans hI.hqPrev)))
      · apply Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem
        apply hch_old y hh
        intro hh
        exact upper_not_adj_clean_boundary hI.hm_pos (by omega) hT hclean (hsM y hh).1
          (by simpa only [hI.hpPrev] using (Finset.mem_filter.mp hy).2)
  · intro x hx hd
    rw [hGp] at hx
    by_cases hp : x = F.pPrev
    · exact Or.inl (hp.trans (hI.hpPrev.trans hGpm.symm))
    by_cases hq : x = F.qPrev
    · have hh := hd
      rw [hq, hI.hqPrev, dist_self] at hh
      norm_num at hh
    have hnotS : sM ≠ some x := fun hh => (hsM x hh).2.2 hx
    by_cases htx : F.tPrev = some x
    · exact Or.inr ((hch x).mpr ⟨Or.inl htx, hnotS⟩)
    rcases hI.hproc_ch x hx hp hq htx with hc | hn
    · exact Or.inr (hch_old x hc hnotS)
    · exact False.elim (hn m le_rfl (by omega) hd)
  · intro y hy
    have hh := hI.hfresh y hy
    exact ⟨by simpa only [hGp] using hh.1, hfree y hh.2 (hI.fut_not_deferred hy), by
      rw [hGs]; exact fun he => (hsel y he).2.2.1 hy⟩
  · intro y hy
    refine ⟨?_, by rw [hGs]; exact fun he => (hsel y he).2.1 hy⟩
    intro hh
    rcases (hch y).mp hh |>.1 with he | he | he | he
    · exact (hI.htPrev_spec y he).1 hy
    · exact (hI.hsPrev_spec y he).1 hy
    · exact (hI.hrCur_spec y he).1 hy
    · exact hI.hWx_ch y hy he
  · exact ⟨by simpa only [hGp] using hwa.2.1, hfree wA hwa.2.2.1 hwa.2.2.2.1,
      by rw [hGs]; exact fun he => (hsel wA he).2.2.2 wA (by simp) rfl⟩
  · exact ⟨by simpa only [hGp] using hwb.2.1, hfree wB hwb.2.2.1 hwb.2.2.2.1,
      by rw [hGs]; exact fun he => (hsel wB he).2.2.2 wB (by simp) rfl⟩

/-- A degree-five interior corner, with no minimum of two clean vertices on either side. -/
structure M5CornerData {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ) (u : Plane) : Prop where
  hlen : m + 3 ≤ intLen C r
  hdeg : (unitNbs M.X (ivP C r (m + 1))).card = 5
  htriL : isTriEdge M.X C (intVert C r m)
  htriR : isTriEdge M.X C (intVert C r (m + 1))
  hnbs : unitNbs M.X (ivP C r (m + 1)) =
    {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1), u}
  hne : u ≠ ivP C r m ∧ u ≠ ivP C r (m + 1) ∧ u ≠ ivP C r (m + 2) ∧
    u ≠ ivQ C r m ∧ u ≠ ivQ C r (m + 1)

/-- The local degree and two triangular edges supply the fifth neighbor. -/
theorem m5_corner_data_exists {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} (hD : m + 3 ≤ intLen C r)
    (hdeg : (unitNbs M.X (ivP C r (m + 1))).card = 5)
    (hL : isTriEdge M.X C (intVert C r m)) (hR : isTriEdge M.X C (intVert C r (m + 1))) :
    ∃ u, M5CornerData C r m u := by
  obtain ⟨u, _, h1, h2, h3, h4, h5, hnb⟩ := deg5_tri_tri_exists_unique_u5 C
    (intVert C r (m + 1)) hdeg (by rwa [prev_intVert_succ]) hR
  simp only [prev_intVert_succ, next_intVert] at h1 h3 h4 h5 hnb
  exact ⟨u, hD, hdeg, hL, hR, hnb, h1, h2, h3, h4, h5⟩

/-- The exact interior sector of the fifth neighbor. -/
theorem m5_corner_sector {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u : Plane} (d : M5CornerData C r m u) :
    u = ivP C r (m + 1) + uVec (cornerAngle C (deg3Idx C r) m u) ∧
    walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) m u ∧
    cornerAngle C (deg3Idx C r) m u ≤ walkAngle C (deg3Idx C r) m + Real.pi / 3 := by
  have hu : u ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [d.hnbs]; simp
  have h := corner_nb_sector C (deg3Idx C r) m hu d.hne.1 d.hne.2.2.1
  exact ⟨h.1, h.2.2.2.1 d.htriR d.hne.2.2.2.2, h.2.2.2.2 d.htriL d.hne.2.2.2.1⟩

/-- The two flanking apices are separated even for one-column sides. -/
theorem m5_corner_apices_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u) :
    1 < dist (ivQ C r m) (ivQ C r (m + 1)) := by
  have hpi := Real.pi_pos
  have hD := d.hlen
  obtain ⟨_, hlo, hhi⟩ := m5_corner_sector d
  have hsp := interval_walkAngle_span C r hT (k₁ := m) (k₂ := m + 1) (by omega) (by omega)
  have hqL : ivQ C r m = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) m)
  have hqR : ivQ C r (m + 1) = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 1))
  rw [hqL, hqR, dist_comm]
  exact (one_lt_dist_add_uVec _ (by linarith) (by linarith)).1

/-- The provider's merged-apex provenance discharges the degree-five corner separation. -/
theorem m5_last_merged_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u)
    (hm : 1 ≤ m) (hclean : CleanAt C r (m - 1))
    (hmerge : Erdos1066.Lower19_72.OuterV10Geom.MergedAt C r (m - 1)) :
    1 < dist u (mergedApex C r (m - 1)) := by
  have hD := d.hlen
  have he : m - 1 + 1 = m := by omega
  have hang := (cleanAt_conc_le_600_of_merged hclean hmerge.1 hmerge.2).2
  rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
  have huN : u ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [d.hnbs]; simp
  have hdist : 1 ≤ dist u (ivQ C r (m - 1 + 1)) := by
    rw [he]
    exact M.hX (Finset.mem_filter.mp huN).1 (ivQ_mem_X C r d.htriL) d.hne.2.2.2.1
  obtain ⟨hu, hlo, hhi⟩ := m5_corner_sector d
  exact corner_sector_merged_left_sep (a := m) (b := m + 1) (c := m + 1)
    hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hlo hhi hdist hang

/-- The protected degree-five corner exit contract. -/
structure M5OpenInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ) (u : Plane) (Wx : Finset Plane)
    (F : Open6Frontier M false) : Prop where
  cov : Open6Cov C F (intVert C r m)
  qM : F.qM = some (ivQ C r m)
  compl : Open6Compl F (insert u (Wx ∪ runFutureSet C r (intLen C r) m))
  p_nbs : unitNbs M.X F.pM ⊆ insert (ivP C r (m + 1)) (insert (ivQ C r m) F.charged)
  q_proc : ∀ x ∈ F.proc, dist x (ivQ C r m) = 1 → x = F.pM ∨ x ∈ F.charged
  future : ∀ y ∈ runFutureSet C r (intLen C r) m,
    y ∉ F.proc ∧ y ∉ F.charged ∧ F.sM ≠ some y
  wx : ∀ y ∈ Wx, y ∉ F.charged ∧ F.sM ≠ some y
  u_fresh : u ∉ F.proc ∧ u ∉ F.charged ∧ F.sM ≠ some u

/-- Reserved-set extraction at a degree-five corner, retaining the chosen left flank. -/
theorem m5_open_of_merged_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u : Plane} {Wx : Finset Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTCore C r (intLen C r) m Wx {u} F) (hP : SoundPool10 F P)
    (hclean : CleanAt C r (m - 1))
    (ht : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C r (m - 1) ∧ x = mergedApex C r (m - 1))
    (sM : Option Plane)
    (hsM : ∀ s, sM = some s → s ∈ v10Upper C r m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 has_R has_L : Bool)
    (hs : F.sPrev.isSome = (L4_ge_2 && has_R && !F.tPrev.isSome))
    (hr : F.rCur.isSome = (has_L && !F.tPrev.isSome)) :
    ∃ G : Open6Frontier M false, G.proc = F.proc ∧ G.sM = sM ∧
      G.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      M5OpenInv C r m u Wx G ∧
      SoundPool6 G (poolExtractRunToOpen6 L4_ge_2 has_R sM.isSome has_L F.tPrev.isSome P) := by
  classical
  have hD := d.hlen
  have hu := hI.hU u (by simp)
  have htU : ∀ x, F.tPrev = some x → ∀ v ∈ ({u} : Finset Plane), dist x v ≠ 1 := by
    intro x hx u_1 hu
    obtain ⟨hm, hmerge, rfl⟩ := ht x hx
    have hsep := m5_last_merged_sep hT d (by omega) hclean hmerge
    have he : u_1 = u := Finset.mem_singleton.mp hu
    simpa only [he, dist_comm] using ne_of_gt hsep
  have hsel := fun s hh => merged_flank_info hI (hsM s hh).2.1
  obtain ⟨G, hGp, hGpm, hGq, hGs, hGch, hGc, hGcompl, hPG⟩ :=
    mergedTCore_extract_open6Compl_any_flank C r hI hP sM
      (fun s hh => ⟨(hsel s hh).1, (hsM s hh).2.2,
        fun he => (hsel s hh).2.2.1 (he.symm ▸ ivP_mem_runFutureSet C r (by omega) (by omega))⟩)
      (fun x hx u hu hd => False.elim (htU x hx u hu hd)) hs hr
  have hch : ∀ y, y ∈ G.charged ↔
      (F.tPrev = some y ∨ F.sPrev = some y ∨ F.rCur = some y ∨ y ∈ F.charged) ∧ sM ≠ some y := by
    intro y
    rw [hGch]
    simp only [Finset.mem_sdiff, mem_insOpt_iff, Finset.notMem_empty, or_false]
  have hch_old : ∀ y ∈ F.charged, sM ≠ some y → y ∈ G.charged :=
    fun y hy hn => (hch y).mpr ⟨Or.inr (Or.inr (Or.inr hy)), hn⟩
  have hfree : ∀ y, y ∉ F.charged → y ∉ runDeferred F → y ∉ G.charged := by
    intro y hy hd hh
    rcases (hch y).mp hh |>.1 with hh | hh | hh | hh
    · exact hd ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inl hh))))
    · exact hd ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))
    · exact hd ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
    · exact hy hh
  refine ⟨G, hGp, hGs, hGch, ⟨hGc, hGq, ?_, ?_, ?_, ?_, ?_, ?_⟩, hPG⟩
  · have he : insert u (Wx ∪ runFutureSet C r (intLen C r) m) =
        Wx ∪ runFutureSet C r (intLen C r) m ∪ {u} := by ext; simp
    rwa [he]
  · intro y hy
    rw [hGpm, ← hI.hpPrev] at hy
    rcases Finset.mem_insert.mp (hI.hpPrev_nbs hy) with he | hh
    · exact Finset.mem_insert.mpr (Or.inl he)
    · rcases Finset.mem_insert.mp hh with he | hh
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (he.trans hI.hqPrev)))
      · apply Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem
        apply hch_old y hh
        intro hh
        exact upper_not_adj_clean_boundary hI.hm_pos (by omega) hT hclean (hsM y hh).1
          (by simpa only [hI.hpPrev] using (Finset.mem_filter.mp hy).2)
  · intro x hx hd
    rw [hGp] at hx
    by_cases hp : x = F.pPrev
    · exact Or.inl (hp.trans (hI.hpPrev.trans hGpm.symm))
    by_cases hq : x = F.qPrev
    · have hh := hd
      rw [hq, hI.hqPrev, dist_self] at hh
      norm_num at hh
    have hnotS : sM ≠ some x := fun hh => (hsM x hh).2.2 hx
    by_cases htx : F.tPrev = some x
    · exact Or.inr ((hch x).mpr ⟨Or.inl htx, hnotS⟩)
    rcases hI.hproc_ch x hx hp hq htx with hc | hn
    · exact Or.inr (hch_old x hc hnotS)
    · exact False.elim (hn m le_rfl (by omega) hd)
  · intro y hy
    have hh := hI.hfresh y hy
    exact ⟨by simpa only [hGp] using hh.1, hfree y hh.2 (hI.fut_not_deferred hy), by
      rw [hGs]; exact fun he => (hsel y he).2.2.1 hy⟩
  · intro y hy
    refine ⟨?_, by rw [hGs]; exact fun he => (hsel y he).2.1 hy⟩
    intro hh
    rcases (hch y).mp hh |>.1 with he | he | he | he
    · exact (hI.htPrev_spec y he).1 hy
    · exact (hI.hsPrev_spec y he).1 hy
    · exact (hI.hrCur_spec y he).1 hy
    · exact hI.hWx_ch y hy he
  · exact ⟨by simpa only [hGp] using hu.2.1, hfree u hu.2.2.1 hu.2.2.2.1,
      by rw [hGs]; exact fun he => (hsel u he).2.2.2 u (by simp) rfl⟩

private lemma mem_open6Deferred_iff {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, mem_insOpt_iff]

private theorem mid5_actual_degree_reserved {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Open6Frontier M false} {i : Fin C.poly.verts.length} {P : List DP6}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {qR1_ext : Nat}
    (hcov : Open6Cov C F i) (hP : SoundPool6 F P)
    (qM_val : Plane) (hqM_eq : F.qM = some qM_val)
    (hqM_geom : qM_val = qInt (C.poly.v i) (C.poly.v (C.poly.next i)))
    (hsL_eq : F.sM.isSome = has_sL)
    (_hdeg_c : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 5)
    (_htriL : isTriEdge M.X C i)
    (htriR : isTriEdge M.X C (C.poly.next i))
    (u5 : Plane)
    (hu5_nbs : unitNbs M.X (C.poly.v (C.poly.next i)) =
      {C.poly.v i, C.poly.v (C.poly.next (C.poly.next i)), qM_val,
       qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))), u5})
    (hu5_X : u5 ∈ M.X)
    (hu5_ne : u5 ≠ C.poly.v i ∧ u5 ≠ C.poly.v (C.poly.next i) ∧
      u5 ≠ C.poly.v (C.poly.next (C.poly.next i)) ∧ u5 ≠ qM_val ∧
      u5 ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (_hu5_not_pL : dist u5 (C.poly.v i) ≠ 1)
    (_hu5_not_pR : dist u5 (C.poly.v (C.poly.next (C.poly.next i))) ≠ 1)
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpC_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v (C.poly.next i)))
    (hpNext_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ u5))
    (hqC_fresh :
      let qC := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qC ∉ F.proc ∧ qC ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ qC))
    (hpC_no_sM : ∀ u, F.sM = some u → dist (C.poly.v (C.poly.next i)) u ≠ 1)
    (hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 → adj_L = true ∧ x = qM_val)
    (_hu5_adjL_iff : dist u5 qM_val = 1 → adj_L = true)
    (hu5_adjR_iff : dist u5 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 → adj_R = true)
    (hu5_sM_iff : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true)
    (hu5_adjL_rev : adj_L = true → dist u5 qM_val = 1)
    (hu5_adjR_rev : adj_R = true → dist u5 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1)
    (hu5_sM_rev : s_adj = true → ∃ s, F.sM = some s ∧ dist u5 s = 1)
    (hu5_r1_rev : r_adj = true → ∃ r, r1 = some r ∧ dist u5 r = 1)
    (hqC_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hqC_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hqC_no_sM : ∀ u, F.sM = some u →
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) u ≠ 1)
    (hr1_spec : ∀ r, r1 = some r →
      let pC := C.poly.v (C.poly.next i)
      let qC := qInt pC (C.poly.v (C.poly.next (C.poly.next i)))
      r ∈ M.X ∧ r ∉ insert pC (insert qC (insert u5 F.proc)) ∧
      (∀ x ∈ insert pC (insert qC F.proc), dist x r = 1 → x = qC ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist u5 r = 1 → r_adj = true))
    (hsM_not_qC : ∀ u, F.sM = some u → u ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hr1_ne_sM : ∀ s r, F.sM = some s → r1 = some r → s ≠ r)
    (hclose_cov :
      let pC := C.poly.v (C.poly.next i)
      let qC := qInt pC (C.poly.v (C.poly.next (C.poly.next i)))
      ∀ x, (x = F.pM ∨ x = qM_val ∨ x = u5) →
        unitNbs M.X x ⊆
          insert u5 (insert F.pM (insert qM_val (insOpt F.sM F.charged))) ∪
            insert pC (insert qC (insOpt r1 ∅))) :
    let ext_u5 := ((unitNbs M.X u5).card - 1) -
      (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
      (if s_adj then 1 else 0) - (if r_adj then 1 else 0)
    ∃ S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext,
      S.pC = C.poly.v (C.poly.next i) ∧
      S.qC = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      S.u5 = u5 ∧ S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier
        (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P) := by
  classical
  let iC := C.poly.next i
  let pC := C.poly.v iC
  let pNext := C.poly.v (C.poly.next iC)
  let qC := qInt pC pNext
  have hprev_iC : C.poly.prev iC = i := C.poly.prev_next i
  have hpC_ne_qC : pC ≠ qC := by
    have h1 := (qInt_dists (C.edge_dist_one iC)).1
    intro h; change C.poly.v iC = qInt (C.poly.v iC) (C.poly.v (C.poly.next iC)) at h
    rw [← h, dist_self] at h1; norm_num at h1
  have hpC_ne_qM : pC ≠ qM_val := by
    have h2 := (qInt_dists (C.edge_dist_one i)).2
    intro h; rw [hqM_geom] at h; change C.poly.v (C.poly.next i) = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  have hqM_ne_qC : qM_val ≠ qC := fun h => hqC_fresh.1 (by
    change qC ∈ F.proc; rw [← h]; exact (F.hqM_spec qM_val hqM_eq).2.2.2)
  have hnbs_pC_eq : unitNbs M.X pC =
      {C.poly.v (C.poly.prev iC), pNext, qInt (C.poly.v (C.poly.prev iC)) pC, qC, u5} := by
    simpa [hprev_iC, hqM_geom, iC, pC, pNext, qC] using hu5_nbs
  have ⟨hpC_only_pq, hpC_ext0⟩ := deg5_tri_tri_nbs_proc_and_ext C iC hnbs_pC_eq F.hproc_sub
    hpNext_fresh.1 hqC_fresh.1 hu5_fresh.1
    (by rw [hprev_iC, ← hcov.hpM]; exact F.hpM_not_ch) hpNext_fresh.2
    (by rw [hprev_iC, ← hqM_geom]; exact (F.hqM_spec qM_val hqM_eq).2.1)
    hqC_fresh.2.1 hu5_fresh.2.1
  have hpC_ext : unitNbs M.X pC ∩ (F.charged \ insOpt r1 ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X pC ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hpC_ext0] at hm; cases hm
  have hpC_only_pq' : ∀ x ∈ F.proc, dist x pC = 1 → x = F.pM ∨ x = qM_val := by
    intro x hx hdx
    have h := hpC_only_pq x hx hdx
    rwa [hprev_iC, ← hqM_geom, ← hcov.hpM] at h
  -- Prove `hu5_ext` directly from `OuterStripStep.mid5_ext_card_le` + `inter_charged_card_le_sdiff`!
  let K : Finset Plane := insert pC (insert qM_val (insert qC (insOpt F.sM (insOpt r1 ∅))))
  have hK_disj : ∀ v ∈ K, v ∉ F.charged \ insOpt r1 ∅ := by
    intro v hv hch
    obtain ⟨hvCh, hvNotR1⟩ := Finset.mem_sdiff.mp hch
    simp only [K, Finset.mem_insert, mem_insOpt_iff, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | hv2 | rfl | hs | hr
    · exact hpC_fresh.2.1 hvCh
    · rw [hv2] at hvCh; exact (F.hqM_spec qM_val hqM_eq).2.1 hvCh
    · exact hqC_fresh.2.1 hvCh
    · exact (F.hsM_spec v hs).2.2.1 hvCh
    · exact hvNotR1 (by simp [mem_insOpt_iff, hr])
  have hpC_nb_u5 : pC ∈ unitNbs M.X u5 := by
    have hu5_nb_pC : u5 ∈ unitNbs M.X pC := by rw [hu5_nbs]; simp
    exact Finset.mem_filter.mpr ⟨C.mem_X iC, by rw [dist_comm]; exact (Finset.mem_filter.mp hu5_nb_pC).2⟩
  have hu5_card_le := m5i_ext_u5_actual_degree (K := K) adj_L adj_R s_adj r_adj hpC_nb_u5
    (Finset.mem_insert_self _ _)
    (fun hL => ⟨Finset.mem_filter.mpr ⟨(F.hqM_spec qM_val hqM_eq).1, hu5_adjL_rev hL⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    (fun hR => ⟨Finset.mem_filter.mpr ⟨htriR, hu5_adjR_rev hR⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩)
    (fun hs => by
      obtain ⟨s, hsF, hds⟩ := hu5_sM_rev hs
      exact ⟨s, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(F.hsM_spec s hsF).1, hds⟩,
        by simp [K, mem_insOpt_iff, hsF]⟩,
        hpC_fresh.2.2 s hsF, (F.hsM_spec s hsF).2.2.2 qM_val hqM_eq |>.symm, hsM_not_qC s hsF⟩)
    (fun hr => by
      obtain ⟨r, hr1, hdr⟩ := hu5_r1_rev hr
      have hrs := hr1_spec r hr1
      refine ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hrs.1, hdr⟩,
        by simp [K, mem_insOpt_iff, hr1]⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => trivial⟩
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_self _ _)
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (F.hqM_spec qM_val hqM_eq).2.2.2)))
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (fun hs hr => by
      obtain ⟨s, hsF, hds⟩ := hu5_sM_rev hs
      obtain ⟨r, hr1, hdr⟩ := hu5_r1_rev hr
      have hrs := hr1_spec r hr1
      refine ⟨s, r,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(F.hsM_spec s hsF).1, hds⟩,
          by simp [K, mem_insOpt_iff, hsF]⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hrs.1, hdr⟩,
          by simp [K, mem_insOpt_iff, hr1]⟩,
        hpC_fresh.2.2 s hsF, (F.hsM_spec s hsF).2.2.2 qM_val hqM_eq |>.symm, hsM_not_qC s hsF,
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_self _ _)),
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (F.hqM_spec qM_val hqM_eq).2.2.2)))),
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
        hr1_ne_sM s r hsF hr1⟩)
    hpC_ne_qM hpC_ne_qC hqM_ne_qC
  have hu5_ext : (unitNbs M.X u5 ∩ (F.charged \ insOpt r1 ∅)).card ≤
      ((unitNbs M.X u5).card - 1) - (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
        (if s_adj then 1 else 0) - (if r_adj then 1 else 0) :=
    le_trans (inter_charged_card_le_sdiff hK_disj) hu5_card_le
  let S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj
      (((unitNbs M.X u5).card - 1) - (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
        (if s_adj then 1 else 0) - (if r_adj then 1 else 0)) qR1_ext :=
    { qM_val := qM_val
      hqM_eq := hqM_eq
      hsL_eq := hsL_eq
      pC := pC
      u5 := u5
      qC := qC
      r1 := r1
      hpC_X := C.mem_X iC
      hu5_X := hu5_X
      hqC_X := htriR
      hr1_eq := hr1_eq
      hpC_fresh := ⟨hpC_fresh.1, hpC_fresh.2.1, hu5_ne.2.1.symm, hpC_ne_qC, hpC_fresh.2.2⟩
      hu5_fresh := ⟨hu5_fresh.1, hu5_fresh.2.1, hu5_ne.2.2.2.2, hu5_fresh.2.2⟩
      hqC_fresh := hqC_fresh
      hpC_only_pq := hpC_only_pq'
      hpC_ext := hpC_ext
      hpC_no_sM := hpC_no_sM
      hu5_only_proc := hu5_only_proc
      hu5_ext := hu5_ext
      hu5_sM := hu5_sM_iff
      hqC_no_proc := hqC_no_proc
      hqC_ext := hqC_ext
      hqC_no_sM := hqC_no_sM
      hu5_qC := hu5_adjR_iff
      hr1_spec := hr1_spec }
  have ⟨hcov', hP'⟩ := outer_bridgeMid5ToRun_cov C hcov hP S rfl (by
    intro x hx v hv
    have hv' := hclose_cov x hx hv
    rcases Finset.mem_union.mp hv' with hc | hd
    · by_cases hvr : v ∈ insOpt r1 ∅
      · rcases mem_insOpt_iff.mp hvr with hr | h0
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
        · cases h0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvr⟩)
    · exact Finset.mem_union_right _ (by simpa [Mid5CornerStep.nextFrontier, runDeferred, S, insOpt] using hd))
  exact ⟨S, rfl, rfl, rfl, rfl, hcov', hP'⟩



/-- Exact degree-five corner kernel retaining the chosen right reservation. -/
theorem m5_corner_compl_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hcD : c + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {F : Open6Frontier M false} {P : List DP6}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {qR1_ext : Nat} {W : Finset Plane}
    (hcov : Open6Cov C F i) (hcompl : Open6Compl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P)
    (hqM_eq : F.qM = some (qInt (C.poly.v i) (C.poly.v i1)))
    (hsL_eq : F.sM.isSome = has_sL)
    (hdeg_c : (unitNbs M.X (C.poly.v i1)).card = 5)
    (htriL : isTriEdge M.X C i) (htriR : isTriEdge M.X C i1)
    (u5 : Plane)
    (hu5_nbs : unitNbs M.X (C.poly.v i1) =
      {C.poly.v i, C.poly.v i2, qInt (C.poly.v i) (C.poly.v i1),
       qInt (C.poly.v i1) (C.poly.v i2), u5})
    (hu5_ne : u5 ≠ C.poly.v i ∧ u5 ≠ C.poly.v i1 ∧ u5 ≠ C.poly.v i2 ∧
      u5 ≠ qInt (C.poly.v i) (C.poly.v i1) ∧ u5 ≠ qInt (C.poly.v i1) (C.poly.v i2))
    (hu5_not_pL : dist u5 (C.poly.v i) ≠ 1) (hu5_not_pR : dist u5 (C.poly.v i2) ≠ 1)
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpC_fresh : C.poly.v i1 ∉ F.proc ∧ C.poly.v i1 ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v i1))
    (hpNext_fresh : C.poly.v i2 ∉ F.proc ∧ C.poly.v i2 ∉ F.charged)
    (hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ u5))
    (hqC_fresh : qInt (C.poly.v i1) (C.poly.v i2) ∉ F.proc ∧
      qInt (C.poly.v i1) (C.poly.v i2) ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ qInt (C.poly.v i1) (C.poly.v i2)))
    (hpC_no_sM : ∀ u, F.sM = some u → dist (C.poly.v i1) u ≠ 1)
    (hu5_adjL : dist u5 (qInt (C.poly.v i) (C.poly.v i1)) = 1 ↔ adj_L = true)
    (hu5_adjR : dist u5 (qInt (C.poly.v i1) (C.poly.v i2)) = 1 ↔ adj_R = true)
    (hu5_sM_iff : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true)
    (hu5_sM_rev : s_adj = true → ∃ s, F.sM = some s ∧ dist u5 s = 1)
    (hu5_r1_rev : r_adj = true → ∃ r, r1 = some r ∧ dist u5 r = 1)
    (hqC_no_proc : ∀ x ∈ F.proc, dist x (qInt (C.poly.v i1) (C.poly.v i2)) ≠ 1)
    (hqC_ext : (unitNbs M.X (qInt (C.poly.v i1) (C.poly.v i2)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hqC_no_sM : ∀ u, F.sM = some u → dist (qInt (C.poly.v i1) (C.poly.v i2)) u ≠ 1)
    (hr1_spec : ∀ r, r1 = some r →
      r ∈ M.X ∧
      r ∉ insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) (insert u5 F.proc)) ∧
      (∀ x ∈ insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) F.proc),
        dist x r = 1 → x = qInt (C.poly.v i1) (C.poly.v i2) ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist u5 r = 1 → r_adj = true))
    (hr1_ne_sM : ∀ s r, F.sM = some s → r1 = some r → s ≠ r)
    (hknown : ∀ x, (x = F.pM ∨ x = qInt (C.poly.v i) (C.poly.v i1) ∨ x = u5) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ insert u5 (insert F.pM (insert (qInt (C.poly.v i) (C.poly.v i1))
              (insOpt F.sM F.charged))) ∪
            insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) (insOpt r1 ∅))) :
    let ext_u5 := ((unitNbs M.X u5).card - 1) -
      (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
      (if s_adj then 1 else 0) - (if r_adj then 1 else 0)
    ∃ S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext,
      S.pC = C.poly.v i1 ∧ S.qC = qInt (C.poly.v i1) (C.poly.v i2) ∧ S.u5 = u5 ∧ S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier i1 ∧
      RunCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
        S.nextFrontier.proc ∧
      u5 ∈ S.nextFrontier.charged ∧
      unitNbs M.X (C.poly.v i1) ⊆
        insert (C.poly.v i2) (insert (qInt (C.poly.v i1) (C.poly.v i2)) S.nextFrontier.charged) ∧
      SoundPool10 S.nextFrontier
        (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P) := by
  classical
  intro ext_u5
  subst hi; subst h1; subst h2
  have e1 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c) =
      intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1) := intVert_next C _ c
  have e2 : C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1 + 1) := by
    rw [e1]; exact intVert_next C _ (c + 1)
  have hsub : c + 1 - 1 = c := by omega
  have hu5_nb : u5 ∈ unitNbs M.X
      (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [hu5_nbs]; simp
  have hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 →
      adj_L = true ∧ x = qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
        (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    intro x hx hd
    have hp : x ≠ F.pM := by
      intro he
      apply hu5_not_pL
      rw [he, hcov.hpM] at hd
      simpa only [dist_comm] using hd
    by_cases hq : F.qM = some x
    · have he := Option.some.inj (hq.symm.trans hqM_eq)
      refine ⟨hu5_adjL.mp ?_, he⟩
      rw [he] at hd
      simpa only [dist_comm] using hd
    · have hv := hcov.hcov_inner x hx hp hq (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu5_nb).1, hd⟩)
      rcases Finset.mem_union.mp hv with hc | hdfr
      · exact False.elim (hu5_fresh.2.1 hc)
      · rcases (mem_open6Deferred_iff F u5).mp hdfr with he | he | he
        · exact False.elim (hu5_fresh.1 (he ▸ F.hpM_mem))
        · exact False.elim (hu5_ne.2.2.2.1 (Option.some.inj (he.symm.trans hqM_eq)))
        · exact False.elim (hu5_fresh.2.2 u5 he rfl)
  have hL_pC : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [e1]; exact interval_p_leftDeep hg ht hnm1 (by omega)
  have hL_qC : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (qInt (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)))
        (C.poly.v (C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))))) := by
    rw [e2, e1]
    exact interval_q_leftDeep hg ht hnm1 (j := c + 1) (by omega) (by rw [← e1]; exact htriR)
  have hL_u5 : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep u5 :=
    (interval_u5_endpoints hg ht hnm1 (c := c + 1) (by omega) (by omega)
      (by rw [hsub]; exact htriL) (by rw [← e1]; exact htriR)
      (u := u5) (by rw [← e1]; exact hu5_nb)
      (by rw [hsub]; exact hu5_ne.1)
      (by rw [← e2]; exact hu5_ne.2.2.1)
      (by rw [hsub, ← e1]; exact hu5_ne.2.2.2.1)
      (by rw [← e2, ← e1]; exact hu5_ne.2.2.2.2)).1
  have hclose : ∀ x, (x = F.pM ∨
      x = qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
        (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) ∨ x = u5) →
      unitNbs M.X x ⊆ _ := fun x hx =>
    unitNbs_subset_of_open6Compl hcompl
      (fun v hv => Finset.mem_union_left _ (by
        simp only [Finset.mem_insert, mem_insOpt_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr hv)))))
      (fun v hv => Finset.mem_union_left _ (by
        simp only [Finset.mem_insert, mem_insOpt_iff]
        rcases (mem_open6Deferred_iff F v).mp hv with h | hq | hs
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (Option.some.inj (hq.symm.trans hqM_eq))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))))
      (hknown x hx)
  obtain ⟨S, hSpC, hSqC, hSu5, hSr1, hRcov, hSP⟩ :=
    mid5_actual_degree_reserved C hcov hP _ hqM_eq rfl hsL_eq hdeg_c htriL htriR u5 hu5_nbs
      (Finset.mem_filter.mp hu5_nb).1 hu5_ne hu5_not_pL hu5_not_pR r1 hr1_eq
      hpC_fresh hpNext_fresh hu5_fresh hqC_fresh hpC_no_sM hu5_only_proc
      hu5_adjL.mp hu5_adjR.mp hu5_sM_iff hu5_adjL.mpr hu5_adjR.mpr hu5_sM_rev hu5_r1_rev
      hqC_no_proc hqC_ext hqC_no_sM hr1_spec hqC_fresh.2.2 hr1_ne_sM hclose
  obtain ⟨hm_u5, hm_pM, hm_qM⟩ := mid5_next_charged_mem S
  have hqMv : S.qM_val = qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
      (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) :=
    Option.some.inj (S.hqM_eq.symm.trans hqM_eq)
  refine ⟨S, hSpC, hSqC, hSu5, hSr1, hRcov, runCompl_mid5 S hcompl, ?_, hSu5 ▸ hm_u5, ?_, hSP⟩
  · change OwnedBefore _ _ _ _ _ (insert S.pC (insert S.qC (insert S.u5 F.proc)))
    rw [hSpC, hSqC, hSu5]
    exact ownedBefore_succ_insert ht hL_pC
      (ownedBefore_succ_insert ht hL_qC (ownedBefore_succ_insert ht hL_u5 hown))
  · intro v hv
    rw [hu5_nbs] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [← hcov.hpM]; exact hm_pM))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hqMv ▸ hm_qM))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSu5 ▸ hm_u5))



/-- The fifth neighbor is not adjacent to either neighboring boundary vertex. -/
theorem m5_corner_boundary_nonadjacent {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u : Plane} (d : M5CornerData C r m u) :
    dist u (ivP C r m) ≠ 1 ∧ dist u (ivP C r (m + 2)) ≠ 1 := by
  have hu : u ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [d.hnbs]; simp
  have hd := (Finset.mem_filter.mp hu).2
  have hX := (Finset.mem_filter.mp hu).1
  constructor
  · intro h
    rcases common_unit_nb_eq_qInt_or_qExt (C.edge_dist_one (intVert C r m))
      (by simpa only [dist_comm] using h) (by simpa only [next_intVert] using hd) with he | he
    · exact d.hne.2.2.2.1 (by simpa only [next_intVert] using he)
    · exact C.qExt_not_mem _ (he ▸ hX)
  · intro h
    rcases common_unit_nb_eq_qInt_or_qExt (C.edge_dist_one (intVert C r (m + 1))) hd
      (by simpa only [next_intVert, dist_comm] using h) with he | he
    · exact d.hne.2.2.2.2 (by simpa only [next_intVert] using he)
    · exact C.qExt_not_mem _ (he ▸ hX)

/-- Separation from the right clean strip, including its first boundary vertex. -/
theorem m5_corner_far_right {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u) :
    (∀ j, m + 2 ≤ j → j ≤ intLen C r → 1 < dist u (ivP C r j)) ∧
    (∀ j, m + 2 ≤ j → j < intLen C r → 1 < dist u (ivQ C r j)) := by
  have huN : u ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [d.hnbs]; simp
  have huX := (Finset.mem_filter.mp huN).1
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := m5_corner_sector d
  have hdist := M.hX huX (C.mem_X (intVert C r (m + 2))) d.hne.2.2.1
  constructor
  · intro j hj hjD
    by_cases he : j = m + 2
    · rw [he]
      exact lt_of_le_of_ne hdist (m5_corner_boundary_nonadjacent d).2.symm
    · exact corner_nb_p_right C r hT (c := m + 1) (a := m) hu (by linarith) hhi (by omega)
        hdist (by omega) hjD
  · intro j hj hjD
    exact corner_nb_q_right C r hT (c := m + 1) (a := m) (a' := m + 1) hu (by linarith) hlo
      (by omega) hhi (by omega) hdist (by omega) hjD

/-- The fifth neighbor is a genuine deep endpoint, so window chord-freeness
separates it from the next block marker. -/
theorem m5_corner_Wx_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t, dist u y ≠ 1 ∧ u ≠ y := by
  intro y hy
  have hD := d.hlen
  have hu : u ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) := by rw [d.hnbs]; simp
  exact (deep_cleanWx_sep hcf ht hnm1
    (interval_u5_endpoints hg ht hnm1 (c := m + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR hu
      (by simpa only [Nat.add_sub_cancel] using d.hne.1) d.hne.2.2.1
      (by simpa only [Nat.add_sub_cancel] using d.hne.2.2.2.1) d.hne.2.2.2.2).1 hy).2

/-- The corner kernel's complement condition is derived from the protected exit
invariant and plane geometry, for every positive left and right side length. -/
theorem m5_corner_known {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F) :
    ∀ x, (x = F.pM ∨ x = ivQ C (cycShift (numIntervals_pos C) r0 t) m ∨ x = u) →
      ∀ v ∈ unitNbs M.X x,
      v ∈ insert u (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) m) ∨ v ∈ F.proc →
      v = u ∨ v = F.pM ∨ v = ivQ C (cycShift (numIntervals_pos C) r0 t) m ∨
      v = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨
      v = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨ v ∈ F.charged := by
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hD := d.hlen
  intro x hx v hv hwhere
  have hd := (Finset.mem_filter.mp hv).2
  rcases hx with rfl | hx | hx
  · rcases Finset.mem_insert.mp (hI.p_nbs hv) with he | hh
    · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · rcases Finset.mem_insert.mp hh with he | hh
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh))))
  · rcases hwhere with hw | hp
    · simp only [Finset.mem_insert, Finset.mem_union] at hw
      rcases hw with he | hwx | hf
      · exact Or.inl he
      · exact False.elim ((deep_cleanWx_sep hcf ht hnm1
          (interval_q_leftDeep hg ht hnm1 (by omega) d.htriL) hwx).2.1 (by simpa only [hx, ivQ, ivP, next_intVert] using hd))
      · obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hf
        · obtain ⟨j, hj, hjD, rfl⟩ := hj
          by_cases he : j = m + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg (ivP C r) he))))
          · exact False.elim ((interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := j)
              (by omega) hjD).2.1 (by simpa only [hx, ivQ, ivP, next_intVert] using hd))
        · obtain ⟨j, hj, hjD, rfl⟩ := hj
          by_cases he : j = m + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (ivQ C r) he)))))
          · exact False.elim ((interval_q_q_dist_gt_one C r hT (j₁ := m) (j₂ := j)
              (by omega) hjD).2.1 (by simpa only [hx, ivQ, ivP, next_intVert] using hd))
    · rcases hI.q_proc v hp (by simpa only [hx, dist_comm] using hd) with he | hh
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh))))
  · rcases hwhere with hw | hp
    · simp only [Finset.mem_insert, Finset.mem_union] at hw
      rcases hw with he | hwx | hf
      · exact Or.inl he
      · exact False.elim ((m5_corner_Wx_sep hg hcf ht hnm1 d v hwx).1 (by simpa only [hx, ivQ, ivP, next_intVert] using hd))
      · obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hf
        · obtain ⟨j, hj, hjD, rfl⟩ := hj
          by_cases he : j = m + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg (ivP C r) he))))
          · exact False.elim ((ne_of_gt ((m5_corner_far_right hT d).1 j (by omega) hjD)) (by simpa only [hx, ivQ, ivP, next_intVert] using hd))
        · obtain ⟨j, hj, hjD, rfl⟩ := hj
          by_cases he : j = m + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (ivQ C r) he)))))
          · exact False.elim ((ne_of_gt ((m5_corner_far_right hT d).2 j (by omega) hjD)) (by simpa only [hx, ivQ, ivP, next_intVert] using hd))
    · by_cases hq : F.qM = some v
      · exact Or.inr (Or.inr (Or.inl (by simpa only [hI.qM, Option.some.injEq] using hq.symm)))
      have hpv : v ≠ F.pM := by
        intro he
        exact (m5_corner_boundary_nonadjacent d).1 (by simpa only [hx, he, hI.cov.hpM] using hd)
      have huX : u ∈ M.X := by
        have huN : u ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [d.hnbs]; simp
        exact (Finset.mem_filter.mp huN).1
      have hh := hI.cov.hcov_inner v hp hpv hq (Finset.mem_filter.mpr ⟨huX, by simpa only [hx, dist_comm] using hd⟩)
      rcases Finset.mem_union.mp hh with hh | hh
      · exact False.elim (hI.u_fresh.2.1 hh)
      · rcases (mem_open6Deferred_iff F u).mp hh with he | he | he
        · exact False.elim (hI.u_fresh.1 (he ▸ F.hpM_mem))
        · exact False.elim (d.hne.2.2.2.1 (by simpa only [hI.qM, Option.some.injEq] using he.symm))
        · exact False.elim (hI.u_fresh.2.2 he)
/-- Degree-five corner step from a protected clean exit. The remaining flank
inputs are the selected upper-neighbor states and their exact adjacency flags. -/
theorem m5_open_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe) :
    let ex := ((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) -
      (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)
    ∃ S : Mid5CornerStep F F.sM.isSome r1.isSome adjL adjR sa ra ex qe,
      S.pC = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧
      S.qC = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧ S.u5 = u ∧ S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∧
      RunCompl S.nextFrontier (insert u (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) m)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc ∧
      u ∈ S.nextFrontier.charged ∧
      unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ⊆
        insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))
          (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) S.nextFrontier.charged) ∧
      SoundPool10 S.nextFrontier (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra ex qe P) := by
  classical
  intro ex
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hD := d.hlen
  have hDr : m + 3 ≤ intLen C r := d.hlen
  have hpC := hI.future (ivP C r (m + 1)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 1, by omega, by omega, rfl⟩⟩)
  have hpN := hI.future (ivP C r (m + 2)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 2, by omega, by omega, rfl⟩⟩)
  have hqC := hI.future (ivQ C r (m + 1)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨ivQ_mem_X C r d.htriR, Or.inr ⟨m + 1, by omega, by omega, rfl⟩⟩)
  have hpc_s : ∀ s, F.sM = some s → dist (ivP C r (m + 1)) s ≠ 1 := by
    intro s hs hd
    have hh : s ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨(F.hsM_spec s hs).1, hd⟩
    rw [d.hnbs] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with he | rfl | rfl | rfl | rfl
    · exact (F.hsM_spec s hs).2.1 (by rw [he, ivP, ← hI.cov.hpM]; exact F.hpM_mem)
    · exact hpN.2.2 hs
    · exact (F.hsM_spec _ hs).2.2.2 _ hI.qM rfl
    · exact hqC.2.2 hs
    · exact hI.u_fresh.2.2 hs
  have hqc_p : ∀ x ∈ F.proc, dist x (ivQ C r (m + 1)) ≠ 1 := by
    intro x hx hd
    by_cases hp : x = F.pM
    · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m) (j₂ := m + 1)
        (by omega) (by omega)).2.1 (by simpa only [hp, hI.cov.hpM, ivQ, next_intVert] using hd)
    by_cases hq : F.qM = some x
    · have he : x = ivQ C r m := by simpa only [hI.qM, Option.some.injEq] using hq.symm
      exact (ne_of_gt (m5_corner_apices_sep hT d)) (by simpa only [he] using hd)
    have hh := hI.cov.hcov_inner x hx hp hq (Finset.mem_filter.mpr ⟨ivQ_mem_X C r d.htriR, hd⟩)
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hqC.2.1 hh
    · rcases (mem_open6Deferred_iff F _).mp hh with he | he | he
      · exact hqC.1 (he ▸ F.hpM_mem)
      · exact hqC.1 (F.hqM_spec _ he).2.2.2
      · exact hqC.2.2 he
  have hrSpec : ∀ s, r1 = some s → s ∈ M.X ∧
      s ∉ insert (ivP C r (m + 1)) (insert (ivQ C r (m + 1)) (insert u F.proc)) ∧
      (∀ x ∈ insert (ivP C r (m + 1)) (insert (ivQ C r (m + 1)) F.proc),
        dist x s = 1 → x = ivQ C r (m + 1) ∨ (x ∈ F.proc ∧ s ∈ F.charged)) ∧
      (dist u s = 1 → ra = true) := by
    intro s hs
    have hh := hr s hs
    refine ⟨F.hcharged_sub hh.1, ?_, ?_, fun hd => hSR.mp ⟨s, hs, hd⟩⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun he => hpC.2.1 (he ▸ hh.1), fun he => hqC.2.1 (he ▸ hh.1),
        fun he => hI.u_fresh.2.1 (he ▸ hh.1), hh.2⟩
    · intro x hx hd
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | he | hx
      · have hn : s ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨F.hcharged_sub hh.1, hd⟩
        rw [d.hnbs] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with he | he | he | he | he
        · exact False.elim (F.hpM_not_ch (by simpa only [he, hI.cov.hpM] using hh.1))
        · exact False.elim (hpN.2.1 (he ▸ hh.1))
        · exact False.elim ((F.hqM_spec _ hI.qM).2.1 (he ▸ hh.1))
        · exact False.elim (hqC.2.1 (he ▸ hh.1))
        · exact False.elim (hI.u_fresh.2.1 (he ▸ hh.1))
      · exact Or.inl he
      · exact Or.inr ⟨hx, hh.1⟩
  have hresult := m5_corner_compl_reserved hg ht hnm1 d.hlen rfl rfl rfl hI.cov hI.compl hown hP
    (by simpa only [ivQ, next_intVert] using hI.qM) rfl
    (by simpa only [ivP, next_intVert] using d.hdeg) d.htriL
    (by simpa only [next_intVert] using d.htriR) u
    (by simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using d.hnbs)
    (by simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using d.hne)
    (m5_corner_boundary_nonadjacent d).1
    (by simpa only [ivP, next_intVert, Nat.add_assoc] using (m5_corner_boundary_nonadjacent d).2)
    r1 rfl
    (by simpa only [ivP, next_intVert] using And.intro hpC.1 (And.intro hpC.2.1
      (show ∀ s, F.sM = some s → s ≠ ivP C r (m + 1) from fun s hs he => hpC.2.2 (he ▸ hs))))
    (by simpa only [ivP, next_intVert, Nat.add_assoc] using And.intro hpN.1 hpN.2.1)
    ⟨hI.u_fresh.1, hI.u_fresh.2.1, fun s hs he => hI.u_fresh.2.2 (he ▸ hs)⟩
    (by simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using And.intro hqC.1 (And.intro hqC.2.1
      (show ∀ s, F.sM = some s → s ≠ ivQ C r (m + 1) from fun s hs he => hqC.2.2 (he ▸ hs))))
    (by simpa only [ivP, next_intVert] using hpc_s)
    (by simpa only [ivQ, next_intVert] using hL)
    (by simpa only [ivQ, next_intVert, Nat.add_assoc] using hR)
    (fun s hs hd => hSL.mp ⟨s, hs, hd⟩) hSL.mpr hSR.mpr
    (by simpa only [ivQ, next_intVert, Nat.add_assoc] using hqc_p)
    (by simpa only [ivQ, next_intVert, Nat.add_assoc] using hqe)
    (by simpa only [ivQ, next_intVert, Nat.add_assoc] using hSq)
    (by simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using hrSpec)
    (fun s z hs hz he => (F.hsM_spec s hs).2.2.1 (he.symm ▸ (hr z hz).1))
    (by
      intro x hx v hv hw
      have hh := m5_corner_known hg hcf ht hnm1 d hI x
        (by simpa only [ivQ, next_intVert] using hx) v hv hw
      simp only [Finset.mem_union, Finset.mem_insert, mem_insOpt_iff]
      rcases hh with he | he | he | he | he | he
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr (Or.inl he))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa only [ivQ, next_intVert] using he))))
      · exact Or.inr (Or.inl (by simpa only [ivP, next_intVert] using he))
      · exact Or.inr (Or.inr (Or.inl (by simpa only [ivQ, next_intVert, Nat.add_assoc] using he)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  simpa only [ivP, ivQ, next_intVert, Nat.add_assoc] using hresult

/-- The actual degree-five corner output re-enters a full-length merged run.
The right side may consist of a single column. -/
theorem m5_right_reentry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    {hs hr adjL adjR sa ra : Bool} {ex qe : ℕ} (S : Mid5CornerStep F hs hr adjL adjR sa ra ex qe)
    (hp : S.pC = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (hq : S.qC = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (hu : S.u5 = u)
    (hc : RunFrontierCov C S.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hcompl : RunCompl S.nextFrontier (insert u (cleanWx C nodeGeom r0 rule t ∪
      runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) m)))
    (ho : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc)
    (hnbs : unitNbs M.X S.pC ⊆ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))
      (insert S.qC S.nextFrontier.charged))
    (hr1 : ∀ y, S.r1 = some y → y ∈ F.charged ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) y ≠ 1)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ S.nextFrontier := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hD := d.hlen
  have hDr : m + 3 ≤ intLen C r := d.hlen
  have hT := hg.hT_bound t ht hnm1
  have hqM : S.qM_val = ivQ C r m := Option.some.inj (S.hqM_eq.symm.trans hI.qM)
  have hf : ∀ y ∈ runFutureSet C r (intLen C r) (m + 1),
      y ∉ F.proc ∧ y ∉ F.charged ∧ F.sM ≠ some y := by
    intro y hy
    obtain ⟨hx, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hy
    · obtain ⟨j, hj, hjD, he⟩ := hj
      exact hI.future y ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inl ⟨j, by omega, hjD, he⟩⟩)
    · obtain ⟨j, hj, hjD, he⟩ := hj
      exact hI.future y ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inr ⟨j, by omega, hjD, he⟩⟩)
  have hW : ∀ v ∈ insert u (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) m),
      v ∈ cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) (m + 1) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with he | hw | hf
    · exact Or.inr (Or.inl (by rw [he, ← hu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    · exact Or.inl (Finset.mem_union_left _ hw)
    · obtain ⟨hx, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hf
      · obtain ⟨j, hj, hjD, he⟩ := hj
        by_cases h1 : j = m + 1
        · exact Or.inr (Or.inl (by rw [he, h1, ← hp]; exact S.nextFrontier.hp_mem))
        · exact Or.inl (Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inl ⟨j, by omega, hjD, he⟩⟩))
      · obtain ⟨j, hj, hjD, he⟩ := hj
        by_cases h1 : j = m + 1
        · exact Or.inr (Or.inl (by rw [he, h1, ← hq]; exact S.nextFrontier.hq_mem))
        · exact Or.inl (Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨hx, Or.inr ⟨j, by omega, hjD, he⟩⟩))
  have huF : S.u5 ∉ runFutureSet C r (intLen C r) (m + 1) := by
    rw [hu]
    intro hh
    obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hh
    · obtain ⟨j, hj, hjD, he⟩ := hj
      have hd := (m5_corner_far_right hT d).1 j (by omega) hjD
      rw [← he, dist_self] at hd
      norm_num at hd
    · obtain ⟨j, hj, hjD, he⟩ := hj
      have hd := (m5_corner_far_right hT d).2 j (by omega) hjD
      rw [← he, dist_self] at hd
      norm_num at hd
  have hwr : ∀ y, S.r1 = some y → y ∉ cleanWx C nodeGeom r0 rule t ∧
      y ∉ runFutureSet C r (intLen C r) (m + 1) ∧ dist (ivQ C r (m + 2)) y ≠ 1 := by
    intro y hy
    exact ⟨fun hh => (hI.wx y hh).1 (hr1 y hy).1,
      fun hh => (hf y hh).2.1 (hr1 y hy).1, (hr1 y hy).2⟩
  have hWx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F.charged ∧ y ≠ S.u5 ∧ F.sM ≠ some y := by
    intro y hy
    exact ⟨(hI.wx y hy).1, fun he => (m5_corner_Wx_sep hg hcf ht hnm1 d y hy).2 (hu.symm.trans he.symm), (hI.wx y hy).2⟩
  refine ⟨?_, by simpa only [blockOf_succ] using ho⟩
  exact mergedTCore_of_mid5_cov C r hT S d.hlen (le_refl _) hI.cov.hpM hqM hp hq hc hcompl hW hnbs
    hf huF hwr (window_cleanWx_sep_all hg hcf ht hnm1 (fun j hj => by
      by_cases he : j = m + 1
      · exact he ▸ d.htriR
      · exact htri j (by omega) (by omega))) hWx hI.cov htri

/-- Exact degree-five corner pool followed by a right merged-run invariant. -/
theorem m5_open_to_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    let ex := ((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) -
      (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)
    ∃ G : RunFrontier M, G.rCur = r1 ∧ G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G ∧
      SoundPool10 G (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra ex qe P) := by
  intro ex
  obtain ⟨S, hp, hq, hu, hrS, hc, hcomp, ho, _, hnbs, hPS⟩ :=
    m5_open_step hg hcf ht hnm1 d hI hown hP adjL adjR sa ra hL hR hSL hSq r1
      (fun s hs => ⟨(hr s hs).1, (hr s hs).2.1⟩) hSR qe hqe
  have hcore := m5_right_reentry hg hcf ht hnm1 d hI S hp hq hu hc hcomp ho
    (by simpa only [hp, hq] using hnbs)
    (fun s hs => ⟨(hr s (hrS ▸ hs)).1, (hr s (hrS ▸ hs)).2.2⟩) htri
  exact ⟨S.nextFrontier, hrS, rfl, rfl, rfl, hcore, hPS⟩


/-- Degree-five corner composition with a certified right clean-run transformer. -/
theorem m5i_corner_bridge_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {em : ℕ} (hem : em ≠ 2) (leave_s : Bool)
    (hem1 : em ≠ 1 → leave_s = false)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra (((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe P) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 leave_s 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule em (t + 1) (.std B) := by
  obtain ⟨G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    m5_open_to_merged hg hcf ht hnm1 d hI hown hP adjL adjR sa ra hL hR hSL hSq r1 hr hSR qe hqe htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM⟩ := hclean G hrG htG hsG hnG hiG hPG
  have hD := d.hlen
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 1
    · exact he ▸ d.htriR
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_std_gen hg hcf ht hnm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM leave_s hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) hem (fun h => Or.inl (hem1 h))
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- Degree-five corner composition with a certified right clean-run transformer. -/
theorem m5i_corner_bridge_mergedT_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (ht1 : t + 1 < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra (((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe P) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        (∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) ∧
        (st3 = false → (∀ v, sM = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) v = 1) ∧
          (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) ∩ insOpt sM H.charged).card ≤ 2)) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L tau st3 Q)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  obtain ⟨G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    m5_open_to_merged hg hcf ht hnm1 d hI hown hP adjL adjR sa ra hL hR hSL hSq r1 hr hSR qe hqe htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM, hst⟩ := hclean G hrG htG hsG hnG hiG hPG
  have hD := d.hlen
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 1
    · exact he ▸ d.htriR
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_m1In_gen hg ht hnm1 ht1 hm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) hst
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩
/-- The charged set after extracting a chosen left flank from a merged run. -/
noncomputable def mergedOpenCharged {M : MinimalCounterexample19_72}
    (F : RunFrontier M) (sM : Option Plane) : Finset Plane :=
  insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅


/-- Full-length reserved merged-left entry, corner, certified right run, and junction. -/
theorem m5i_corner_bridge_mergedT_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (sLeft : Option Plane)
    (hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 left_R left_L : Bool)
    (hsLeftFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrLeftFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
 (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, sLeft = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, sLeft = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ mergedOpenCharged F sLeft ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (mergedOpenCharged F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {em : ℕ} (hem : em ≠ 2) (leave_s : Bool)
    (hem1 : em ≠ 1 → leave_s = false)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun sLeft.isSome r1.isSome adjL adjR sa ra (((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 leave_s 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule em (t + 1) (.std B) := by
  obtain ⟨G, hGp, hGs, hGch, hiG, hPG⟩ := m5_open_of_merged_reserved
    (hg.hT_bound t ht hnm1) d hI.core hP hcleanL htPrev sLeft hsLeft L4_ge_2 left_R left_L hsLeftFlags hrLeftFlags
  have hoG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hI.hown
  exact m5i_corner_bridge_mergedT hg hcf ht hnm1 d hiG hoG hPG adjL adjR sa ra hL hR
    (by simpa only [hGs] using hSL) (by simpa only [hGs] using hSq) r1
    (by simpa only [hGch, hGp, mergedOpenCharged] using hr) hSR qe
    (by simpa only [hGch, mergedOpenCharged] using hqe) htri
    hem leave_s hem1 hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hGs] using hclean)

/-- Full-length reserved merged-left entry, corner, certified right run, and junction. -/
theorem m5i_corner_bridge_mergedT_m1In_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (sLeft : Option Plane)
    (hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 left_R left_L : Bool)
    (hsLeftFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrLeftFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
 (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, sLeft = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, sLeft = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ mergedOpenCharged F sLeft ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (mergedOpenCharged F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (ht1 : t + 1 < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun sLeft.isSome r1.isSome adjL adjR sa ra (((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        (∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) ∧
        (st3 = false → (∀ v, sM = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) v = 1) ∧
          (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) ∩ insOpt sM H.charged).card ≤ 2)) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L tau st3 Q)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  obtain ⟨G, hGp, hGs, hGch, hiG, hPG⟩ := m5_open_of_merged_reserved
    (hg.hT_bound t ht hnm1) d hI.core hP hcleanL htPrev sLeft hsLeft L4_ge_2 left_R left_L hsLeftFlags hrLeftFlags
  have hoG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hI.hown
  exact m5i_corner_bridge_mergedT_m1In hg hcf ht hnm1 d hiG hoG hPG adjL adjR sa ra hL hR
    (by simpa only [hGs] using hSL) (by simpa only [hGs] using hSq) r1
    (by simpa only [hGch, hGp, mergedOpenCharged] using hr) hSR qe
    (by simpa only [hGch, mergedOpenCharged] using hqe) htri
    ht1 hm1 hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hGs] using hclean)
/-- Exact phase-A charged set after reserved merged extraction. -/
noncomputable def mergedMntiPhaseACharged {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ)
    (F : RunFrontier M) (sM : Option Plane) : Finset Plane :=
  insert (ivP C r m) (insert (ivQ C r m) (insOpt sM (mergedOpenCharged F sM)))


/-- Exact non-triangular composition from a full-length reserved merged left run. -/
theorem mnti_corner_bridge_mergedT_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hD : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {wA, wB} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (sLeft : Option Plane)
    (hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 left_R left_L : Bool)
    (hsLeftFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrLeftFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
 (aqL sa aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hSL : (∃ s, sLeft = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ s, r1 = some s → s ∈ mergedMntiPhaseACharged C (cycShift (numIntervals_pos C) r0 t) m F sLeft ∧
      s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (insert wA F.proc) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 3)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∩
      (mergedMntiPhaseACharged C (cycShift (numIntervals_pos C) r0 t) m F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2) ∅ G →
      SoundPool10 G (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0))
          (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA false sLeft.isSome aqL sa
          (if lowA then min (2 - (if sa then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P))) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨G, hGp, hGs, hGch, hiG, hPG⟩ := mnti_open_of_merged_reserved
    (hg.hT_bound t ht hnm1) d hI.core hP hcleanL htPrev sLeft hsLeft L4_ge_2 left_R left_L hsLeftFlags hrLeftFlags
  have hoG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hI.hown
  have hchA : mntiPhaseACharged G = mergedMntiPhaseACharged C (cycShift (numIntervals_pos C) r0 t) m F sLeft := by
    simp only [mntiPhaseACharged, mergedMntiPhaseACharged, mergedOpenCharged,
      hiG.cov.hpM, hiG.qM, hGs, hGch, insOpt]
  exact mnti_corner_bridge_mergedT hg hcf ht hnm1 hD d hiG hoG hPG aqL sa aw aqR ra lowA lowB
    hL (by simpa only [hGs] using hSL) hW hR r1
    (by simpa only [hchA, hGp] using hr) hSR hlowA hlowB qe
    (by simpa only [hchA] using hqe) htri hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hGs] using hclean)

/-- Exact non-triangular composition from a full-length reserved merged left run. -/
theorem mnti_open_R0_bridge_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {m : ℕ} (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = m + 3) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {wA, wB} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (sLeft : Option Plane)
    (hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 left_R left_L : Bool)
    (hsLeftFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrLeftFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
 (aqL sa aw aqR lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hS : (∃ s, sLeft = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR
        (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
        (poolBridgeMidNtStepA false sLeft.isSome aqL sa
          (if lowA then min (2 - (if sa then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨G, hGp, hGs, hGch, hiG, hPG⟩ := mnti_open_of_merged_reserved
    (hg.hT_bound t ht hnm1) d hI.core hP hcleanL htPrev sLeft hsLeft L4_ge_2 left_R left_L hsLeftFlags hrLeftFlags
  have hoG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hI.hown
  simpa only [hGs] using mnti_open_R0_bridge hg hcf ht hnm1 htL hD d hiG hoG hPG aqL sa aw aqR lowA lowB
    hL (by simpa only [hGs] using hS) hW hR hlowA hlowB
private lemma corner_wA_rightDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {e : Nat} (he1 : 1 ≤ e) (heD : e + 1 < intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (htriL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
    (htriR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    {wA : Plane} (hwA_int : wA ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (hwA_ne_qL : wA ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) e))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep wA := by
  intro blocks b hb
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let m := off b + (e - 1)
  have hoff0 : off b = winOffExt C r0 rule.la rule.nodes.length b := rfl
  have hoff1 : off (b + 1) = winOffExt C r0 rule.la rule.nodes.length (b + 1) := rfl
  have hm_def : m = off b + (e - 1) := rfl
  have hm1 : m + 1 = off b + e := by omega
  have hm2 : m + 2 = off b + (e + 1) := by omega
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_m : shiftVert C i₀ m = intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e - 1)).symm
  have hsh_m1 : shiftVert C i₀ (m + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) e := by
    rw [hm1]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) e).symm
  have hsh_m2 : shiftVert C i₀ (m + 2) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1) := by
    rw [hm2]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 1)).symm
  have hdegA : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card := by
    rw [hsh_m1]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hdegB : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card := by
    rw [hsh_m2]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hwA_int' : wA ∈ bdIntNbs M.X C (shiftVert C i₀ (m + 1)) := by rwa [hsh_m1]
  have hwA_nb : wA ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1))) := bdIntNbs_subset C _ hwA_int'
  have hdu : dist (C.poly.v (shiftVert C i₀ (m + 1))) wA = 1 := (Finset.mem_filter.mp hwA_nb).2
  have hnext : C.poly.next (shiftVert C i₀ (m + 1)) = shiftVert C i₀ (m + 2) := shiftVert_next C i₀ (m + 1)
  have hprev : C.poly.prev (shiftVert C i₀ (m + 1)) = shiftVert C i₀ m := by
    have := shiftVert_next C i₀ m; rw [← this, C.poly.prev_next]
  have hrep := bdNb_eq_add_uVec C i₀ (m + 1) hdu
  dsimp only at hrep; rw [← hnext] at hrep
  have hlo_eR := midnt_wA_angle_ge C i₀ m (by rwa [hsh_m1]) (by omega) hdegB hwA_int'
  have hsec := bdIntNb_angle_mem_sector M.hX C i₀ m (by omega) hwA_int'
  have hlo_c : walkAngle C i₀ (m + 1) + Real.pi / 3 ≤
      walkAngle C i₀ (m + 1) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) wA) := by
    have := (bdFlank_spec M.hX C (shiftVert C i₀ (m + 1)) (by omega)).2.2.2.2.1
    linarith [hsec.1]
  -- Upper bound `γ ≤ walkAngle m + π/3` since `q_L` is at `polyAngle - π/3` and `wA ≠ q_L`:
  have hhi_eL : walkAngle C i₀ (m + 1) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) wA) ≤
      walkAngle C i₀ m + Real.pi / 3 := by
    set iA := shiftVert C i₀ (m + 1)
    set p := C.poly.v iA
    set pP := C.poly.v (shiftVert C i₀ m)
    set pN := C.poly.v (C.poly.next iA)
    set qL := qInt pP p
    have hdp : dist pP p = 1 := by
      have := C.edge_dist_one (shiftVert C i₀ m); rwa [shiftVert_next] at this
    have hqLd := qInt_dists hdp
    have hqLX : qL ∈ M.X := by
      unfold isTriEdge at htriL; rw [← hsh_m, shiftVert_next] at htriL; exact htriL
    have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next iA)
    have heP : (dirVec p pP) 0 ^ 2 + (dirVec p pP) 1 ^ 2 = 1 :=
      dirVec_unit (by dsimp only [p, pP]; rw [← hprev]; exact C.poly.v_ne_prev iA)
    have hew : (dirVec p wA) 0 ^ 2 + (dirVec p wA) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
    have heqL : (dirVec p qL) 0 ^ 2 + (dirVec p qL) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqLd.2]; norm_num))
    have hqL_ang : ccwAngle (dirVec p qL) (dirVec p pP) = Real.pi / 3 := ccwAngle_qInt_right hdp
    have hw_sec := C.nb_in_sector iA wA hwA_nb
    have hadd_poly := ccwAngle_add heN hew heP (by simpa [SimplePoly.polyAngle, hprev] using hw_sec)
    have hsep_L := ccwAngle_unit_nb_bounds hdu hqLd.2 (M.hX (Finset.mem_filter.mp hwA_nb).1 hqLX
      (by rw [← hsh_m, ← hsh_m1] at hwA_ne_qL; exact hwA_ne_qL))
    have hβ_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p wA) (dirVec p pP) := by
      have hw_ne_pP : wA ≠ pP := fun h =>
        (Finset.mem_erase.mp hwA_int').1 (by rw [h, hprev])
      exact (ccwAngle_unit_nb_bounds hdu (by rwa [dist_comm]) (M.hX (Finset.mem_filter.mp hwA_nb).1 (C.mem_X _) hw_ne_pP)).1
    have hqL_sec := C.nb_in_sector iA qL (Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩)
    have hadd_qL := ccwAngle_add heN heqL heP (by simpa [SimplePoly.polyAngle, hprev] using hqL_sec)
    have hadd_L := ccwAngle_add hew heqL heP (by
      have hsub := ccwAngle_add heN hew heqL (by linarith)
      linarith)
    have hwa := walkAngle_succ C i₀ m
    have hpoly_eq : C.poly.polyAngle iA = ccwAngle (dirVec p pN) (dirVec p pP) := by
      unfold SimplePoly.polyAngle; simp [p, pN, pP, hprev]
    linarith [hsep_L.1]
  exact RightEndpoint.intNbTri (m + 1) (m + 2) _ wA (by omega) (by omega) (by omega) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by simpa only [Nat.add_sub_cancel] using (show isTriEdge M.X C (shiftVert C i₀ m) from by rwa [hsh_m]))
    (by rwa [hsh_m2]) hrep hlo_eR (by simpa only [Nat.add_sub_cancel] using hhi_eL)

/-- Closing already processed vertices at an L0 entry does not change its pool:
coverage has already paid every such vertex reached by the selected set. -/
theorem open6L0_charge_closed {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i : Fin C.poly.verts.length} {F : Open6Frontier M true} {P : List DP6} {W : Finset Plane}
    (hcov : Open6Cov C F i) (hcompl : Open6Compl F W) (hP : SoundPool6 F P)
    (hs : F.sM = none) (Wx : Finset Plane)
    (hp : ∀ v ∈ unitNbs M.X F.pM, v ∈ F.proc → v ∈ F.charged) :
    ∃ G : Open6Frontier M true, G.proc = F.proc ∧ G.pM = F.pM ∧ G.qM = F.qM ∧ G.sM = none ∧
      G.charged = F.charged ∪ (F.proc \ insert F.pM Wx) ∧
      Open6Cov C G i ∧ Open6Compl G W ∧ SoundPool6 G P := by
  classical
  let G : Open6Frontier M true :=
    { F with
      charged := F.charged ∪ (F.proc \ insert F.pM Wx)
      hcharged_sub := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact F.hcharged_sub hv
        · exact F.hproc_sub (Finset.mem_sdiff.mp hv).1
      hpM_not_ch := by simp [F.hpM_not_ch]
      hqM_spec := by
        intro q hq
        have hh := F.hqM_spec q hq
        refine ⟨hh.1, ?_, hh.2.2⟩
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hh.2.1 h
        · exact hh.2.2.2 (Finset.mem_sdiff.mp h).1
      hsM_spec := by intro v hv; rw [hs] at hv; cases hv }
  have hch : F.charged ⊆ G.charged := Finset.subset_union_left
  have heq : ∀ T pre : Finset Plane, T ⊆ F.proc →
      openNbPlane M.X T ∩ (G.charged ∪ pre) = openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    intro T pre hT
    ext v
    constructor
    · intro hv
      obtain ⟨hvN, hvch⟩ := Finset.mem_inter.mp hv
      refine Finset.mem_inter.mpr ⟨hvN, ?_⟩
      rcases Finset.mem_union.mp hvch with hvc | hvp
      · rcases Finset.mem_union.mp hvc with hvc | hvs
        · exact Finset.mem_union_left _ hvc
        obtain ⟨hvp, hvnot⟩ := Finset.mem_sdiff.mp hvs
        obtain ⟨hvX, _, x, hx, hd⟩ := Finset.mem_filter.mp hvN
        have hvNB : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hvX, hd⟩
        by_cases hxp : x = F.pM
        · exact Finset.mem_union_left _ (hp v (hxp ▸ hvNB) hvp)
        have hnq : F.qM ≠ some x := fun he => (F.hqM_spec x he).2.2.2 (hT hx)
        rcases Finset.mem_union.mp (hcov.hcov_inner x (hT hx) hxp hnq hvNB) with hh | hh
        · exact Finset.mem_union_left _ hh
        · rcases (mem_open6Deferred_iff F v).mp hh with he | he | he
          · exact False.elim (hvnot (Finset.mem_insert.mpr (Or.inl he)))
          · exact False.elim ((F.hqM_spec v he).2.2.2 hvp)
          · rw [hs] at he; cases he
      · exact Finset.mem_union_right _ hvp
    · intro hv
      exact Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.union_subset_union hch (Finset.Subset.refl _)) hv
  refine ⟨G, rfl, rfl, rfl, hs, rfl, ?_, ?_, ?_⟩
  · refine ⟨hcov.hpM, hch hcov.hpPrev_ch, ?_⟩
    intro x hx hp hq v hv
    exact Finset.union_subset_union hch (Finset.Subset.refl _) (hcov.hcov_inner x hx hp hq hv)
  · intro v hv hw hpr hd
    exact hch (hcompl v hv hw hpr hd)
  · obtain ⟨dp, hdp, hsound⟩ := hP
    refine ⟨dp, hdp, ?_⟩
    intro kv hk hpos
    obtain ⟨T, pre, hT, hpre, hind, hne, hxp, hcp, hxq, hxq0, hcq, hcs, hscore⟩ := hsound kv hk hpos
    refine ⟨T, pre, hT, hpre, hind, hne, hxp, hcp, hxq, hxq0, hcq, hcs, ?_⟩
    change kv.2 ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (G.charged ∪ pre)).card : Int)
    rw [heq T pre hT]
    exact hscore

private lemma mx_fut_rightEndpoint {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0) :
    ∃ kR : EndKind, kR ≠ .q0 ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
        kR y := by
  obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ 0).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases h1 : j = 1
    · subst h1
      refine ⟨.p1, (by intro h; cases h), ?_⟩
      show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg (blockOf_lt_length nodeGeom ht))
    · exact ⟨.deep, (by intro h; cases h),
        interval_p_rightDeep hg ht hnm1 (by omega) (le_trans hjE hE)⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      show qInt (C.poly.v (intVert C _ j)) (C.poly.v (C.poly.next (intVert C _ j))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact ⟨.deep, (by intro h; cases h),
      interval_q_rightDeep hg ht hnm1 (by omega) (lt_of_lt_of_le hjE hE) htri⟩

private lemma mx_fut_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := mx_fut_rightEndpoint hg ht hnm1 hE hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt_length nodeGeom ht, kR, le_rfl, hR⟩

/-- The extended reserved set `cleanWx ∪ R` (`R` = deep right endpoints of the current block)
consists of future-selectable vertices. -/
private lemma mx_Wx_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t ∪ R) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  classical
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    rw [hye]
    exact (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, mx_next_p1 ht hnext⟩
  · exact (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨(hR y hy).1, _, blockOf_lt_length nodeGeom ht, .deep, le_rfl, (hR y hy).2⟩

private theorem mnti_L0_enter_std_charged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F0 : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    (hP : SoundPool13 F0 P) (qa_in : Bool) (hqa : F0.qCur.isSome = qa_in)
    (htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (W : Finset Plane)
    (hpW : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W)
    (hqW : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈ W) :
    ∃ F : Open6Frontier M true,
      F.proc = F0.proc ∧ F.pM = ivP C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      F.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) ∧ F.sM = none ∧
      (∀ v ∈ F.charged, v ∈ F0.charged ∨ F0.sCur = some v ∨ v ∉ W) ∧
      Open6Cov C F (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) ∧ Open6Compl F W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc ∧
      SoundPool6 F (poolFrontierToOpen6L0 qa_in P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let q := ivQ C r 0
  have he : q = qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) := by
    dsimp [q, ivQ]; rw [← intVert_next, intVert_zero]
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hn
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hn
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 htri0
  have hqn := hpre.hqNext_fr ht ht0
  have hqp : q ∉ F0.proc := by rw [he]; exact hqn.1
  have hcompat : ∀ u, F0.qCur = some u → u = q := by
    intro u hu
    obtain ⟨hin, hue⟩ := hpre.hcov.hq_tri u hu
    rw [he]
    exact hue.trans (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r) hin htri0).1
  have hqc : q ∉ F0.charged := by
    cases ho : F0.qCur with
    | none => rw [he]; exact (hqn.2 ho).1
    | some u => have h := (F0.hq_sub u ho).2.2; rwa [hcompat u ho] at h
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hqF : q ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨?_, _, hb, .q0, le_rfl, ?_⟩
    · rw [he]; exact htri0
    · change RightEndpoint C _ _ _ _ .q0 (qInt (C.poly.v (intVert C r 0)) (C.poly.v (intVert C r 1)))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
        intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.q0 (by rw [winOffExt_blockOf_succ C r0 ht]; omega)
        (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  obtain ⟨F, hproc, hpm, hqm, hsm, _, hch, hcov, hcompl, _, hpool⟩ :=
    open6Compl_of_frontier_L0 hg ht hpre hP qa_in hqa W
      (by simpa only [ivP, ← intVert_next, intVert_zero] using hpW)
      (fun _ => by simpa only [ivQ, ← intVert_next, intVert_zero] using hqW)
  have hqFc : q ∉ F.charged := by
    intro hh
    rcases hch q hh with hh | hh | hh
    · exact hqc hh
    · exact hpre.hs_not_fut q hh hqF
    · exact hh.2.1 hqW
  obtain ⟨G, hGp, hGc, hGpm, hGqm, hGsm, hGcov, hGcompl, hGP⟩ :=
    open6L0_attach_apex hcov hcompl hpool hsm q (by rw [he]; exact htri0)
      (by rwa [hproc]) hqFc
      (fun u hu => hcompat u (by rwa [hqm] at hu))
      (fun hn x hx hd => by
        rw [hqm] at hn
        rw [hpm]
        apply (hqn.2 hn).2 x (by rwa [hproc] at hx)
        rwa [← he])
  refine ⟨G, hGp.trans hproc, ?_, hGqm, hGsm, ?_, hGcov, hGcompl, ?_, hGP⟩
  · rw [hGpm, hpm]; exact hpre.hcov.hpCur.trans (by rw [ivP, intVert_zero])
  · intro v hv
    rw [hGc] at hv
    rcases hch v hv with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh.2.1)
  · rw [hGp, hproc, blockOf_succ]
    exact ownedBefore_step_of_mem C hb hpre.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 ht.le]
      simpa only [intVert_zero] using interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)⟩)

private theorem mnti_L0_openInv {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {F : Open6Frontier M true} {P : List DP6}
    (hcov : Open6Cov C F (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (hcomp : Open6Compl F (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 0)
      (insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 0)))))
    (hP : SoundPool6 F P) (hq : F.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) 0))
    (hs : F.sM = none)
    (hf : ∀ y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0, y ∉ F.proc ∧ y ∉ F.charged)
    (hwa : wA ∉ F.proc ∧ wA ∉ F.charged) (hwb : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hwx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F.charged) :
    ∃ G : Open6Frontier M true, G.proc = F.proc ∧ G.sM = none ∧
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) G ∧ SoundPool6 G P := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hD := d.hlen
  have hDr : 3 ≤ intLen C r := d.hlen
  have hnb : unitNbs M.X F.pM = {C.poly.v (C.poly.prev (deg3Idx C r)), ivP C r 1, ivQ C r 0} := by
    rw [hcov.hpM, intVert_zero]
    simpa only [ivP, ivQ, ← intVert_next, intVert_zero] using
      (deg3_unitNbs_of_tri_out C (deg3Idx C r) (deg3Idx_deg C r) (by simpa only [intVert_zero] using d.htriA)).2.2.2.2
  have hp1 := hf (ivP C r 1) ((mem_runFutureSet_iff C r _ _).mpr ⟨C.mem_X _, Or.inl ⟨1, by omega, by omega, rfl⟩⟩)
  have hpclosed : ∀ v ∈ unitNbs M.X F.pM, v ∈ F.proc → v ∈ F.charged := by
    intro v hv hvp
    rw [hnb] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simpa only [intVert_zero] using hcov.hpPrev_ch
    · exact False.elim (hp1.1 hvp)
    · exact False.elim ((F.hqM_spec _ hq).2.2.2 hvp)
  obtain ⟨G, hGp, hGpm, hGq, hGs, hGch, hGc, hGcomp, hPG⟩ :=
    open6L0_charge_closed hcov hcomp hP hs (cleanWx C nodeGeom r0 rule t) hpclosed
  have fresh : ∀ y, y ∉ F.proc → y ∉ F.charged → y ∉ G.proc ∧ y ∉ G.charged ∧ G.sM ≠ some y := by
    intro y hyp hyc
    refine ⟨by rwa [hGp], ?_, by rw [hGs]; simp⟩
    rw [hGch]
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hyc hh
    · exact hyp (Finset.mem_sdiff.mp hh).1
  refine ⟨G, hGp, hGs, ⟨hGc, hGq.trans hq, ?_, ?_, ?_, ?_, ?_, fresh _ hwa.1 hwa.2, fresh _ hwb.1 hwb.2⟩, hPG⟩
  · intro v hv hw hp hd
    apply hGcomp v hv _ hp hd
    rw [Finset.mem_insert]
    push Not
    refine ⟨?_, hw⟩
    intro he
    exact hd ((mem_open6Deferred_iff G v).mpr (Or.inr (Or.inl (by rw [hGq, hq, he]))))
  · intro v hv
    rw [hGpm, hnb] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hGch]; exact Finset.mem_union_left _ (by simpa only [intVert_zero] using hcov.hpPrev_ch)))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro x hx hd
    by_cases he : x = G.pM
    · exact Or.inl he
    apply Or.inr
    rw [hGch]
    apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨by rwa [← hGp], ?_⟩
    simp only [Finset.mem_insert, not_or]
    refine ⟨by rwa [← hGpm], ?_⟩
    intro hw
    exact (deep_cleanWx_sep hcf ht hnm1 (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) d.htriA) hw).2.1
      (by simpa only [ivQ, next_intVert, dist_comm] using hd)
  · intro y hy
    exact fresh y (hf y hy).1 (hf y hy).2
  · intro y hy
    refine ⟨?_, by rw [hGs]; simp⟩
    rw [hGch]
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hwx y hy hh
    · exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_insert_of_mem hy)

/-- Both actual non-triangular corner neighbors are deep right endpoints,
including the zero-column left entry. -/
theorem mnti_corner_right_endpoints {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB) :
    ∀ y ∈ ({wA, wB} : Finset Plane), y ∈ M.X ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht)) .deep y := by
  classical
  intro y hy
  have hD := d.hlen
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · refine ⟨(Finset.mem_filter.mp d.hA).1, ?_⟩
    exact corner_wA_rightDeep hg ht hnm1 (e := m + 1) (by omega) (by omega) d.hnt
      (by simpa only [Nat.add_sub_cancel] using d.htriA) d.htriB
      (by unfold bdIntNbs; rw [prev_intVert_succ, next_intVert]
          exact Finset.mem_erase.mpr ⟨d.hneA.1, Finset.mem_erase.mpr ⟨d.hneA.2.2, d.hA⟩⟩)
      (by simpa only [Nat.add_sub_cancel] using d.hneA.2.1)
  · refine ⟨(Finset.mem_filter.mp d.hB).1, ?_⟩
    exact interval_midnt_wB_rightDeep hg ht hnm1 (e := m + 1) (by omega) (by omega) d.hnt
      (by simpa only [Nat.add_sub_cancel] using d.htriA) d.htriB
      (by unfold bdIntNbs; rw [prev_intVert_succ, next_intVert]
          exact Finset.mem_erase.mpr ⟨d.hneB.2.2, Finset.mem_erase.mpr ⟨d.hneB.1, d.hB⟩⟩)
      (by simpa only [Nat.add_assoc] using d.hneB.2.1)

private lemma rightEndpoint_p1_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {bLo bHi : Nat} {b : GeomBlockSpec} {y : Plane}
    (hy : RightEndpoint C i₀ bLo bHi b .p1 y) :
    y = C.poly.v (shiftVert C i₀ (bLo + 1)) := by
  cases hy; rfl

/-- Standard zero-column entry with all corner freshness and processed-neighbor
conditions discharged. The pool is exactly `poolFrontierToOpen6L0`. -/
theorem mnti_L0_std_open {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {F0 : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    (hP : SoundPool13 F0 P) :
    ∃ G : Open6Frontier M true, G.proc = F0.proc ∧ G.sM = none ∧
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      SoundPool6 G (poolFrontierToOpen6L0 F0.qCur.isSome P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let W0 := insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) 0))
  let W := insert (ivQ C r 0) W0
  have hD := d.hlen
  have hDr : 3 ≤ intLen C r := d.hlen
  have hR := mnti_corner_right_endpoints hg ht hnm1 d
  have hwF : ∀ y ∈ W0, y ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    intro y hy
    simp only [W0, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with he | he | hwx | hf
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_right _ (by simp [he]))
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_right _ (by simp [he]))
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_left _ hwx)
    · exact mx_fut_mem_futureSel hg ht hnm1 (le_refl _) hf
  have hdeep : ∀ y ∈ ({wA, wB} : Finset Plane), y ∉ F0.proc := by
    intro y hy hh
    exact (hpre.hdeep (blockOf_lt_length nodeGeom ht) (hR y hy).1 (hR y hy).2).2 y hh |>.2.2 <| rfl
  have hfproc : ∀ y ∈ runFutureSet C r (intLen C r) 0, y ∉ F0.proc := by
    intro y hy
    obtain ⟨k, hk, he⟩ := mx_fut_rightEndpoint hg ht hnm1 (le_refl _) hy
    cases k with
    | q0 => exact False.elim (hk rfl)
    | p1 =>
      have hy1 := rightEndpoint_p1_eq he
      rw [← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1] at hy1
      rw [hy1]
      simpa only [ivP, ← intVert_next, intVert_zero] using hpre.hpNext_fr.1
    | deep =>
      intro hh
      exact (hpre.hdeep (blockOf_lt_length nodeGeom ht) ((mem_runFutureSet_iff C r _ _).mp hy).1 he).2 y hh |>.2.2 <| rfl
  have hpW : ivP C r 1 ∈ W := by
    apply Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨C.mem_X _, Or.inl ⟨1, by omega, by omega, rfl⟩⟩)
  obtain ⟨F, hFp, _, hFq, hFs, hch, hFc, hFcomp, ho, hPF⟩ := mnti_L0_enter_std_charged hg ht hnm1
    (by omega) hpre hP F0.qCur.isSome rfl (by simpa only [intVert_zero] using d.htriA)
    W hpW (Finset.mem_insert_self _ _)
  have hwch : ∀ y ∈ W0, y ∉ F.charged := by
    intro y hy hh
    rcases hch y hh with hc | hs | hn
    · exact Finset.disjoint_right.mp hpre.hdisj (hwF y hy) hc
    · exact hpre.hs_not_fut y hs (hwF y hy)
    · exact hn (Finset.mem_insert_of_mem hy)
  have hf : ∀ y ∈ runFutureSet C r (intLen C r) 0, y ∉ F.proc ∧ y ∉ F.charged := by
    intro y hy
    exact ⟨by rw [hFp]; exact hfproc y hy,
      hwch y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)))⟩
  have hwa : wA ∉ F.proc ∧ wA ∉ F.charged :=
    ⟨by rw [hFp]; exact hdeep wA (by simp), hwch wA (Finset.mem_insert_self _ _)⟩
  have hwb : wB ∉ F.proc ∧ wB ∉ F.charged :=
    ⟨by rw [hFp]; exact hdeep wB (by simp), hwch wB (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  obtain ⟨G, hGp, hGs, hiG, hPG⟩ := mnti_L0_openInv hg hcf ht hnm1 d
    (by simpa only [intVert_zero] using hFc) hFcomp hPF hFq hFs hf hwa hwb
    (fun y hy => hwch y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))))
  exact ⟨G, hGp.trans hFp, hGs, hiG, by rwa [hGp], hPG⟩

/-- M1-output zero-column entry, with the exact unchanged M1-to-open pool. -/
theorem mnti_L0_m1_open {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fm : M1OutFrontier M} {P : List DP14} {em : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInv2 C nodeGeom r0 rule em t (.m1 Fm)) (hP : SoundPoolM1Out Fm P) :
    ∃ G : Open6Frontier M true, G.proc = Fm.proc ∧ G.sM = none ∧
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      SoundPool6 G (poolM1OutToOpen6L0 P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let W0 := insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) 0))
  let W := insert (ivQ C r 0) W0
  have hD := d.hlen
  have hDr : 3 ≤ intLen C r := d.hlen
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hR := mnti_corner_right_endpoints hg ht hnm1 d
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj := hinv.hinv.hch_disj hnot
  have hm := hinv.hinv.hm1 Fm rfl
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra he
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr he) hnm1
      (by simpa only [intVert_zero] using d.htriA)
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y → q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy).2.2
  have hwF : ∀ y ∈ W0, y ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    intro y hy
    simp only [W0, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with he | he | hwx | hf
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_right _ (by simp [he]))
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_right _ (by simp [he]))
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_left _ hwx)
    · exact mx_fut_mem_futureSel hg ht hnm1 (le_refl _) hf
  have hwq : ∀ y ∈ W0, Fm.qLeft ≠ some y := by
    intro y hy hq
    simp only [W0, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with he | he | hwx | hf
    · exact hqsep y hq _ hb le_rfl .deep (by decide) _ (hR _ (by simp [he])).2 rfl
    · exact hqsep y hq _ hb le_rfl .deep (by decide) _ (hR _ (by simp [he])).2 rfl
    · obtain ⟨hnext, he⟩ := mem_cleanWx_iff.mp hwx
      exact hqsep y hq _ hnext (Nat.le_succ _) .p1 (by decide) _ (mx_next_p1 ht hnext) he
    · obtain ⟨k, hk, he⟩ := mx_fut_rightEndpoint hg ht hnm1 (le_refl _) hf
      exact hqsep y hq _ hb le_rfl k hk _ he rfl
  have hdeep : ∀ y ∈ ({wA, wB} : Finset Plane), y ∉ Fm.proc := by
    intro y hy hh
    exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (hR y hy).1 (hR y hy).2).2 y hh |>.2.2 <| rfl
  have hfproc : ∀ y ∈ runFutureSet C r (intLen C r) 0, y ∉ Fm.proc := by
    intro y hy
    obtain ⟨k, hk, he⟩ := mx_fut_rightEndpoint hg ht hnm1 (le_refl _) hy
    cases k with
    | q0 => exact False.elim (hk rfl)
    | p1 =>
      have hy1 := rightEndpoint_p1_eq he
      rw [← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1] at hy1
      rw [hy1]
      simpa only [ivP, ← intVert_next, intVert_zero] using (show C.poly.v (C.poly.next (deg3Idx C r)) ∉ Fm.proc from hpN.1)
    | deep =>
      intro hh
      exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot
        ((mem_runFutureSet_iff C r _ _).mp hy).1 he).2 y hh |>.2.2 <| rfl
  have hpW : ivP C r 1 ∈ W := by
    apply Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨C.mem_X _, Or.inl ⟨1, by omega, by omega, rfl⟩⟩)
  obtain ⟨F, hFp, _, hFq, hFs, hch, hFc, hFcomp, ho, hPF⟩ :=
    open6Compl_of_m1_L0 hg hcf ht ht0 hcov hP hinv W
      (by simpa only [ivP, ← intVert_next, intVert_zero] using hpW)
  have hwch : ∀ y ∈ W0, y ∉ F.charged := by
    intro y hy hh
    rcases hch y hh with hc | hq | hn
    · exact Finset.disjoint_right.mp hdisj (hwF y hy) hc
    · exact hwq y hy hq
    · exact hn.2.1 (Finset.mem_insert_of_mem hy)
  have hf : ∀ y ∈ runFutureSet C r (intLen C r) 0, y ∉ F.proc ∧ y ∉ F.charged := by
    intro y hy
    exact ⟨by rw [hFp]; exact hfproc y hy,
      hwch y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)))⟩
  have hwa : wA ∉ F.proc ∧ wA ∉ F.charged :=
    ⟨by rw [hFp]; exact hdeep wA (by simp), hwch wA (Finset.mem_insert_self _ _)⟩
  have hwb : wB ∉ F.proc ∧ wB ∉ F.charged :=
    ⟨by rw [hFp]; exact hdeep wB (by simp), hwch wB (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  obtain ⟨G, hGp, hGs, hiG, hPG⟩ := mnti_L0_openInv hg hcf ht hnm1 d
    (by simpa only [intVert_zero] using hFc) hFcomp hPF
    (by simpa only [ivQ, ← intVert_next, intVert_zero] using hFq) hFs hf hwa hwb
    (fun y hy => hwch y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))))
  refine ⟨G, hGp.trans hFp, hGs, hiG, ?_, hPG⟩
  rw [hGp, blockOf_succ]
  exact ownedBefore_step_of_mem C hb ho (fun _ => ⟨.deep, by
    rw [shiftVert_winOffExt_blockOf C r0 ht.le]
    simpa only [intVert_zero] using interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)⟩)


/-- Zero-column left entry composed through the exact non-triangular corner into WinInv2. -/
theorem mnti_L0_std_R0_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 0 + 3) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {F0 : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    (hP : SoundPool13 F0 P)
 (aqL aw aqR lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 2)) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR
        (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
        (poolBridgeMidNtStepA true false aqL false
          (if lowA then min (2 - (if false then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0)) (poolFrontierToOpen6L0 F0.qCur.isSome P)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, hFp, hFs, hiF, hoF, hPF⟩ := mnti_L0_std_open hg hcf ht hnm1 d hpre hP
  simpa only [hFs, Option.isSome_none] using mnti_open_R0_bridge hg hcf ht hnm1 htL hD d hiF hoF hPF
    aqL false aw aqR lowA lowB hL (by simp [hFs]) hW hR hlowA hlowB

/-- Zero-column left entry composed through the exact non-triangular corner into WinInv2. -/
theorem mnti_L0_std_merged_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 0 + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {F0 : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    (hP : SoundPool13 F0 P)
 (aqL aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 2)) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ F : Open6Frontier M true, F.proc = F0.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolFrontierToOpen6L0 F0.qCur.isSome P) → ∀ s, r1 = some s → s ∈ mntiPhaseACharged F ∧
      s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (0 + 1)) (insert wA F.proc) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 3)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (qe : ℕ) (hqe : ∀ F : Open6Frontier M true, F.proc = F0.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolFrontierToOpen6L0 F0.qCur.isSome P) → (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 2)) ∩
      (mntiPhaseACharged F \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, 0 + 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (0 + 2) ∅ G →
      SoundPool10 G (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0))
          (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA true false aqL false
          (if lowA then min (2 - (if false then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0)) (poolFrontierToOpen6L0 F0.qCur.isSome P))) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨F, hFp, hFs, hiF, hoF, hPF⟩ := mnti_L0_std_open hg hcf ht hnm1 d hpre hP
  exact mnti_corner_bridge_mergedT hg hcf ht hnm1 hD d hiF hoF hPF aqL false aw aqR ra lowA lowB
    hL (by simp [hFs]) hW hR r1 (hr F hFp hFs hiF hPF) hSR hlowA hlowB qe
    (hqe F hFp hFs hiF hPF) htri hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hFs, Option.isSome_none] using hclean)

/-- Zero-column left entry composed through the exact non-triangular corner into WinInv2. -/
theorem mnti_L0_m1_R0_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 0 + 3) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fm : M1OutFrontier M} {P : List DP14} {em : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInv2 C nodeGeom r0 rule em t (.m1 Fm)) (hP : SoundPoolM1Out Fm P)
 (aqL aw aqR lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 2)) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR
        (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
        (poolBridgeMidNtStepA true false aqL false
          (if lowA then min (2 - (if false then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0)) (poolM1OutToOpen6L0 P)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, hFp, hFs, hiF, hoF, hPF⟩ := mnti_L0_m1_open hg hcf ht hnm1 d hcov hinv hP
  simpa only [hFs, Option.isSome_none] using mnti_open_R0_bridge hg hcf ht hnm1 htL hD d hiF hoF hPF
    aqL false aw aqR lowA lowB hL (by simp [hFs]) hW hR hlowA hlowB

/-- Zero-column left entry composed through the exact non-triangular corner into WinInv2. -/
theorem mnti_L0_m1_merged_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 0 + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fm : M1OutFrontier M} {P : List DP14} {em : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInv2 C nodeGeom r0 rule em t (.m1 Fm)) (hP : SoundPoolM1Out Fm P)
 (aqL aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 2)) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ F : Open6Frontier M true, F.proc = Fm.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolM1OutToOpen6L0 P) → ∀ s, r1 = some s → s ∈ mntiPhaseACharged F ∧
      s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) (0 + 1)) (insert wA F.proc) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 3)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (qe : ℕ) (hqe : ∀ F : Open6Frontier M true, F.proc = Fm.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolM1OutToOpen6L0 P) → (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + 2)) ∩
      (mntiPhaseACharged F \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, 0 + 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (0 + 2) ∅ G →
      SoundPool10 G (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0))
          (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA true false aqL false
          (if lowA then min (2 - (if false then 1 else 0))
            (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0)) (poolM1OutToOpen6L0 P))) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨F, hFp, hFs, hiF, hoF, hPF⟩ := mnti_L0_m1_open hg hcf ht hnm1 d hcov hinv hP
  exact mnti_corner_bridge_mergedT hg hcf ht hnm1 hD d hiF hoF hPF aqL false aw aqR ra lowA lowB
    hL (by simp [hFs]) hW hR r1 (hr F hFp hFs hiF hPF) hSR hlowA hlowB qe
    (hqe F hFp hFs hiF hPF) htri hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hFs, Option.isSome_none] using hclean)
/-- Inclusive right merged-apex separation for one-column corner sides. -/
theorem m5_merged_right_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m j : ℕ} {u5 : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u5)
    (hj : m + 1 ≤ j) (hjD : j + 1 < intLen C r)
    (htriJ : isTriEdge M.X C (intVert C r j))
    (hang : walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3) :
    1 < dist u5 (mergedApex C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := m5_corner_sector d
  have huX : u5 ∈ M.X := by
    have hN : u5 ∈ unitNbs M.X (ivP C r (m + 1)) := by rw [d.hnbs]; simp
    exact (Finset.mem_filter.mp hN).1
  let θ := fun n => walkAngle C (deg3Idx C r) n
  let γ := cornerAngle C (deg3Idx C r) (m) u5
  have hedge : ∀ n, ivP C r (n + 1) - ivP C r n = uVec (θ n) :=
    fun n => edge_uVec_eq C (deg3Idx C r) n
  have hq : ivQ C r j = ivP C r j + uVec (θ j + Real.pi / 3) :=
    qInt_eq_add_uVec_left (hedge j)
  have ht : mergedApex C r j - ivQ C r j = uVec (θ (j + 1) + Real.pi / 3) := by
    have h := qInt_eq_add_uVec_left (hedge (j + 1))
    change ivQ C r (j + 1) = ivP C r (j + 1) + uVec (θ (j + 1) + Real.pi / 3) at h
    unfold mergedApex
    rw [h]; abel
  have htne : mergedApex C r j ≠ ivQ C r j := by
    intro he
    have h := mergedApex_dist_left C r j
    rw [he, dist_self] at h; norm_num at h
  have huq : u5 ≠ ivQ C r j := by
    by_cases he : j = m + 1
    · rw [he]; exact d.hne.2.2.2.2
    · intro heq
      have hd := (m5_corner_far_right hT d).2 j (by omega) (by omega)
      rw [heq, dist_self] at hd
      linarith
  have hdist : 1 ≤ dist u5 (ivQ C r j) :=
    M.hX huX (ivQ_mem_X C r htriJ) huq
  refine one_lt_dist_of_dot_nonpos hdist htne ?_
  have hdiff : u5 - ivQ C r j =
      -(∑ n ∈ Finset.Ico (m + 1) j, uVec (θ n)) + uVec γ -
        uVec (θ j + Real.pi / 3) := by
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) hj
    change ivP C r j - ivP C r (m + 1) = _ at hsum
    rw [hu, hq, ← hsum]; dsimp [γ]; abel
  rw [hdiff, dot2_sub_left, dot2_add_left, ht]
  have hsum : 0 ≤ dot2 (∑ n ∈ Finset.Ico (m + 1) j, uVec (θ n))
      (uVec (θ (j + 1) + Real.pi / 3)) := by
    rw [dot2_sum_left]
    refine Finset.sum_nonneg fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hb := interval_walkAngle_span C r hT (k₁ := n) (k₂ := j + 1) (by omega) hjD
    rw [dot2_uVec_eq_cos]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hc1 : dot2 (uVec γ) (uVec (θ (j + 1) + Real.pi / 3)) ≤ 1 / 2 := by
    rw [dot2_uVec_eq_cos, ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := m + 1) (k₂ := j + 1) (by omega) hjD
    have h2 := interval_walkAngle_span C r hT (k₁ := m) (k₂ := j + 1) (by omega) hjD
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    · dsimp [θ, γ]; linarith
    · dsimp [θ, γ]; linarith
  have hc2 : 1 / 2 ≤ dot2 (uVec (θ j + Real.pi / 3))
      (uVec (θ (j + 1) + Real.pi / 3)) := by
    rw [dot2_uVec_eq_cos,
      show θ j + Real.pi / 3 - (θ (j + 1) + Real.pi / 3) = θ j - θ (j + 1) by ring,
      ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) hjD
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; linarith) (by linarith) hang
  have hn : dot2 (-(∑ n ∈ Finset.Ico (m + 1) j, uVec (θ n)))
      (uVec (θ (j + 1) + Real.pi / 3)) =
      -dot2 (∑ n ∈ Finset.Ico (m + 1) j, uVec (θ n)) (uVec (θ (j + 1) + Real.pi / 3)) := by
    simp [dot2]; ring
  linarith


/-- An actual right hexagon flank is not shared with the next clean apex. -/
theorem m5_right_flank_not_adj_next {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u s : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u)
    (hclean : CleanAt C r (m + 1)) (hs : s ∈ v10Upper C r (m + 1)) (hus : dist u s = 1) :
    dist (ivQ C r (m + 2)) s ≠ 1 := by
  intro hd
  have hD := d.hlen
  rw [v10Upper_eq (by omega)] at hs
  obtain ⟨hnb, hn⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨hsX, hqs⟩ := Finset.mem_filter.mp hnb
  have hsp : s ≠ ivP C r (m + 2) := by intro he; apply hn; simp [he]
  have heq := shared_upper_eq_mergedApex C r hT (j := m + 1) (by omega) hqs
    (by simpa only [Nat.add_assoc] using hd) (by simpa only [Nat.add_assoc] using hsp)
  have hmem : mergedApex C r (m + 1) ∈ M.X := heq ▸ hsX
  have hne : mergedApex C r (m + 1) ≠ ivP C r (m + 1 + 1) := by
    rw [← heq]; simpa only [Nat.add_assoc] using hsp
  have hang := (cleanAt_conc_le_600_of_merged hclean hmem hne).2
  rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
  exact (ne_of_gt (m5_merged_right_sep hT d (j := m + 1) (by omega) (by omega) d.htriR hang)) (heq ▸ hus)

/-- The left hexagon flank cannot also neighbor the right corner apex. -/
theorem m5_left_hex_flank_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {u s : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r m u) (hm : 1 ≤ m)
    (hL : dist u (ivQ C r m) = 1) (hR : dist u (ivQ C r (m + 1)) = 1)
    (hs : s ∈ v10Upper C r m) (hus : dist u s = 1) :
    dist (ivQ C r (m + 1)) s ≠ 1 := by
  rw [v10Upper_eq hm] at hs
  obtain ⟨hnb, hn⟩ := Finset.mem_sdiff.mp hs
  have hsp : s ≠ ivP C r (m + 1) := by intro he; apply hn; simp [he]
  have hneq : ivQ C r m ≠ ivQ C r (m + 1) := by
    intro he
    have hd := m5_corner_apices_sep hT d
    rw [he, dist_self] at hd; norm_num at hd
  have hu := (unit_common_nb_eq_or_rhombus (by simpa only [dist_comm] using (ivQ_dists C r m).2)
    (by simpa only [dist_comm] using (ivQ_dists C r (m + 1)).1)
    (by simpa only [dist_comm] using hL) (by simpa only [dist_comm] using hR) hneq).resolve_left d.hne.2.1
  intro hd
  rcases unit_common_nb_eq_or_rhombus (by simpa only [dist_comm] using (ivQ_dists C r m).2)
    (by simpa only [dist_comm] using (ivQ_dists C r (m + 1)).1)
    (Finset.mem_filter.mp hnb).2 hd hneq with he | he
  · exact hsp he
  · have he : s = u := he.trans hu.symm
    rw [he, dist_self] at hus; norm_num at hus

/-- The degree-six case supplies both exact reservations, including when the
left reservation is already deferred as `sPrev` or `rCur`. -/
theorem m5_hex_reserved_flanks {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hcleanR : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hdeg6 : (unitNbs M.X u).card = 6) :
    dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ∧
    dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ∧
    ∃ sL rR : Plane,
      sL ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧
      rR ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧
      dist u sL = 1 ∧ dist u rR = 1 ∧
      sL ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ sL ∉ F.proc ∧
      rR ∈ mergedOpenCharged F (some sL) ∧ rR ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) sL ≠ 1 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) rR ≠ 1 := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hm := hI.core.hm_pos
  have hD := d.hlen
  have hDr : m + 3 ≤ intLen C r := d.hlen
  have hu := hI.core.hU u (by simp)
  obtain ⟨hL, hR, sL, rR, _, hsL, hrR, hsr, hsu, hru, _⟩ :=
    m5i_u5_deg6_flanks_small_sides hT hm d.hlen d.htriL d.htriR d.hnbs
      ⟨d.hne.1, d.hne.2.2.1, d.hne.2.2.2.1, d.hne.2.2.2.2⟩ hdeg6
  have hproc : ∀ x ∈ F.proc, x ≠ ivQ C r m → dist u x ≠ 1 := by
    intro x hx hq hd
    by_cases hp : x = F.pPrev
    · exact (m5_corner_boundary_nonadjacent d).1 (by simpa only [hp, hI.core.hpPrev] using hd)
    have hq' : x ≠ F.qPrev := fun he => hq (he.trans hI.core.hqPrev)
    by_cases htx : F.tPrev = some x
    · obtain ⟨_, hmerge, rfl⟩ := htPrev x htx
      exact (ne_of_gt (m5_last_merged_sep hT d hm hcleanL hmerge)) hd
    have hclosed : ¬ runIsActive F x := by
      rintro (hh | hh | hh)
      · exact hp hh
      · exact hq' hh
      · exact htx hh
    exact (Finset.mem_union.mp (hI.core.hcov.hcov_inner x hx hclosed
      (Finset.mem_filter.mpr ⟨hu.1, by simpa only [dist_comm] using hd⟩))).elim hu.2.2.1 hu.2.2.2.1
  have hsN := hsL
  have hrN := hrR
  rw [v10Upper_eq hm] at hsN
  rw [v10Upper_eq (by omega)] at hrN
  have hsq : sL ≠ ivQ C r m := by
    intro he
    have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsN).1).2
    rw [he, dist_self] at hd; norm_num at hd
  have hrq : rR ≠ ivQ C r m := by intro he; exact (Finset.mem_sdiff.mp hrN).2 (by simp [he, r])
  have hsnp : sL ∉ F.proc := fun hh => hproc sL hh hsq hsu
  have hrnp : rR ∉ F.proc := fun hh => hproc rR hh hrq hru
  have class_of : ∀ x, x ∈ M.X → x ∉ F.proc → dist u x = 1 →
      x ≠ ivP C r (m + 1) → x ≠ ivQ C r (m + 1) →
      x ∈ insOpt F.sPrev (insOpt F.rCur F.charged) := by
    intro x hxX hxP hdx hxp hxq
    have hxW : x ∉ cleanWx C nodeGeom r0 rule t := fun hh => (m5_corner_Wx_sep hg hcf ht hnm1 d x hh).1 hdx
    have hxU : x ≠ u := by intro he; rw [he, dist_self] at hdx; norm_num at hdx
    have hxF : x ∉ runFutureSet C r (intLen C r) m := by
      intro hh
      obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r _ _).mp hh
      · obtain ⟨j, hj, hjD, he⟩ := hj
        by_cases hj1 : j = m + 1
        · exact hxp (by simpa only [hj1] using he)
        · exact (ne_of_gt ((m5_corner_far_right hT d).1 j (by omega) hjD)) (by simpa only [he] using hdx)
      · obtain ⟨j, hj, hjD, he⟩ := hj
        by_cases hj1 : j = m + 1
        · exact hxq (by simpa only [hj1] using he)
        · exact (ne_of_gt ((m5_corner_far_right hT d).2 j (by omega) hjD)) (by simpa only [he] using hdx)
    have hc := hI.core.hcompl x hxX (by simpa only [Finset.mem_union, Finset.mem_singleton, not_or] using And.intro (And.intro hxW hxF) hxU) hxP
    rcases Finset.mem_union.mp hc with hc | hd
    · exact mem_insOpt_iff.mpr (Or.inr (mem_insOpt_iff.mpr (Or.inr hc)))
    · rcases (mem_runDeferred_iff F x).mp hd with he | he | he | he | he | he
      · exact False.elim (hxP (he ▸ F.hp_mem))
      · exact False.elim (hxP (he ▸ F.hq_mem))
      · exact False.elim (hxP (F.ht_mem x he).1)
      · exact mem_insOpt_iff.mpr (Or.inl he)
      · exact mem_insOpt_iff.mpr (Or.inr (mem_insOpt_iff.mpr (Or.inl he)))
      · rw [hI.core.hrNext_spec] at he; cases he
  have hsclass := class_of sL (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsN).1).1 hsnp hsu
    (by intro he; exact (Finset.mem_sdiff.mp hsN).2 (by simp [he, r]))
    (by intro he; exact (Finset.mem_sdiff.mp hsN).2 (by simp [he, r]))
  have hrclass := class_of rR (Finset.mem_filter.mp (Finset.mem_sdiff.mp hrN).1).1 hrnp hru
    (by intro he; exact (Finset.mem_sdiff.mp hrN).2 (by simp [he, r]))
    (by intro he
        have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hrN).1).2
        rw [he, dist_self] at hd; norm_num at hd)
  refine ⟨hL, hR, sL, rR, hsL, hrR, hsu, hru, hsclass, hsnp, ?_, hrnp,
    m5_left_hex_flank_sep hT d hm hL hR hsL hsu, m5_right_flank_not_adj_next hT d hcleanR hrR hru⟩
  exact Finset.mem_sdiff.mpr ⟨mem_insOpt_iff.mpr (Or.inr hrclass), by simpa [insOpt] using hsr.symm⟩

/-- Exact certificate budget obtained from any verified degree cap, with no
change to the processed frontier or reserved-flank identities. -/
theorem m5_open_to_merged_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    let ex := (capN - 1) - (if adjL then 1 else 0) -
      (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)
    ∃ G : RunFrontier M, G.rCur = r1 ∧ G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G ∧
      SoundPool10 G (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra ex qe P) := by
  intro ex
  obtain ⟨S, hp, hq, hu, hrS, hc, hcomp, ho, _, hnbs, _⟩ :=
    m5_open_step hg hcf ht hnm1 d hI hown hP adjL adjR sa ra hL hR hSL hSq r1
      (fun s hs => ⟨(hr s hs).1, (hr s hs).2.1⟩) hSR qe hqe
  have hbudget : ((unitNbs M.X u).card - 1) - (if adjL then 1 else 0) -
      (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0) ≤ ex := by
    dsimp [ex]
    omega
  let S' : Mid5CornerStep F F.sM.isSome r1.isSome adjL adjR sa ra ex qe :=
    { S with hu5_ext := S.hu5_ext.trans hbudget }
  have hcore := m5_right_reentry hg hcf ht hnm1 d hI S' hp hq hu hc hcomp ho
    (by simpa only [S', Mid5CornerStep.nextFrontier, hp, hq] using hnbs)
    (fun s hs => ⟨(hr s (hrS ▸ hs)).1, (hr s (hrS ▸ hs)).2.2⟩) htri
  exact ⟨S'.nextFrontier, hrS, rfl, rfl, rfl, hcore,
    SoundPool10.paretoMap_from6 (fun dp hd => SoundDP10.bridgeMid5ToRun S' hd) hP⟩

/-- Degree-cap version matching the exact nominal certificate pool. -/
theorem m5i_corner_bridge_mergedT_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {em : ℕ} (hem : em ≠ 2) (leave_s : Bool)
    (hem1 : em ≠ 1 → leave_s = false)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra ((capN - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe P) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 leave_s 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule em (t + 1) (.std B) := by
  obtain ⟨G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    m5_open_to_merged_budget hg hcf ht hnm1 d hI hown hP capN hcap adjL adjR sa ra hL hR hSL hSq r1 hr hSR qe hqe htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM⟩ := hclean G hrG htG hsG hnG hiG hPG
  have hD := d.hlen
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 1
    · exact he ▸ d.htriR
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_std_gen hg hcf ht hnm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM leave_s hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) hem (fun h => Or.inl (hem1 h))
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- Degree-cap version matching the exact nominal certificate pool. -/
theorem m5i_corner_bridge_mergedT_m1In_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : Open6Frontier M false} {P : List DP6}
    (hI : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) m u (cleanWx C nodeGeom r0 rule t) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P) (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN) (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, F.sM = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, F.sM = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ F.charged ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (ht1 : t + 1 < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun F.sM.isSome r1.isSome adjL adjR sa ra ((capN - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe P) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        (∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) ∧
        (st3 = false → (∀ v, sM = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) v = 1) ∧
          (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) ∩ insOpt sM H.charged).card ≤ 2)) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L tau st3 Q)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  obtain ⟨G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    m5_open_to_merged_budget hg hcf ht hnm1 d hI hown hP capN hcap adjL adjR sa ra hL hR hSL hSq r1 hr hSR qe hqe htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM, hst⟩ := hclean G hrG htG hsG hnG hiG hPG
  have hD := d.hlen
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 1
    · exact he ▸ d.htriR
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_m1In_gen hg ht hnm1 ht1 hm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) hst
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩
/-- Degree-cap version matching the exact nominal certificate pool. -/
theorem m5i_corner_bridge_mergedT_reserved_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P) (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (sLeft : Option Plane)
    (hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 left_R left_L : Bool)
    (hsLeftFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrLeftFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
 (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, sLeft = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, sLeft = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ mergedOpenCharged F sLeft ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (mergedOpenCharged F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {em : ℕ} (hem : em ≠ 2) (leave_s : Bool)
    (hem1 : em ≠ 1 → leave_s = false)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun sLeft.isSome r1.isSome adjL adjR sa ra ((capN - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 leave_s 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule em (t + 1) (.std B) := by
  obtain ⟨G, hGp, hGs, hGch, hiG, hPG⟩ := m5_open_of_merged_reserved
    (hg.hT_bound t ht hnm1) d hI.core hP hcleanL htPrev sLeft hsLeft L4_ge_2 left_R left_L hsLeftFlags hrLeftFlags
  have hoG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hI.hown
  exact m5i_corner_bridge_mergedT_budget hg hcf ht hnm1 d hiG hoG hPG capN hcap adjL adjR sa ra hL hR
    (by simpa only [hGs] using hSL) (by simpa only [hGs] using hSq) r1
    (by simpa only [hGch, hGp, mergedOpenCharged] using hr) hSR qe
    (by simpa only [hGch, mergedOpenCharged] using hqe) htri
    hem leave_s hem1 hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hGs] using hclean)

/-- Degree-cap version matching the exact nominal certificate pool. -/
theorem m5i_corner_bridge_mergedT_m1In_reserved_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P) (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (sLeft : Option Plane)
    (hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧ s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc)
    (L4_ge_2 left_R left_L : Bool)
    (hsLeftFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrLeftFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
 (adjL adjR sa ra : Bool)
    (hL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, sLeft = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, sLeft = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ mergedOpenCharged F sLeft ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (mergedOpenCharged F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (ht1 : t + 1 < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ G : RunFrontier M, G.rCur = r1 → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun sLeft.isSome r1.isSome adjL adjR sa ra ((capN - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        (∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) ∧
        (st3 = false → (∀ v, sM = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) v = 1) ∧
          (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) ∩ insOpt sM H.charged).card ≤ 2)) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L tau st3 Q)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  obtain ⟨G, hGp, hGs, hGch, hiG, hPG⟩ := m5_open_of_merged_reserved
    (hg.hT_bound t ht hnm1) d hI.core hP hcleanL htPrev sLeft hsLeft L4_ge_2 left_R left_L hsLeftFlags hrLeftFlags
  have hoG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hI.hown
  exact m5i_corner_bridge_mergedT_m1In_budget hg hcf ht hnm1 d hiG hoG hPG capN hcap adjL adjR sa ra hL hR
    (by simpa only [hGs] using hSL) (by simpa only [hGs] using hSq) r1
    (by simpa only [hGch, hGp, mergedOpenCharged] using hr) hSR qe
    (by simpa only [hGch, mergedOpenCharged] using hqe) htri
    ht1 hm1 hlen hdeg Q sM M_ge_2 has_R has_L tau st3
    (by simpa only [hGs] using hclean)
private lemma four_neighbors_external_le_two {M : MinimalCounterexample19_72}
    {q a b c e : Plane} {charged : Finset Plane}
    (ha : a ∈ unitNbs M.X q) (hb : b ∈ unitNbs M.X q)
    (hc : c ∈ unitNbs M.X q) (he : e ∈ unitNbs M.X q)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hnot : ∀ v ∈ ({a, b, c, e} : Finset Plane), v ∉ charged) :
    (unitNbs M.X q ∩ charged).card ≤ 2 := by
  classical
  have hK : ({a, b, c, e} : Finset Plane) ⊆ unitNbs M.X q := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, e} : Finset Plane).card = 4 := by simp [hab, hac, hae, hbc, hbe, hce]
  have h6 := Erdos1066.Lower19_72.GeomPentagon.unitNbs_card_le_six M.hX q
  have heq := Finset.card_sdiff_add_card_inter (unitNbs M.X q) ({a, b, c, e} : Finset Plane)
  rw [Finset.inter_eq_right.mpr hK, hcard] at heq
  have hle := inter_charged_card_le_sdiff (X := M.X) (x := q) hnot
  omega

/-- Automatic degree-six entry and corner transition, with both forced flank
flags and the exact external budget one; the right-apex budget is at most two. -/
theorem m5_hex_open_to_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hcleanR : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hdeg6 : (unitNbs M.X u).card = 6)
    (L4_ge_2 left_R left_L : Bool)
    (hsFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (rR : Plane) (G : RunFrontier M), G.rCur = some rR ∧ G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G ∧
      SoundPool10 G (poolBridgeMid5ToRun true true true true true true 1 2
        (poolExtractRunToOpen6 L4_ge_2 left_R true left_L F.tPrev.isSome P)) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hD := d.hlen
  have hDr : m + 3 ≤ intLen C r := d.hlen
  obtain ⟨hL, hR, sL, rR, hsL, hrR, hsu, hru, hsclass, hsnp, hrclass, hrnp, hssep, hrsep⟩ :=
    m5_hex_reserved_flanks hg hcf ht hnm1 d hI hcleanL hcleanR htPrev hdeg6
  obtain ⟨A, hAp, hAs, hAch, hiA, hPA⟩ := m5_open_of_merged_reserved (hg.hT_bound t ht hnm1) d
    hI.core hP hcleanL htPrev (some sL) (by intro s hs; cases hs; exact ⟨hsL, hsclass, hsnp⟩)
    L4_ge_2 left_R left_L hsFlags hrFlags
  have hoA : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) A.proc := by
    rw [hAp]; simpa only [blockOf_succ] using hI.hown
  have hpC := hiA.future (ivP C r (m + 1)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 1, by omega, by omega, rfl⟩⟩)
  have hpN := hiA.future (ivP C r (m + 2)) ((mem_runFutureSet_iff C r _ _).mpr
    ⟨C.mem_X _, Or.inl ⟨m + 2, by omega, by omega, rfl⟩⟩)
  have hrN := hrR
  rw [v10Upper_eq (by omega)] at hrN
  have hrPc : rR ≠ ivP C r (m + 1) := by intro he; exact (Finset.mem_sdiff.mp hrN).2 (by simp [he, r])
  have hrPn : rR ≠ ivP C r (m + 2) := by intro he; exact (Finset.mem_sdiff.mp hrN).2 (by simp [he, r, Nat.add_assoc])
  have hur : u ≠ rR := by intro he; rw [he, dist_self] at hru; norm_num at hru
  have huX := (hI.core.hU u (by simp)).1
  have hqe : (unitNbs M.X (ivQ C r (m + 1)) ∩ (A.charged \ insOpt (some rR) ∅)).card ≤ 2 := by
    apply four_neighbors_external_le_two
      (a := ivP C r (m + 1)) (b := ivP C r (m + 2)) (c := u) (e := rR)
    · exact Finset.mem_filter.mpr ⟨C.mem_X _, by simpa only [dist_comm] using (ivQ_dists C r (m + 1)).1⟩
    · exact Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; simpa only [Nat.add_assoc] using (ivQ_dists C r (m + 1)).2⟩
    · exact Finset.mem_filter.mpr ⟨huX, by simpa only [dist_comm] using hR⟩
    · exact (Finset.mem_sdiff.mp hrN).1
    · exact cut_ex_ivP_ne C r (by omega) (by omega)
    · exact d.hne.2.1.symm
    · exact hrPc.symm
    · exact d.hne.2.2.1.symm
    · exact hrPn.symm
    · exact hur
    · intro v hv hvch
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hpC.2.1 (Finset.mem_sdiff.mp hvch).1
      · exact hpN.2.1 (Finset.mem_sdiff.mp hvch).1
      · exact hiA.u_fresh.2.1 (Finset.mem_sdiff.mp hvch).1
      · exact (Finset.mem_sdiff.mp hvch).2 (by simp [insOpt])
  have hrA : ∀ s, some rR = some s → s ∈ A.charged ∧ s ∉ A.proc ∧ dist (ivQ C r (m + 2)) s ≠ 1 := by
    intro s hs; cases hs
    exact ⟨by simpa only [hAch, mergedOpenCharged] using hrclass, by rwa [hAp], hrsep⟩
  obtain ⟨G, hrG, htG, hsG, hnG, hiG, hPG⟩ := m5_open_to_merged hg hcf ht hnm1 d hiA hoA hPA
    true true true true (by simp [hL]) (by simp [hR]) (by simp [hAs, hsu])
    (by intro s hs; have he := Option.some.inj (hAs.symm.trans hs); simpa only [← he] using hssep)
    (some rR) hrA (by simp [hru]) 2 hqe htri
  exact ⟨rR, G, hrG, htG, hsG, hnG, hiG, by simpa [hAs, hdeg6] using hPG⟩


/-- Automatic hexagon corner composition into the selected junction representation. -/
theorem m5i_hex_corner_bridge_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hcleanR : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hdeg6 : (unitNbs M.X u).card = 6)
    (L4_ge_2 left_R left_L : Bool)
    (hsFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {em : ℕ} (hem : em ≠ 2) (leave_s : Bool)
    (hem1 : em ≠ 1 → leave_s = false)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ (rR : Plane) (G : RunFrontier M), G.rCur = some rR → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun true true true true true true 1 2
        (poolExtractRunToOpen6 L4_ge_2 left_R true left_L F.tPrev.isSome P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) ell) v = 1) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L tau st3 leave_s 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule em (t + 1) (.std B) := by
  obtain ⟨rR, G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    m5_hex_open_to_merged hg hcf ht hnm1 d hI hP hcleanL hcleanR htPrev hdeg6
      L4_ge_2 left_R left_L hsFlags hrFlags htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM⟩ := hclean rR G hrG htG hsG hnG hiG hPG
  have hD := d.hlen
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 1
    · exact he ▸ d.htriR
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_std_gen hg hcf ht hnm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM leave_s hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) hem (fun h => Or.inl (hem1 h))
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩

/-- Automatic hexagon corner composition into the selected junction representation. -/
theorem m5i_hex_corner_bridge_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hcleanR : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      Erdos1066.Lower19_72.OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hdeg6 : (unitNbs M.X u).card = 6)
    (L4_ge_2 left_R left_L : Bool)
    (hsFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (ht1 : t + 1 < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {ell : ℕ} (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = ell + 2)
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (ell + 1))).card = 4)
    (Q : List DP10) (sM : Option Plane) (M_ge_2 has_R has_L tau st3 : Bool)
    (hclean : ∀ (rR : Plane) (G : RunFrontier M), G.rCur = some rR → G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) ∅ G →
      SoundPool10 G (poolBridgeMid5ToRun true true true true true true 1 2
        (poolExtractRunToOpen6 L4_ge_2 left_R true left_L F.tPrev.isSome P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) ell ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R && !tau) ∧ H.rCur.isSome = (has_L && !tau) ∧
        (∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc) ∧
        (st3 = false → (∀ v, sM = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) v = 1) ∧
          (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (ell + 1)) ∩ insOpt sM H.charged).card ≤ 2)) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L tau st3 Q)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  obtain ⟨rR, G, hrG, htG, hsG, hnG, hiG, hPG⟩ :=
    m5_hex_open_to_merged hg hcf ht hnm1 d hI hP hcleanL hcleanR htPrev hdeg6
      L4_ge_2 left_R left_L hsFlags hrFlags htri
  obtain ⟨H, hiH, hPH, htH, hsH, hrH, hSM, hst⟩ := hclean rR G hrG htG hsG hnG hiG hPG
  have hD := d.hlen
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) ell) := by
    by_cases he : ell = m + 1
    · exact he ▸ d.htriR
    · exact htri ell (by omega) (by omega)
  obtain ⟨B, hB, hPB, hWB⟩ := mergedT_extract_m1In_gen hg ht hnm1 ht1 hm1 hiH hPH hlen rfl
    hdeg htri0 (htri (ell + 1) (by omega) (by omega)) sM hSM M_ge_2 has_R has_L st3
    (by rwa [htH]) (by rwa [htH]) hst
  exact ⟨B, hB, by rwa [htH] at hPB, hWB⟩
/-- The certified mode choice supplies exactly the low-side hypotheses used by
both corner phases, or the high credit together with the only-33 flag bounds.
The unrestricted mode may always use the zero-credit certificate. -/
theorem mnti_v9_mode_dispatch {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hfam : IntervalNodeFamily C r .mnti) :
    ∃ (m : ℕ) (wA wB : Plane), MntiCornerData C r m wA wB ∧
      V9Cert C r 0 .none .none 0 0 ∅ ∅ ∧
      ((∃ lowA lowB : Bool, lowA ≠ lowB ∧
          (lowA = true → (mntiOutA C r m wA wB).card ≤ 2) ∧
          (lowB = true → (mntiOutB C r m wA wB).card ≤ 2)) ∨
       (IsOnly33 C r m wA wB ∧
        V9Cert C r (-259) .none .none 0 0 ∅ ∅ ∧
        ∀ aqL aqR aw : Bool,
          (dist wA (ivQ C r m) = 1 ↔ aqL = true) →
          (dist wB (ivQ C r (m + 2)) = 1 ↔ aqR = true) →
          (dist wA wB = 1 ↔ aw = true) →
          (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ (1 : ℕ) ∧
          (if aqR then 1 else 0) + (if aw then 1 else 0) ≤ (1 : ℕ))) := by
  obtain ⟨m, wA, wB, d, hzero, hmode⟩ := mnti_certified_mode_cases hfam
  refine ⟨m, wA, wB, d, hzero, ?_⟩
  rcases hmode with hlo | ⟨h33, _, hhi⟩
  · exact Or.inl hlo
  · exact Or.inr ⟨h33, hhi, fun _ _ _ hL hR hW =>
      mnti_only33_flag_bounds d h33 hL hR hW⟩

#print axioms endpoint_defect_tail_bridge
#print axioms tri_end_double_defect_std_clean_bridge
#print axioms endpoint_defect_extract_cut
#print axioms endpoint_defect_bridge_cut
#print axioms plainB_protected_clean_run_entry
#print axioms endpoint_std_protected_entry
#print axioms double_defect_std_clean_bridge
#print axioms double_defect_m1_nt_clean_bridge
#print axioms stepPlain_paid_apex
#print axioms closeM1_paid_sound
#print axioms closeM1_paid_pool
#print axioms m1_closed_tri_step
#print axioms m1_closed_tri_entry_exact
#print axioms m1_closed_tri_entry_compl
#print axioms m1_closed_tri_window_compl
#print axioms m1_closed_tri_plainMid_exact
#print axioms m1_tri_protected_entry
#print axioms double_defect_m1_tri_clean_bridge
#print axioms mergedTCore_change_Wx_on_X
#print axioms endpoint_tail_reserved_sep
#print axioms end_defect_std_protected_entry
#print axioms end_defect_std_clean_bridge
#print axioms end_defect_m1_protected_entry
#print axioms end_defect_m1_clean_bridge
#print axioms mnti_left_apex_future
#print axioms mnti_stepA_known
#print axioms mnti_open_stepA
#print axioms mnti_stepA_right_fresh
#print axioms mnti_open_R0_bridge
#print axioms mnti_stepB_known
#print axioms mnti_right_apex_no_proc
#print axioms mnti_right_step_reserved
#print axioms mnti_stepB_compl_reserved
#print axioms window_cleanWx_sep_all
#print axioms mnti_stepA_Wx_fresh
#print axioms mnti_right_reentry
#print axioms mnti_open_to_merged
#print axioms mnti_corner_bridge_mergedT
#print axioms mergedT_corner_reservation_necessary
#print axioms corner_sector_merged_left_sep
#print axioms mnti_last_merged_sep
#print axioms mnti_open_of_merged_reserved
#print axioms m5_corner_data_exists
#print axioms m5_corner_sector
#print axioms m5_corner_apices_sep
#print axioms m5_last_merged_sep
#print axioms m5_open_of_merged_reserved
#print axioms m5_corner_compl_reserved
#print axioms m5_corner_boundary_nonadjacent
#print axioms m5_corner_far_right
#print axioms m5_corner_Wx_sep
#print axioms m5_corner_known
#print axioms m5_open_step
#print axioms m5_right_reentry
#print axioms m5_open_to_merged
#print axioms m5i_corner_bridge_mergedT
#print axioms m5i_corner_bridge_mergedT_m1In
#print axioms m5i_corner_bridge_mergedT_reserved
#print axioms m5i_corner_bridge_mergedT_m1In_reserved
#print axioms mnti_corner_bridge_mergedT_reserved
#print axioms mnti_open_R0_bridge_reserved
#print axioms open6L0_charge_closed
#print axioms mnti_corner_right_endpoints
#print axioms mnti_L0_std_open
#print axioms mnti_L0_m1_open
#print axioms mnti_L0_std_R0_bridge
#print axioms mnti_L0_std_merged_bridge
#print axioms mnti_L0_m1_R0_bridge
#print axioms mnti_L0_m1_merged_bridge
#print axioms m5_merged_right_sep
#print axioms m5_right_flank_not_adj_next
#print axioms m5_left_hex_flank_sep
#print axioms m5_hex_reserved_flanks
#print axioms m5_open_to_merged_budget
#print axioms m5i_corner_bridge_mergedT_budget
#print axioms m5i_corner_bridge_mergedT_m1In_budget
#print axioms m5i_corner_bridge_mergedT_reserved_budget
#print axioms m5i_corner_bridge_mergedT_m1In_reserved_budget
#print axioms m5_hex_open_to_merged
#print axioms m5i_hex_corner_bridge_std
#print axioms m5i_hex_corner_bridge_m1In
#print axioms mnti_v9_mode_dispatch

end Erdos1066.Lower19_72.OuterV10CornerCompose
