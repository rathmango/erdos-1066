module

public import Erdos1066.Lower19_72_OuterRuleSound_SharedM1

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-!
# Step 5b (Part 3): `em = 2` M1-Entry & M1In-Exit Runners Under `WinInv3V2`

Bridges the `em = 2` (`m1_sel`) reservation geometry (`cornerUpperL_gen` / `cornerUpperR_gen`)
and the `(t = 1, rule.la = 0, pid = 9)` post-prepay `d9_orig → d9_qA` swap to the V10 exact
`CleanStrip` and `SubStripCtx` runners:
1. **`m1_apexUpper0_eq` & `m1_apexUpperL_eq`**: Exact Finset identities relating `cornerUpperR_gen`
   and `cornerUpperL_gen` to `unitNbs M.X (ivQ ...) \ {...}`.
2. **`d9_qA`, `initRunFromM1_d9_qA_eq`, `soundM1Out_d9_to_qA`**: Exact `DP10` output invariance
   and `SoundM1Out` transport moving `m1ActualA C r0` from `Fp.charged` into `qLeft` at
   `(t = 1, rule.la = 0, pid = 9)`.
3. **`v10_init_fromM1_win_v2`, `v10_init_fromM1_win_len3_v2`, `sub_init_fromM1_win_v2`**:
   Unified M1-entry runners under `JuncCovV2` + `SoundJuncPoolV2` + `WinInv3V2`.
4. **`outer_extractRunToM1In_v2_cov`, `runWin_extract_m1In_v2`, `subRunWin_extract_m1In_v2`**:
   Unified `em_out = 2` exit runners producing `JuncCovV2` + `SoundJuncPoolV2` + `WinInv3V2` via
   `eraseChargedRun F {m1ActualB C rM1}` + `m1ActualB_not_prev_apexUpper`.
5. **`a5_ant_v10_m1_v2`, `a5_ant_v10_m1_m1In_v2`, `double_defect_v10_m1_v2`,
   `s3_cleanStrip_step_fromM1_v2`**: V2 M1-entry wrappers for `A5`/`Ant`, `E5_*`/`Ent_*`, and `S3A`.
-/

namespace Erdos1066.Lower19_72.OuterRuleSound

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
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterPentagonCredits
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
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast EndKind
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertRule

private lemma mem_insOpt_mr {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma mem_deferred_mr {M : MinimalCounterexample19_72} {F : RunFrontier M} {v : Plane} :
    v ∈ runDeferred F ↔
      v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨
      F.rCur = some v ∨ F.rNext = some v := by
  classical
  unfold runDeferred
  simp only [Finset.mem_insert, mem_insOpt_mr, Finset.notMem_empty, or_false]

private lemma mr_uVec_ne_of_angle_diff {α β : ℝ}
    (h1 : 0 < β - α) (h2 : β - α < 2 * Real.pi) :
    uVec α ≠ uVec β := by
  intro heq
  have hdot_self : dot2 (uVec α) (uVec α) = 1 := by
    have := dot2_uVec_eq_cos α α; rwa [sub_self, Real.cos_zero] at this
  have hd := dot2_uVec_eq_cos α β
  rw [← heq, hdot_self] at hd
  have hcos1 : Real.cos (β - α) = 1 := by
    rw [← Real.cos_neg, show -(β - α) = α - β by ring]; exact hd.symm
  by_cases hpi : β - α ≤ Real.pi
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith [Real.pi_pos], hpi⟩
      (by linarith [Real.pi_pos] : (0 : ℝ) < β - α)
    rw [Real.cos_zero] at hlt; linarith
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], show 2 * Real.pi - (β - α) ≤ Real.pi by linarith⟩
      (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi - (β - α))
    rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt; linarith

lemma card_le_two_of_sdiff_opt_le_one {S : Finset Plane} {sOpt : Option Plane}
    (h : (S \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) :
    S.card ≤ 2 := by
  classical
  cases sOpt with
  | none =>
    simp only [Finset.sdiff_empty] at h; omega
  | some s =>
    dsimp only at h
    by_cases hs : s ∈ S
    · have he := Finset.card_erase_add_one hs
      rw [← Finset.sdiff_singleton_eq_erase] at he; omega
    · have hEq : S \ {s} = S := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hs)
      rw [hEq] at h; omega

/-! ## Section 1: `cornerUpperR_gen` / `cornerUpperL_gen` Identities & `d9_orig → d9_qA` Swap -/

/-- For an `M1` interval `rM1` followed by `rR = cycNext C rM1`, `apexUpper C rM1 0` coincides
with `unitNbs M.X (ivQ C rR 0) \ {ivP C rR 0, ivP C rR 1, ivQ C rR 1}`. -/
lemma m1_apexUpper0_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {rM1 : Fin (numIntervals C)} (hm1 : IsM1Edge C rM1) :
    let rR := cycNext (numIntervals_pos C) rM1
    apexUpper C rM1 0 =
      unitNbs M.X (ivQ C rR 0) \ {ivP C rR 0, ivP C rR 1, ivQ C rR 1} := by
  classical
  set rR := cycNext (numIntervals_pos C) rM1
  have hv1 : intVert C rM1 1 = intVert C rR 0 := by
    rw [intVert_zero, show (1 : ℕ) = intLen C rM1 from hm1.1.symm, intVert_last]
  have hv2 : intVert C rM1 2 = intVert C rR 1 := by
    rw [← next_intVert C rM1 1, ← next_intVert C rR 0, hv1]
  have hv3 : intVert C rM1 3 = intVert C rR 2 := by
    rw [← next_intVert C rM1 2, ← next_intVert C rR 1, hv2]
  have hq1 : intApex C rM1 1 = ivQ C rR 0 := by
    unfold intApex ivQ; rw [hv1, hv2]
  have hq2 : intApex C rM1 2 = ivQ C rR 1 := by
    unfold intApex ivQ; rw [hv2, hv3]
  have hp1 : C.poly.v (intVert C rM1 1) = ivP C rR 0 := by unfold ivP; rw [hv1]
  have hp2 : C.poly.v (intVert C rM1 2) = ivP C rR 1 := by unfold ivP; rw [hv2]
  have hq0_not_X : intApex C rM1 0 ∉ M.X := by
    intro hX
    apply hm1.2
    unfold isTriEdge
    unfold intApex at hX
    rwa [← next_intVert, intVert_zero] at hX
  ext v
  simp only [apexUpper, hq1, hq2, hp1, hp2, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨hnb, h1, h2, _, h4⟩
    exact ⟨hnb, h1, h2, h4⟩
  · rintro ⟨hnb, h1, h2, h4⟩
    refine ⟨hnb, h1, h2, fun he => hq0_not_X (he ▸ (Finset.mem_filter.mp hnb).1), h4⟩

/-- For an interval `rL` of length `m + 2` (`m ≥ 1`) followed by `M1` interval `rM1 = cycNext C rL`,
`apexUpper C rL m = unitNbs M.X (ivQ C rL (m + 1)) \ {ivP C rL (m + 1), ivP C rL (m + 2), ivQ C rL m}`. -/
lemma m1_apexUpperL_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {rL rM1 : Fin (numIntervals C)} {m : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = rM1)
    (hm1 : IsM1Edge C rM1)
    (hmE : m + 2 = intLen C rL) :
    apexUpper C rL m =
      unitNbs M.X (ivQ C rL (m + 1)) \ {ivP C rL (m + 1), ivP C rL (m + 2), ivQ C rL m} := by
  classical
  have hv_end : intVert C rL (m + 2) = deg3Idx C rM1 := by
    rw [← hr, hmE]; exact intVert_last C rL
  have hq_end_not_X : intApex C rL (m + 2) ∉ M.X := by
    intro hX
    apply hm1.2
    unfold isTriEdge
    unfold intApex at hX
    rwa [← next_intVert C rL (m + 2), hv_end] at hX
  ext v
  simp only [apexUpper, ivQ, ivP, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨hnb, h1, h2, h3, _⟩
    exact ⟨hnb, h1, h2, h3⟩
  · rintro ⟨hnb, h1, h2, h3⟩
    refine ⟨hnb, h1, h2, h3, fun he => hq_end_not_X (he ▸ (Finset.mem_filter.mp hnb).1)⟩

/-- The single `DP14` vector of `poolGet 9` (`(t = 1, rule.la = 0, pid = 9)`). -/
def d9_orig : DP14 :=
  ⟨0, (-1000000), 34, (-1000000), (-1000000), (-1000000), (-1000000),
   (-1000000), (-1000000), (-1000000), 15, (-1000000), (-1000000), (-1000000)⟩

/-- Re-indexed `DP14` after moving `wA = m1ActualA C r0` from `charged` into `qLeft = some wA`:
`.empty true = 0`, `.on true false = 34`, `.off true false false = 15`. -/
def d9_qA : DP14 :=
  ⟨(-1000000), 0, (-1000000), (-1000000), 34, (-1000000), (-1000000),
   (-1000000), (-1000000), (-1000000), 15, (-1000000), (-1000000), (-1000000)⟩

lemma poolGet_nine_eq : CertRule.poolGet 9 = (.m1 [d9_orig], false) := rfl

/-- Exact `DP10` output identity between `d9_qA` and `d9_orig` under `initRunFromM1 true`. -/
lemma initRunFromM1_d9_qA_eq (has_L1 st1_is_2 : Bool) (q_ext1 qb_ext : Nat)
    (hq1 : q_ext1 ≤ 2) (hqb : qb_ext = 1 ∨ qb_ext = 2) :
    initRunFromM1 true has_L1 st1_is_2 q_ext1 qb_ext d9_qA =
      initRunFromM1 true has_L1 st1_is_2 q_ext1 qb_ext d9_orig := by
  have hq1_cases : q_ext1 = 0 ∨ q_ext1 = 1 ∨ q_ext1 = 2 := by omega
  cases has_L1 <;> cases st1_is_2 <;>
    rcases hq1_cases with rfl | rfl | rfl <;>
    rcases hqb with rfl | rfl <;>
    decide

lemma poolInitRunFromM1_d9_qA_eq (has_L1 st1_is_2 : Bool) (q_ext1 qb_ext : Nat)
    (hq1 : q_ext1 ≤ 2) (hqb : qb_ext = 1 ∨ qb_ext = 2) :
    poolInitRunFromM1 true has_L1 st1_is_2 q_ext1 qb_ext [d9_qA] =
      poolInitRunFromM1 true has_L1 st1_is_2 q_ext1 qb_ext [d9_orig] := by
  simp [poolInitRunFromM1, paretoMap, initRunFromM1_d9_qA_eq has_L1 st1_is_2 q_ext1 qb_ext hq1 hqb]

/-- Post-prepay `M1OutFrontier` moving `wA` from `Fp.charged` into `qLeft = some wA`. -/
noncomputable def m1OutMoveToQLeft {M : MinimalCounterexample19_72}
    (Fp : M1OutFrontier M) (wA : Plane) (hwA_X : wA ∈ M.X) (hwA_np : wA ∉ Fp.proc) :
    M1OutFrontier M := by
  classical
  exact
    { proc := Fp.proc
      hproc_sub := Fp.hproc_sub
      charged := Fp.charged.erase wA
      hcharged_sub := (Finset.erase_subset _ _).trans Fp.hcharged_sub
      pCur := Fp.pCur
      hp_mem := Fp.hp_mem
      hp_not_ch := fun h => Fp.hp_not_ch (Finset.mem_erase.mp h).2
      qLeft := some wA
      hq_sub := fun q hq => by
        cases hq
        exact ⟨hwA_X, Finset.notMem_erase _ _, fun h => hwA_np (h ▸ Fp.hp_mem)⟩
      preSet := Fp.preSet.erase wA }

/-- Transport `SoundM1Out Fp d9_orig` to `SoundM1Out (m1OutMoveToQLeft Fp wA ...) d9_qA` at
`(t = 1, rule.la = 0, pid = 9)` whenever `wA ∈ Fp.charged`. -/
lemma soundM1Out_d9_to_qA {M : MinimalCounterexample19_72}
    {Fp : M1OutFrontier M} {pA pB wA : Plane}
    (hproc_sub : Fp.proc ⊆ {pA, pB}) (hpA_mem : pA ∈ Fp.proc) (hpCur : Fp.pCur = pB)
    (hdpApB : dist pA pB = 1) (hdpBwA : dist pB wA ≠ 1)
    (hwA_X : wA ∈ M.X) (hwA_np : wA ∉ Fp.proc)
    (hdpAwA : dist pA wA = 1) (hwA_ch : wA ∈ Fp.charged)
    (hd : SoundM1Out Fp d9_orig) :
    SoundM1Out (m1OutMoveToQLeft Fp wA hwA_X hwA_np) d9_qA := by
  classical
  have hpA_ne_pB : pA ≠ pB := fun h => by rw [h, dist_self] at hdpApB; norm_num at hdpApB
  intro s hgt
  cases s with
  | empty cq =>
    cases cq with
    | false => simp [d9_qA, DP14.get, NEG] at hgt
    | true =>
      have hsc0 : d9_qA.get (.empty true) = 0 := rfl
      refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _,
        by intro x hx; exact False.elim (Finset.notMem_empty _ hx),
        (fun h => by cases h),
        (by simp [M1State.xp]),
        (fun h => by simp [openNbPlane] at h),
        (fun q hq => by cases hq; simp [M1State.cs]),
        (fun q hq _ => by cases hq; simp [openNbPlane]),
        (fun w _ hnb => by simp [openNbPlane] at hnb),
        ?_⟩
      simp [hsc0, m1OutMoveToQLeft, M1State.cq, M1State.cs, openNbPlane]
  | on cq cs =>
    cases cq <;> cases cs
    · simp [d9_qA, DP14.get, NEG] at hgt
    · simp [d9_qA, DP14.get, NEG] at hgt
    · obtain ⟨T, pre, hsub, hpre, hind, _, hxp, hcp, _, _, hwBPre, hsc⟩ :=
        hd (.on false false) (by decide)
      have hpB_in : pB ∈ T := (hpCur ▸ hxp).mpr rfl
      have hpA_notin : pA ∉ T := fun hpA_in =>
        hind hpA_in hpB_in hpA_ne_pB hdpApB
      have hT_eq : T = {pB} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hx2 := hproc_sub (hsub hx); rw [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact absurd hx hpA_notin
          · rfl
        · rintro rfl; exact hpB_in
      have hwA_not_nb : wA ∉ openNbPlane M.X T := by
        rw [hT_eq]; intro hnb
        obtain ⟨_, _, x, hx, hdx⟩ := Finset.mem_filter.mp hnb
        rw [Finset.mem_singleton] at hx; subst hx
        exact hdpBwA hdx
      have hinter_eq : openNbPlane M.X T ∩ ((Fp.charged.erase wA) ∪ pre) =
          openNbPlane M.X T ∩ (Fp.charged ∪ pre) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨h1, ⟨_, h2⟩ | h2⟩
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, h2 | h2⟩
          · exact ⟨h1, Or.inl ⟨fun he => hwA_not_nb (he ▸ h1), h2⟩⟩
          · exact ⟨h1, Or.inr h2⟩
      refine ⟨T, pre, hsub, hpre, hind, fun _ => ⟨pB, hpB_in⟩,
        by simp [m1OutMoveToQLeft, hpCur, hpB_in, M1State.xp],
        fun h => (hcp h).imp (fun hc => by cases hc) id,
        fun q hq => by
          cases hq
          have : wA ∉ T := fun h => hwA_np (hsub h)
          simp [this, M1State.cs],
        fun q hq _ => by
          cases hq
          exact ⟨fun h => hwA_np (hsub h), Or.inl hwA_not_nb⟩,
        fun w hw hnb => hwBPre w (Finset.mem_erase.mp hw).2 (by simpa [m1OutMoveToQLeft] using hnb),
        ?_⟩
      have hsc_eq : d9_qA.get (.on true false) = d9_orig.get (.on false false) := rfl
      rw [hsc_eq]
      refine le_trans hsc ?_
      dsimp only [m1OutMoveToQLeft]
      rw [hinter_eq]
      have hWN : W_N ≤ 0 := by decide
      cases Fp.qLeft with
      | none => simp [M1State.cq, M1State.cs]
      | some _ => simp [M1State.cq, M1State.cs]; nlinarith
    · simp [d9_qA, DP14.get, NEG] at hgt
  | off cp cq cs =>
    cases cp <;> cases cq <;> cases cs
    · simp [d9_qA, DP14.get, NEG] at hgt
    · simp [d9_qA, DP14.get, NEG] at hgt
    · simp [d9_qA, DP14.get, NEG] at hgt
    · simp [d9_qA, DP14.get, NEG] at hgt
    · obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, _, _, _, hwBPre, hsc⟩ :=
        hd (.off true false false) (by decide)
      have hpB_notin : pB ∉ T := fun h => by
        have := (hpCur ▸ hxp).mp h; simp [M1State.xp] at this
      obtain ⟨x0, hx0⟩ := hne rfl
      have hx0_eq : x0 = pA := by
        have hx2 := hproc_sub (hsub hx0); rw [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · rfl
        · exact absurd hx0 hpB_notin
      have hpA_in : pA ∈ T := hx0_eq ▸ hx0
      have hT_eq : T = {pA} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hx2 := hproc_sub (hsub hx); rw [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · rfl
          · exact absurd hx hpB_notin
        · rintro rfl; exact hpA_in
      have hwA_nb : wA ∈ openNbPlane M.X T := by
        rw [hT_eq]
        refine Finset.mem_filter.mpr ⟨hwA_X, ?_, pA, Finset.mem_singleton_self _, hdpAwA⟩
        rw [Finset.mem_singleton]
        exact fun h => hwA_np (h ▸ hpA_mem)
      have hwA_in_old : wA ∈ openNbPlane M.X T ∩ (Fp.charged ∪ pre) :=
        Finset.mem_inter.mpr ⟨hwA_nb, Finset.mem_union.mpr (Or.inl hwA_ch)⟩
      let pre' : Finset Plane := pre.erase wA
      have hinter_erase : openNbPlane M.X T ∩ ((Fp.charged.erase wA) ∪ pre') =
          (openNbPlane M.X T ∩ (Fp.charged ∪ pre)).erase wA := by
        ext v; simp only [pre', Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
        tauto
      have hcard_eq : ((openNbPlane M.X T ∩ ((Fp.charged.erase wA) ∪ pre')).card : Int) + 1 =
          ((openNbPlane M.X T ∩ (Fp.charged ∪ pre)).card : Int) := by
        rw [hinter_erase]
        have he := Finset.card_erase_add_one hwA_in_old
        omega
      refine ⟨T, pre', hsub, (Finset.erase_subset _ _).trans hpre, hind,
        fun _ => ⟨pA, hpA_in⟩,
        by simp [m1OutMoveToQLeft, hpCur, hpB_notin, M1State.xp],
        fun _ => Or.inl rfl,
        fun q hq => by
          cases hq
          have : wA ∉ T := fun h => hwA_np (hsub h)
          simp [this, M1State.cs],
        fun _ _ hcq => by simp [M1State.cq] at hcq,
        fun w hw hnb => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
          hwBPre w (Finset.mem_erase.mp hw).2 (by simpa [m1OutMoveToQLeft] using hnb)⟩,
        ?_⟩
      have hsc_eq : d9_qA.get (.off true false false) = d9_orig.get (.off true false false) := rfl
      rw [hsc_eq]
      refine le_trans hsc ?_
      have hqL_eq : (m1OutMoveToQLeft Fp wA hwA_X hwA_np).qLeft = some wA := rfl
      have hch_eq : (m1OutMoveToQLeft Fp wA hwA_X hwA_np).charged = Fp.charged.erase wA := rfl
      rw [hqL_eq, hch_eq]
      have hWN : W_N ≤ 0 := by decide
      cases Fp.qLeft with
      | none =>
        simp only [M1State.cq, M1State.cs, Option.isSome, Bool.not_false, Bool.and_self,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, ← hcard_eq]
        nlinarith
      | some q0 =>
        simp only [M1State.cq, M1State.cs, Option.isSome, Bool.not_false, Bool.and_self,
          ↓reduceIte, ← hcard_eq]
        nlinarith
    · simp [d9_qA, DP14.get, NEG] at hgt
    · simp [d9_qA, DP14.get, NEG] at hgt
    · simp [d9_qA, DP14.get, NEG] at hgt

/-- At `(t = 1, rule.la = 0)`, `OwnedBefore ... (blockOf 0 1) proc` and `IsM1Edge C r0` imply
`proc ⊆ {C.poly.v (deg3Idx C r0), C.poly.v (deg3Idx C (cycShift C r0 1))}`. -/
lemma m1_t1_la0_proc_subset {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (h1_le : 1 ≤ rule.nodes.length) (hla0 : rule.la = 0) (hm1_0 : IsM1Edge C r0)
    {proc : Finset Plane}
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la 1) proc) :
    proc ⊆ {C.poly.v (deg3Idx C r0), C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 1))} := by
  classical
  intro x hx
  have hb1 : blockOf rule.la 1 = 1 := by simp [blockOf, hla0]
  rw [hb1] at hown
  rcases hown x hx with hcur | ⟨i, hi1, hib, kL, hxL⟩
  · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
    have hsh1 := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) h1_le
    rw [hb1] at hsh1
    exact hcur.trans (congrArg C.poly.v hsh1)
  · have hi0 : i = 0 := by omega
    subst hi0
    have h0_lt : 0 < rule.nodes.length := by omega
    have hb0 : blockOf rule.la 0 = 0 := by simp [blockOf, hla0]
    have hsh0 : shiftVert C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length 0) =
        deg3Idx C r0 := by
      have h := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (Nat.zero_le _)
      simpa [hb0, cycShift_zero] using h
    have hstep0 : winOffExt C r0 rule.la rule.nodes.length 1 =
        winOffExt C r0 rule.la rule.nodes.length 0 + 1 := by
      have h := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h0_lt
      simpa [hb0, cycShift_zero, hm1_0.1] using h
    cases hk : kL with
    | p1 =>
      rw [hk] at hxL
      cases hxL
      rw [show winOffExt C r0 rule.la rule.nodes.length 1 - 1 =
          winOffExt C r0 rule.la rule.nodes.length 0 by omega, hsh0]
      exact Finset.mem_insert_self _ _
    | q0 =>
      rw [hk] at hxL
      cases hxL with
      | q0 _ htr =>
        have htr_in := ruleWindowGeom_tri_of_tL hg hib htr
        dsimp only at htr_in
        rw [show (0 + 1 : ℕ) = 1 from rfl, hstep0, ← shiftVert_next, C.poly.prev_next, hsh0] at htr_in
        exact False.elim (hm1_0.2 htr_in)
    | deep =>
      rw [hk] at hxL
      change LeftEndpoint C _ _ (winOffExt C r0 rule.la rule.nodes.length 1) _ .deep x at hxL
      rw [hstep0] at hxL
      cases hxL <;> omega

/-! ## Section 2: `CleanStrip` M1-Entry Runners Under `WinInv3V2` -/

/-- When `v10ColState C r 1 = .st2`, every element of `v10Upper C r 1` lies in
`entryPending C r ∪ insOpt (firstLeftSlot C r) ∅`. -/
private lemma v10Upper1_subset_pending_or_left {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (htwo : v10ColState C r 1 = .st2) :
    v10Upper C r 1 ⊆ entryPending C r ∪ insOpt (firstLeftSlot C r) ∅ := by
  classical
  have hc2 : (v10Upper C r 1).card = 2 := (v10ColState_st2_iff 1).mp htwo
  have hne : (v10Upper C r 1).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS le_rfl (by omega) hne
  have hL_eq : v10LeftPoint C r 1 = A.l := by simp [v10LeftPoint, hA]
  have hR_eq : v10RightPoint C r 1 = A.s := by simp [v10RightPoint, hA]
  have hfl : firstLeftSlot C r = some (v10LeftPoint C r 1) := by
    simp [firstLeftSlot, htwo, effectiveFirst, V10ColState.hasL]
  have hfr : v10RightSlot C r 1 = some (v10RightPoint C r 1) := by
    simp [v10RightSlot, htwo, V10ColState.hasR]
  have hLR_ne : A.l ≠ A.s :=
    (A.sl_ne hS (by omega) (by simpa only [v10Upper, Nat.sub_self] using le_of_eq hc2.symm)).symm
  have hpair : ({A.l, A.s} : Finset Plane) = v10Upper C r 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simpa only [v10Upper, Nat.sub_self] using A.hl
      · rw [Finset.mem_singleton] at hx'; subst hx'
        simpa only [v10Upper, Nat.sub_self] using A.hs
    · rw [hc2, Finset.card_pair hLR_ne]
  intro u hu
  rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact Finset.mem_union_right _ (mem_insOpt_mr.mpr (Or.inl (hfl.trans (congrArg some hL_eq))))
  · exact Finset.mem_union_left _ (hR_eq ▸ entryPending_right hS hend hfr)

private lemma leftEndpoint_p1_eq_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : ℕ} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .p1 x) : x = C.poly.v (shiftVert C i₀ (aHi - 1)) := by
  cases hx; rfl

private lemma leftEndpoint_q0_eq_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : ℕ} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .q0 x) :
    x = qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)) ∧
    (b.tL = true ∨ b.isAnc = true) := by
  cases hx with | q0 _ htr => exact ⟨rfl, htr⟩

private lemma fut_rightEndpoint_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    ∃ kR : EndKind, kR ≠ .q0 ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
        kR y := by
  have hb := blockOf_lt_length nodeGeom ht
  obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ 0).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases h1 : j = 1
    · subst h1
      refine ⟨.p1, (by intro h; cases h), ?_⟩
      show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hb)
    · exact ⟨.deep, (by intro h; cases h), interval_p_rightDeep hg ht hnm1 (by omega) hjE⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      show qInt (C.poly.v (intVert C _ j)) (C.poly.v (C.poly.next (intVert C _ j))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact ⟨.deep, (by intro h; cases h), interval_q_rightDeep hg ht hnm1 (by omega) hjE htri⟩

private lemma fut_mem_futureSel_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := fut_rightEndpoint_mr hg ht hnm1 hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt_length nodeGeom ht, kR, le_rfl, hR⟩

private lemma cleanWx_subset_futureSel_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : ℕ} (ht : t < rule.nodes.length) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  rw [hye]
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, next_block_p1 ht hnext⟩

private lemma qLeft_sep_right_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t ≤ rule.nodes.length) (ht_pos : 0 < t)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1)
    (hnt : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    {q : Plane} (hb2 : 1 < blockOf rule.la t)
    (hbl2 : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hxL : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl2) .q0 q)
    {j : ℕ} (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hbj : blockOf rule.la t ≤ j) {kR : EndKind} (hkR : kR ≠ .q0) {y : Plane}
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
  set blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  set i₀ := winBaseIdx C r0 rule.la
  set off := winOffExt C r0 rule.la rule.nodes.length
  set b := blockOf rule.la t
  set r := cycShift (numIntervals_pos C) r0 t
  set iCur := deg3Idx C r
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hxL_idx : LeftEndpoint C i₀ (off (b - 2)) (off (b - 2 + 1)) (blocks[b - 2]'hbl2) .q0 q := by
    rwa [show b - 2 + 1 = b - 1 by omega]
  obtain ⟨i', hi', kL', _, hib', hxL', hmax'⟩ :=
    leftEndpoint_max_rep hg (show b - 2 < b by omega) (by omega) hxL_idx
  have hi'_ne : i' ≠ b - 1 := by
    intro heq
    have hbm1_lt : b - 1 < blocks.length := by omega
    have hbm1_eq : blockOf rule.la (t - 1) = b - 1 := by
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
    have hstep1 : off b = off (b - 1) + 1 := by
      have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
      rwa [hbm1_eq, show b - 1 + 1 = b by omega, hl1] at h1
    have hxL'' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm1_lt) kL' q := by
      subst heq; rwa [show b - 1 + 1 = b by omega] at hxL'
    cases hk' : kL' with
    | p1 =>
      rw [hk'] at hxL''
      have heq1 := leftEndpoint_p1_eq_mr hxL''
      obtain ⟨heq2, _⟩ := leftEndpoint_q0_eq_mr hxL
      have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
        have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
      have hd1 := (qInt_dists (C.edge_dist_one (shiftVert C i₀ (off (b - 1) - 1)))).2
      rw [shiftVert_next, show off (b - 1) - 1 + 1 = off (b - 1) by omega, ← heq2] at hd1
      rw [show off b - 1 = off (b - 1) by omega] at heq1
      rw [heq1, dist_self] at hd1; norm_num at hd1
    | q0 =>
      rw [hk'] at hxL''
      obtain ⟨_, htr⟩ := leftEndpoint_q0_eq_mr hxL''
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

/-- **V2 Normalized M1 Clean-Run Entry (`v10_init_fromM1_win_v2`):**
Replaces `WinInv2` + `SoundPoolM1Out` + raw `hqb` in `v10_init_fromM1_win` with `WinInv3V2` +
`SoundJuncPoolV2` + `em = 2` `cornerUpperR_gen` reservation (`hsel_info`), handling BOTH
`Fm.qLeft = some m1ActualA` and `(t = 1, rule.la = 0, pid = 9)`. -/
theorem v10_init_fromM1_win_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fm : M1OutFrontier M} {pool : List DP14} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 pool))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (selected : Bool)
    (hsel_info : selected = true →
      em_in = 2 ∧ (poolGet pid_in).1 = .m1 pool ∧
      let rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      IsM1Edge C rM1 ∧ m1Delta C rM1 ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C rM1 \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (U : Finset Plane)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
    (hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u)) :
    let r := cycShift (numIntervals_pos C) r0 t
    let anchor := insert (ivQ C r 0) Fm.proc
    ∃ F1 : RunFrontier M,
      RunEntrySeparation C r anchor F1.charged ∧
      RunReady C r anchor F1.charged anchor 1 F1 ∧
      RunWinInv C r (intLen C r) 1 (cleanWx C nodeGeom r0 rule t) U anchor F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (poolInitRunFromM1 selected (effectiveFirst (v10ColState C r 1)).hasL
          (decide (v10ColState C r 1 = .st2)) (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) pool) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set D := intLen C r
  set Wx := cleanWx C nodeGeom r0 rule t
  set anchor := insert (ivQ C r 0) Fm.proc
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
  have hWx : RunWxSep C r D Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length :=
    OuterMidCorner.blockOf_lt_length nodeGeom ht
  have h0 : intVert C r 0 = deg3Idx C r := intVert_zero C r
  have htri0 : isTriEdge M.X C (intVert C r 0) := hS.htri 0 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (h0 ▸ htri0)
  have hnotL : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi :=
    fun _ h => nomatch h
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj (fun _ h => nomatch h)
  have hm := hinv.hinv.hm1 Fm rfl
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcovL hinvL.h2.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb
    (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
    hcovL hinvL.h2.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnotL
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hP1eq : ivP C r 1 = C.poly.v (C.poly.next (deg3Idx C r)) := by rw [← h0, next_intVert]
  have hQ0eq : ivQ C r 0 = qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) := by
    rw [← h0, next_intVert]
  have hQ0_fut : ivQ C r 0 ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨ivQ_mem_X C r htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0 (qInt (C.poly.v (intVert C r 0)) (C.poly.v (intVert C r 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; change _ + 1 ≤ _ + intLen C r; omega)
      (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
        1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact qLeft_sep_right_mr hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r D 0 ∪ U)
  have hcov0 : M1OutCov C Fm (intVert C r 0) := by rw [h0]; exact hcov.1
  obtain ⟨Fm', hF'p, hF'ch, hF'pc, hF'qL, _, hcov', hpool', hcompl'⟩ :=
    outer_complChargeM1Out C hcov0 hpool.toSoundPoolM1Out W
  have hW_notch : ∀ y ∈ W, y ∉ Fm.charged → y ∉ Fm'.charged := by
    intro y hyW hyc hy'
    rw [hF'ch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyW)))
  have hWx_notch : ∀ y ∈ Wx, y ∉ Fm'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
      (fun hc => Finset.disjoint_left.mp hdisj hc (cleanWx_subset_futureSel_mr ht hy))
  have hU_notch : ∀ u ∈ U, u ∉ Fm'.charged := fun u hu =>
    hW_notch u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) (hU_init.2.1 u hu)
  have hfut_notch : ∀ y ∈ runFutureSet C r D 0, y ∉ Fm'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
      (fun hc => Finset.disjoint_left.mp hdisj hc (fut_mem_futureSel_mr hg ht hnm1 hy))
  have hhp1 : ivP C r 1 ∉ Fm'.proc ∧ ivP C r 1 ∉ Fm'.charged ∧
      ∀ x ∈ Fm'.proc, dist x (ivP C r 1) = 1 → x = Fm'.pCur :=
    ⟨by rw [hF'p, hP1eq]; exact hpN.1, hfut_notch _ (ivP_mem_runFutureSet C r le_rfl (by omega)),
      by rw [hF'p, hF'pc, hP1eq, hcov.1.hpCur]; exact hpN.2.2⟩
  have hhq0 : ivQ C r 0 ∉ Fm'.proc ∧ ivQ C r 0 ∉ Fm'.charged ∧
      ∀ x ∈ Fm'.proc, dist x (ivQ C r 0) = 1 → x = Fm'.pCur ∨ Fm'.qLeft = some x := by
    refine ⟨by rw [hF'p, hQ0eq]; exact hqN.1,
      hW_notch _ (Finset.mem_insert_self _ _) (fun hc => Finset.disjoint_left.mp hdisj hc hQ0_fut),
      fun x hx hd => ?_⟩
    rw [hF'p] at hx; rw [hQ0eq] at hd
    rcases hqN.2.2 rfl x hx hd with h | ⟨Fm2, hEq, hx'⟩
    · left; rw [hF'pc, h, hcov.1.hpCur]
    · cases hEq; exact Or.inr (by rw [hF'qL]; exact hx')
  have hdeepP : ∀ j, 2 ≤ j → j ≤ D →
      ivP C r j ∉ Fm'.charged ∧ ∀ x ∈ Fm'.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j := by
    intro j hj hjD
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnotL (C.mem_X _)
      (interval_p_rightDeep hg ht hnm1 hj hjD)
    exact ⟨hfut_notch _ (ivP_mem_runFutureSet C r (by omega) hjD),
      fun x hx => by rw [hF'p] at hx; exact ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩
  have hdeepQ : ∀ j, 1 ≤ j → j < D →
      ivQ C r j ∉ Fm'.charged ∧ ∀ x ∈ Fm'.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j := by
    intro j hj hjD
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnotL (ivQ_mem_X C r (hS.htri j hjD))
      (interval_q_rightDeep hg ht hnm1 hj hjD (hS.htri j hjD))
    exact ⟨hfut_notch _ (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri j hjD)),
      fun x hx => by rw [hF'p] at hx; exact ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩
  have hdeepT : ∀ j, 1 ≤ j → j + 3 ≤ D → MergedAt C r j →
      ∀ x ∈ Fm.proc, dist x (mergedApex C r j) ≠ 1 ∧ x ≠ mergedApex C r j := by
    intro j hj hjD hmt
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnotL hmt.1
      (interval_tApex_rightDeep hg ht hnm1 hhasT hj (by change j + 2 ≤ intLen C r; omega) (hS.htri j (by omega))
        (hS.htri (j + 1) (by omega))
        (merged_hang_le ht (hS.hdeg (j + 1) (by omega) (by omega)) (hS.htri j (by omega))
          (hS.htri (j + 1) (by omega)) hmt.1 hmt.2))
    exact fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩
  have hqL : ∀ q, Fm'.qLeft = some q → q ≠ ivQ C r 0 ∧ dist (ivP C r 1) q ≠ 1 ∧
      ∀ j, 1 ≤ j → j < D → dist (ivQ C r j) q ≠ 1 := by
    intro q hq
    have hq0' : Fm.qLeft = some q := hF'qL ▸ hq
    refine ⟨by rw [hQ0eq]; exact hqN.2.1 (m1GeomLift Fm) rfl q hq0', ?_, ?_⟩
    · obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint_mr hg ht hnm1
        (ivP_mem_runFutureSet C r le_rfl (by change 1 ≤ intLen C r; omega))
      rw [dist_comm]; exact (hqsep q hq0' _ hb le_rfl kR hkR _ hR).2.1
    · intro j hj hjD
      obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint_mr hg ht hnm1
        (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri j hjD))
      rw [dist_comm]; exact (hqsep q hq0' _ hb le_rfl kR hkR _ hR).2.1
  have hqL_ne_p : ∀ q, Fm'.qLeft = some q → ∀ j, 2 ≤ j → j ≤ D → q ≠ ivP C r j := by
    intro q hq j hj hjD
    exact (hqsep q (hF'qL ▸ hq) _ hb le_rfl .deep (by decide) _ (interval_p_rightDeep hg ht hnm1 hj hjD)).2.2
  have hqL_ne_q : ∀ q, Fm'.qLeft = some q → ∀ j, 2 ≤ j → j < D → q ≠ ivQ C r j := by
    intro q hq j hj hjD
    exact (hqsep q (hF'qL ▸ hq) _ hb le_rfl .deep (by decide) _
      (interval_q_rightDeep hg ht hnm1 (by omega) (by change j < intLen C r; omega) (hS.htri j hjD))).2.2
  have hqL_not_Wx : ∀ q, Fm'.qLeft = some q → ∀ y ∈ Wx, q ≠ y := by
    intro q hq y hy
    obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    rw [hye]
    exact (hqsep q (hF'qL ▸ hq) _ hnext (by omega) .p1 (by decide) _
      (next_block_p1 ht hnext)).2.2
  obtain ⟨H0, hcontact⟩ := canonicalM1EntryPrefix_prepaid hS hend (by rw [← h0]; exact hcov')
    hhp1 hhq0 (hdeepP 2 le_rfl (by omega)).1 hdeepQ hqL
  let P := entryPending C r
  let Fp0 := prepayM1Frontier Fm' P
  have hsound0 : SoundPoolM1Out Fp0 pool := soundPoolM1Out_prepayFrontier P hpool' hcontact
  have hPX : P ⊆ M.X := fun u hu => let ⟨_, _, _, hU'⟩ := entryPending_upper u hu; apexUpper_mem_X hU'
  have hfresh : Disjoint P (insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc))) := by
    refine Finset.disjoint_left.mpr fun u hu hx => ?_
    obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper u hu
    simp only [Finset.mem_insert] at hx
    rcases hx with he | he | he | hx
    · exact upper_ne_p hS hj hjD (by omega) hU' he
    · exact upper_ne_q hS hj hjD (by omega) hU' he
    · exact upper_ne_q hS hj hjD (by omega) hU' he
    · rw [v10Upper_eq hj] at hU'
      exact (hdeepQ j hj (by omega)).2 u hx |>.1
        (by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU').1).2)
  -- Build `(Fp, H, pool_eff)` avoiding `m1ActualA` in `unitNbs (ivQ C r 0) ∩ Fp.charged` when `selected = true`:
  have hFp_ready :
      ∃ (Fp : M1OutFrontier M) (H : CanonicalM1EntryPrefix C r Fp) (pool_eff : List DP14),
        Fp.proc = Fm'.proc ∧ Fp.pCur = Fm'.pCur ∧
        insOpt Fp.qLeft Fp.charged = insOpt Fm'.qLeft Fp0.charged ∧
        P ⊆ Fp.preSet ∧
        SoundPoolM1Out Fp pool_eff ∧
        (∀ has_L1 st1_is_2 q_ext1 qb_ext,
          q_ext1 ≤ 2 → (qb_ext = 1 ∨ qb_ext = 2) →
          poolInitRunFromM1 selected has_L1 st1_is_2 q_ext1 qb_ext pool_eff =
            poolInitRunFromM1 selected has_L1 st1_is_2 q_ext1 qb_ext pool) ∧
        (selected = true →
          m1ActualA C (cycShift (numIntervals_pos C) r0 (t - 1)) ∉
            unitNbs M.X (ivQ C r 0) ∩ Fp.charged) := by
    by_cases hsel : selected = true
    · obtain ⟨hem2, hp_eq, hm1_prev, hdm_prev, _⟩ := hsel_info hsel
      set rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      set wA := m1ActualA C rM1
      have hr_next : cycNext (numIntervals_pos C) rM1 = r := by
        dsimp only [r, rM1]
        have ht_pos : 0 < t := hm.1
        rw [cycNext_eq_cycShift_one, cycShift_add, show (t - 1) + 1 = t by omega]
      rcases hinv.hm1_qLeft_em2 Fm rfl hem2 hm.1 with ⟨ht1, hla0, hpid9⟩ | hqL_wA
      · -- `(t = 1, rule.la = 0, pid_in = 9)`:
        by_cases hbad : wA ∈ unitNbs M.X (ivQ C r 0) ∩ Fp0.charged
        · obtain ⟨hwA_nb_q0, hwA_ch0⟩ := Finset.mem_inter.mp hbad
          have hwA_X : wA ∈ M.X := (Finset.mem_filter.mp hwA_nb_q0).1
          have hdwA_q0 : dist (ivQ C r 0) wA = 1 := (Finset.mem_filter.mp hwA_nb_q0).2
          have hwA_notP : wA ∉ P := (Finset.mem_sdiff.mp hwA_ch0).2
          have hp_d9 : pool = [d9_orig] := by
            rw [hpid9, poolGet_nine_eq] at hp_eq; cases hp_eq; rfl
          subst hp_d9
          have hrM1_eq : rM1 = r0 := by
            dsimp only [rM1]; rw [ht1]; exact cycShift_zero (numIntervals_pos C) r0
          have hm1_0 : IsM1Edge C r0 := hrM1_eq ▸ hm1_prev
          set pA := C.poly.v (deg3Idx C rM1)
          set pB := C.poly.v (deg3Idx C r)
          have hproc_sub : Fp0.proc ⊆ {pA, pB} := by
            show Fm'.proc ⊆ {pA, pB}
            rw [hF'p]
            have hown_Fm : OwnedBefore C (winBaseIdx C r0 rule.la)
                (winOffExt C r0 rule.la rule.nodes.length)
                (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la 1) Fm.proc :=
              ht1 ▸ hinv.hinv.hown
            have hsub0 := m1_t1_la0_proc_subset hg (by omega) hla0 hm1_0 hown_Fm
            have hr1_eq : cycShift (numIntervals_pos C) r0 1 = r := by dsimp only [r]; rw [ht1]
            rwa [hr1_eq, ← hrM1_eq] at hsub0
          have hdpAwA : dist pA wA = 1 :=
            (Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := rM1)).1).2
          have hdpBwA : dist pB wA ≠ 1 := by
            have := (m1_actual_geometry hm1_prev).2.2.2.1
            rwa [hr_next] at this
          have hdpApB : dist pA pB = 1 := by
            have h1 := C.edge_dist_one (deg3Idx C rM1)
            rwa [m1_next_index hm1_prev, hr_next] at h1
          have hwA_np : wA ∉ Fp0.proc := by
            intro hmem
            have h2 := hproc_sub hmem; rw [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with he | he
            · rw [he, dist_self] at hdpAwA; norm_num at hdpAwA
            · exact Fp0.hp_not_ch (by rw [show Fp0.pCur = pB from hF'pc.trans hcov.1.hpCur, ← he]; exact hwA_ch0)
          -- Is `pA ∈ Fp0.proc`? Check `d9_orig.get (.off true false false) = 15`:
          obtain ⟨d0, hd0_mem, hsd0⟩ := hsound0
          rw [List.mem_singleton] at hd0_mem; subst hd0_mem
          have hpA_mem : pA ∈ Fp0.proc := by
            obtain ⟨T, _, hTsub, _, _, hTne, hTxp, _, _, _, _, _⟩ := hsd0 (.off true false false) (by decide)
            obtain ⟨x0, hx0⟩ := hTne rfl
            have hx2 := hproc_sub (hTsub hx0)
            rw [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact hTsub hx0
            · exfalso
              have := ((show Fp0.pCur = pB from hF'pc.trans hcov.1.hpCur) ▸ hTxp).mp hx0
              simp [M1State.xp] at this
          let Fp1 := m1OutMoveToQLeft Fp0 wA hwA_X hwA_np
          have hsd1 : SoundM1Out Fp1 d9_qA :=
            soundM1Out_d9_to_qA hproc_sub hpA_mem (hF'pc.trans hcov.1.hpCur)
              hdpApB hdpBwA hwA_X hwA_np hdpAwA hwA_ch0 hsd0
          have hqL_none : Fm'.qLeft = none := by
            rw [hF'qL]
            by_contra hne
            obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
            have hb2 := (hm.2.2.2.2.1 q hq).1
            simp [blockOf, ht1, hla0] at hb2
          have hclean0 : CleanAt C r 0 := cleanAt_of_cleanStrip hS (by omega)
          have htri_r0 : isTriEdge M.X C (deg3Idx C r) := h0 ▸ htri0
          have hnot_q1 : dist (ivQ C r 1) wA ≠ 1 := by
            have := m1ActualA_not_next_ivQ1 hm1_prev hdm_prev (hr_next.symm ▸ htri_r0)
              (hr_next.symm ▸ hclean0) (hr_next.symm ▸ hdwA_q0)
            rwa [hr_next] at this
          have hnot_p1 : dist (ivP C r 1) wA ≠ 1 := by
            have := m1ActualA_not_next_ivP1 hm1_prev (hr_next.symm ▸ htri_r0) (hr_next.symm ▸ hdwA_q0)
            rwa [hr_next] at this
          have hwA_ne_q0 : wA ≠ ivQ C r 0 := fun he => by
            rw [he, dist_self] at hdwA_q0; norm_num at hdwA_q0
          have H1 : CanonicalM1EntryPrefix C r Fp1 :=
            { hp := H0.hp
              hp1 := ⟨H0.hp1.1, fun h => H0.hp1.2.1 (Finset.mem_erase.mp h).2, H0.hp1.2.2⟩
              hq0 := ⟨H0.hq0.1, fun h => H0.hq0.2.1 (Finset.mem_erase.mp h).2,
                fun x hx hd => by
                  rcases H0.hq0.2.2 x hx hd with hcur | hq'
                  · exact Or.inl hcur
                  · change Fm'.qLeft = some x at hq'; rw [hqL_none] at hq'; cases hq'⟩
              hq1 := ⟨fun h => H0.hq1.1 (Finset.mem_erase.mp h).2, H0.hq1.2⟩
              hp2 := fun h => H0.hp2 (Finset.mem_erase.mp h).2
              hq2 := fun h => H0.hq2 (Finset.mem_erase.mp h).2
              hright := fun u hu h => H0.hright u hu (Finset.mem_erase.mp h).2
              hqLeft := fun q hq => by
                change some wA = some q at hq; cases hq
                exact ⟨hwA_ne_q0, hnot_p1, hnot_q1⟩
              hleft := fun u hu x hx hd => by
                have hu0 := H0.hleft u hu x hx hd
                refine Finset.mem_erase.mpr ⟨?_, hu0⟩
                intro he
                have hUu := firstLeftSlot_mem hS hend hu
                rw [v10Upper_eq le_rfl] at hUu
                exact hnot_q1 (he ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUu).1).2) }
          refine ⟨Fp1, H1, [d9_qA], rfl, rfl, ?_, ?_, ⟨d9_qA, List.mem_singleton_self _, hsd1⟩,
            fun has_L1 st1_is_2 q_ext1 qb_ext hq1 hqb => by
              rw [hsel]; exact poolInitRunFromM1_d9_qA_eq has_L1 st1_is_2 q_ext1 qb_ext hq1 hqb,
            fun _ h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl⟩
          · dsimp only [Fp1, m1OutMoveToQLeft]
            rw [hqL_none]
            change insert wA (Fp0.charged.erase wA) = Fp0.charged
            exact Finset.insert_erase hwA_ch0
          · intro u hu
            exact Finset.mem_erase.mpr ⟨fun he => hwA_notP (he ▸ hu), Finset.mem_union_right _ hu⟩
        · exact ⟨Fp0, H0, pool, rfl, rfl, rfl, Finset.subset_union_right, hsound0,
            fun _ _ _ _ _ _ => rfl, fun _ => hbad⟩
      · -- `Fm.qLeft = some wA`: then `Fm'.qLeft = some wA`, so `wA ∉ Fm'.charged ⊇ Fp0.charged`!
        have hwA_not_ch : wA ∉ Fp0.charged := fun h =>
          (Fm'.hq_sub wA (hF'qL.trans hqL_wA)).2.1 (Finset.mem_sdiff.mp h).1
        exact ⟨Fp0, H0, pool, rfl, rfl, rfl, Finset.subset_union_right, hsound0,
          fun _ _ _ _ _ _ => rfl, fun _ h => hwA_not_ch (Finset.mem_inter.mp h).2⟩
    · exact ⟨Fp0, H0, pool, rfl, rfl, rfl, Finset.subset_union_right, hsound0,
        fun _ _ _ _ _ _ => rfl, fun h => absurd h hsel⟩
  obtain ⟨Fp, H, pool_eff, hFp_proc, hFp_pCur, hFp_ins, hP_sub_pre, hsound, hpool_eq_eff, hwA_out⟩ := hFp_ready
  have hactive : ∀ u ∈ P, dist Fp.pCur u ≠ 1 := by
    intro u hu
    obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper u hu
    rw [H.hp]; exact (upper_far_p_left hS hj hjD (by omega) hU').2.1
  have hfreshFp : Disjoint P (insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc))) := by
    rwa [hFp_proc]
  have hq1_le : (effectiveFirst (v10ColState C r 1)).qExt ≤ 2 := by
    cases v10ColState C r 1 <;> decide
  -- Post-step invariants for `canonicalM1InitStep` on `H` (identical `nextFrontier` to `H0`!):
  have hpost : ∀ {isTwo : Bool} {qb : ℕ}
      (hqb' : selected = true → (unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ qb)
      (hct' : ∀ u, firstLeftSlot C r = some u → dist (ivQ C r 0) u = 1 → isTwo = true),
      let S := canonicalM1InitStep hS hend H selected isTwo qb hqb' hct'
      RunEntrySeparation C r anchor S.nextFrontier.charged ∧
      RunReady C r anchor S.nextFrontier.charged anchor 1 S.nextFrontier ∧
      RunWinInv C r D 1 Wx U anchor S.nextFrontier ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) S.nextFrontier.proc := by
    intro isTwo qb hqb' hct'
    let S := canonicalM1InitStep hS hend H selected isTwo qb hqb' hct'
    have hch_orig : ∀ u ∈ S.nextFrontier.charged,
        u = ivQ C r 0 ∨ u = ivP C r 0 ∨ Fm'.qLeft = some u ∨ (u ∈ Fm'.charged ∧ u ∉ P) := by
      intro u hu
      have h1 := (Finset.mem_sdiff.mp hu).1
      change u ∈ insert (ivQ C r 0) (insert Fp.pCur (insOpt Fp.qLeft Fp.charged)) at h1
      rw [hFp_pCur, hFp_ins] at h1
      simp only [Finset.mem_insert, mem_insOpt_mr] at h1
      rcases h1 with rfl | rfl | hq' | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl H0.hp)
      · exact Or.inr (Or.inr (Or.inl hq'))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hc)))
    have hpend_not_ch : ∀ u ∈ P, u ∉ S.nextFrontier.charged := by
      intro u hu hc
      obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper u hu
      rcases hch_orig u hc with he | he | hq' | ⟨_, hnp⟩
      · exact upper_ne_q hS hj hjD (by omega) hU' he
      · exact upper_ne_p hS hj hjD (by omega) hU' he
      · exact (hqL u hq').2.2 j hj (by omega) (by
          rw [v10Upper_eq hj] at hU'; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU').1).2)
      · exact hnp hu
    have hEsep : RunEntrySeparation C r anchor S.nextFrontier.charged := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj hjD
        have hdp := hdeepP j hj hjD
        refine ⟨?_, ?_, ?_⟩
        · intro ha; rcases Finset.mem_insert.mp ha with he | hx
          · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
          · exact (hdp.2 _ (hF'p ▸ hx)).2 rfl
        · intro hc; rcases hch_orig _ hc with he | he | hq' | ⟨hc', _⟩
          · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
          · exact (interval_p_p_dist_gt_one C r (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
          · exact hqL_ne_p _ hq' j hj hjD rfl
          · exact hdp.1 hc'
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.1
          · exact (hdp.2 x (hF'p ▸ hx)).1
      · intro j hj hjD
        have hdq := hdeepQ j (by omega) hjD
        refine ⟨?_, ?_, ?_⟩
        · intro ha; rcases Finset.mem_insert.mp ha with he | hx
          · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
          · exact (hdq.2 _ (hF'p ▸ hx)).2 rfl
        · intro hc; rcases hch_orig _ hc with he | he | hq' | ⟨hc', _⟩
          · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
          · exact (interval_p_q_dist_gt_one_right C r hS.hT (by omega : 0 + 1 ≤ j) hjD).2.2 he.symm
          · exact hqL_ne_q _ hq' j hj hjD rfl
          · exact hdq.1 hc'
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.1
          · exact (hdq.2 x (hF'p ▸ hx)).1
      · intro j hj hjD hmt
        have hdt := hdeepT j hj hjD hmt
        refine ⟨?_, hpend_not_ch _ (mergedApex_mem_entryPending hS hj hjD hmt), ?_⟩
        · intro ha; rcases Finset.mem_insert.mp ha with he | hx
          · exact (q_far_merged hS (by omega : 0 + 1 ≤ j) (by omega) hmt).2 he.symm
          · exact (hdt _ hx).2 rfl
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (q_far_merged hS (by omega : 0 + 1 ≤ j) (by omega) hmt).1
          · exact (hdt x hx).1
      · intro u hu
        refine ⟨?_, hpend_not_ch u hu⟩
        intro ha
        exact Finset.disjoint_left.mp hfresh hu (by
          rcases Finset.mem_insert.mp ha with rfl | hx
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF'p ▸ hx))))
    have hready : RunReady C r anchor S.nextFrontier.charged anchor 1 S.nextFrontier :=
      RunReady.initial (by
        show insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) = _
        rw [hFp_proc, hF'p]) rfl rfl rfl rfl rfl rfl
    have hfl1_not_q0 : firstLeftSlot C r ≠ some (ivQ C r 0) := fun h =>
      upper_ne_q hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend h) rfl
    have hfl1_not_p0 : firstLeftSlot C r ≠ some (ivP C r 0) := fun h =>
      upper_ne_p hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend h) rfl
    have hq0_ch1 : ivQ C r 0 ∈ S.nextFrontier.charged :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h =>
        (mem_insOpt_mr.mp h).elim hfl1_not_q0 (Finset.notMem_empty _)⟩
    have hp0_ch1 : ivP C r 0 ∈ S.nextFrontier.charged :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (by rw [H.hp]; exact Finset.mem_insert_self _ _),
        fun h => (mem_insOpt_mr.mp h).elim hfl1_not_p0 (Finset.notMem_empty _)⟩
    obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) (by rw [h0]; exact deg3Idx_deg C r) htri0
    have hnb0 : unitNbs M.X (ivP C r 0) = {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
      have h := hnb0'; rw [next_intVert] at h; exact h
    have hK_to_S : ∀ v, v ∈ insert Fm'.pCur (insOpt Fm'.qLeft Fm'.charged) ∪ unitNbs M.X Fm'.pCur →
        v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ P := by
      intro v hv
      by_cases hvP : v ∈ P
      · exact Finset.mem_union_right _ hvP
      · by_cases hvL : firstLeftSlot C r = some v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_deferred_mr.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
        · rcases Finset.mem_union.mp hv with hk | hnb
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h =>
              (mem_insOpt_mr.mp h).elim hvL (Finset.notMem_empty _)⟩))
            show v ∈ insert (ivQ C r 0) (insert Fp.pCur (insOpt Fp.qLeft Fp.charged))
            rw [hFp_pCur, hFp_ins]
            rcases Finset.mem_insert.mp hk with rfl | hk1
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases mem_insOpt_mr.mp hk1 with hq' | hc
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inl hq')))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvP⟩))))
          · rw [hcov'.hpCur, hnb0] at hnb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
            rcases hnb with rfl | rfl | rfl
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h =>
                (mem_insOpt_mr.mp h).elim hvL (Finset.notMem_empty _)⟩))
              show _ ∈ insert (ivQ C r 0) (insert Fp.pCur (insOpt Fp.qLeft Fp.charged))
              rw [hFp_pCur, hFp_ins]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (mem_insOpt_mr.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hcov'.hpPrev_ch, hvP⟩))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl rfl)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
    have hwin : RunWinInv C r D 1 Wx U anchor S.nextFrontier := by
      refine ⟨le_rfl, by omega, le_rfl, ?_, ?_, hq0_ch1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [prev_intVert_succ, ← hcov'.hpCur]
          show Fm'.pCur ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc))
          rw [hFp_proc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem Fm'.hp_mem))
        · rw [prev_intVert_succ]; exact hp0_ch1
        · intro x hx hna v hv
          change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) at hx
          rw [hFp_proc] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact absurd (Or.inl rfl) hna
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact absurd (Or.inr (Or.inl rfl)) hna
            · rcases Finset.mem_insert.mp hx2 with rfl | hxF'
              · have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
                have hdv : dist (ivQ C r 0) v = 1 := (Finset.mem_filter.mp hv).2
                by_cases hvP' : v ∈ Fm'.proc
                · rcases hhq0.2.2 v hvP' (by rw [dist_comm]; exact hdv) with rfl | hq'
                  · exact hK_to_S _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
                  · exact hK_to_S _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inl hq'))))
                · by_cases hvW0 : v ∈ W
                  · rcases Finset.mem_insert.mp hvW0 with rfl | hvW1
                    · rw [dist_self] at hdv; norm_num at hdv
                    · rcases Finset.mem_union.mp hvW1 with hvW2 | hvU
                      · rcases Finset.mem_union.mp hvW2 with hvWx | hvF0
                        · exact False.elim ((hWx.hq v hvWx 0 (by omega)).1 hdv)
                        · rcases ((mem_runFutureSet_iff C r D 0).mp hvF0).2 with ⟨k, _, hk2, rfl⟩ | ⟨k, _, hk2, rfl⟩
                          · by_cases hk : k = 1
                            · subst hk; exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl rfl)))
                            · exact False.elim ((interval_p_q_dist_gt_one_left C r hS.hT (j₁ := 0) (j₂ := k) (by omega) hk2).2.1 hdv)
                          · by_cases hk : k = 1
                            · subst hk; exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl rfl))))
                            · exact False.elim ((interval_q_q_dist_gt_one C r hS.hT (j₁ := 0) (j₂ := k) (by omega) (by omega)).2.1 hdv)
                      · exact False.elim (hU.hq_adj v hvU 0 (by omega) hdv)
                  · exact hK_to_S v (hcompl' v hvX hvW0 hvP')
              · by_cases hxp : x = Fm'.pCur
                · exact hK_to_S v (Finset.mem_union_right _ (hxp ▸ hv))
                · exact hK_to_S v (hcov'.hcov_inner x hxF' hxp hv)
      · intro v hvX hvW hvP
        have hnotWx : v ∉ Wx := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hnotF1 : v ∉ runFutureSet C r D 1 := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        have hnotU : v ∉ U := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hnotE : v ∉ P := fun h => hvW (Finset.mem_union_right _ h)
        have hvq0 : v ≠ ivQ C r 0 := fun h => hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _)))
        have hnotF0 : v ∉ runFutureSet C r D 0 := by
          intro hF0
          rcases ((mem_runFutureSet_iff C r D 0).mp hF0).2 with ⟨k, _, hk2, rfl⟩ | ⟨k, _, hk2, rfl⟩
          · by_cases hk : k = 1
            · subst hk; exact hvP (Finset.mem_insert_self _ _)
            · exact hnotF1 (ivP_mem_runFutureSet C r (by omega) hk2)
          · by_cases hk : k = 1
            · subst hk; exact hvP (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hnotF1 (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri k (by omega)))
        have hnotW0 : v ∉ W := by simp [W, hvq0, hnotWx, hnotF0, hnotU]
        have hnotP' : v ∉ Fm'.proc := fun h =>
          hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hFp_proc ▸ h))))
        rcases Finset.mem_union.mp (hK_to_S v (hcompl' v hvX hnotW0 hnotP')) with hcd | hp'
        · exact hcd
        · exact absurd hp' hnotE
      · refine ⟨?_, ?_⟩
        · intro ha; rcases Finset.mem_insert.mp ha with he | hx
          · have hfr := (deg4_tri_tri_unitNbs C (intVert C r 1) (hS.hdeg 1 le_rfl (by omega))
              (by rw [prev_intVert_succ]; exact htri0) (hS.htri 1 (by omega))).1
            rw [prev_intVert_succ, next_intVert] at hfr; exact hfr he.symm
          · exact (hdeepQ 1 le_rfl (by omega)).2 _ (hF'p ▸ hx) |>.2 rfl
        · intro x hx hd
          rcases Finset.mem_insert.mp hx with rfl | hx
          · rfl
          · exact False.elim ((hdeepQ 1 le_rfl (by omega)).2 x (hF'p ▸ hx) |>.1 hd)
      · intro y hy hc
        rcases hch_orig y hc with he | he | hq' | ⟨hc', _⟩
        · exact (hWx.hq y hy 0 (by omega)).2 he.symm
        · exact hWx.hp y hy 0 (by omega) he.symm
        · exact hqL_not_Wx y hq' y hy rfl
        · exact hWx_notch y hy hc'
      · refine Finset.disjoint_left.mpr fun x hx hxU => ?_
        change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) at hx
        rw [hFp_proc] at hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | rfl | hxF'
        · exact hU.hp _ hxU 1 (by omega) rfl
        · exact hU.hq _ hxU 1 (by omega) rfl
        · exact hU.hq _ hxU 0 (by omega) rfl
        · exact Finset.disjoint_left.mp hU_init.1 (hF'p ▸ hxF') hxU
      · intro u hu hc
        rcases hch_orig u hc with he | he | hq' | ⟨hc', _⟩
        · exact hU.hq u hu 0 (by omega) he.symm
        · exact hU.hp u hu 0 (by omega) he.symm
        · exact hU_init.2.2 u hu (hF'qL ▸ hq')
        · exact hU_notch u hu hc'
      · refine Finset.disjoint_left.mpr fun u hu hd => ?_
        rcases mem_deferred_mr.mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
        · exact hU.hp _ hu 1 (by omega) rfl
        · exact hU.hq _ hu 1 (by omega) rfl
        · cases ht0
        · cases hs0
        · exact hU.hupper u hu 1 le_rfl hend (firstLeftSlot_mem hS hend hr0)
        · cases hrn0
      · intro x hx hna hxa
        change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) at hx
        rw [hFp_proc] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · exact absurd (by simpa [anchor, hF'p] using hx2) hxa
      · intro u hu hnot
        exact Finset.mem_union_right _ (mem_insOpt_mr.mpr (Or.inl (entryPending_diff_pendingFrom_init hS hend hu hnot)))
    have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) S.nextFrontier.proc := by
      have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
          (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc :=
        ownedBefore_step_of_mem C hb hinv.hinv.hown (fun _ => ⟨.deep, by
          rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← h0]
          exact interval_p_leftDeep hg ht hnm1 (by change 0 + 2 ≤ intLen C r; omega)⟩)
      change OwnedBefore C _ _ _ _ (insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)))
      rw [hFp_proc, hF'p]
      exact ownedBefore_insert C
        (ownedBefore_insert C
          (ownedBefore_insert C hown' (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
            interval_q_leftDeep hg ht hnm1 (by change 0 + 2 ≤ intLen C r; omega) htri0⟩))
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
            interval_q_leftDeep hg ht hnm1 (by change 1 + 2 ≤ intLen C r; omega) (hS.htri 1 (by omega))⟩))
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
          interval_p_leftDeep hg ht hnm1 (by change 1 + 2 ≤ intLen C r; omega)⟩)
    exact ⟨hEsep, hready, hwin, hown1⟩
  have hlift_pool : ∀ {F1 : RunFrontier M} {Q : List DP10},
      PrefixPrepay.SoundPool10Pre F1 Fp.proc P Q →
      AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (pendingFrom C r 1) Q := by
    intro F1 Q ⟨d, hd, hs⟩
    refine AnchoredPrepay.SoundPool10Pre.of_initial (pendingFrom_subset 1) ⟨d, hd, ?_⟩
    intro kv hkv hgt
    obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hpaid, hsc⟩ := hs kv hkv hgt
    refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, hsc⟩
    intro x hx hxA u hu hdxu
    rcases Finset.mem_insert.mp hxA with rfl | hxF
    · exact False.elim (entryPending_not_adj_q0 hS hend hu hdxu)
    · exact hpaid x hx (hFp_proc ▸ hF'p ▸ hxF) u hu hdxu
  -- Subset into `cornerUpperR_gen` when `selected = true`:
  have hsub_corner : selected = true →
      unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt (firstLeftSlot C r) ∅) ⊆
        cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
    intro hsel v hv
    obtain ⟨_, _, hm1_prev, _, _⟩ := hsel_info hsel
    have hr_next : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t - 1)) = r := by
      dsimp only [r]
      have ht_pos : 0 < t := hm.1
      rw [cycNext_eq_cycShift_one, cycShift_add, show (t - 1) + 1 = t by omega]
    have hv_base := m1_first_boundary_charged_subset H hv
    have hv_ne_wA : v ≠ m1ActualA C (cycShift (numIntervals_pos C) r0 (t - 1)) := fun he =>
      hwA_out hsel (he ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1⟩)
    unfold cornerUpperR_gen
    refine Finset.mem_erase.mpr ⟨hv_ne_wA, ?_⟩
    rw [m1_apexUpper0_eq hm1_prev, hr_next]
    exact hv_base
  by_cases htwo : v10ColState C r 1 = .st2
  · have hb' : selected = true →
        (unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 1 := by
      intro hsel
      obtain ⟨_, _, _, _, sOpt, hsOpt_mem, hsOpt_card⟩ := hsel_info hsel
      refine (Finset.card_le_card ?_).trans hsOpt_card
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨hsub_corner hsel hv, ?_⟩
      cases hs : sOpt with
      | none => exact Finset.notMem_empty _
      | some s =>
        rw [Finset.mem_singleton]
        intro he; subst he
        have hsU := v10Upper1_subset_pending_or_left hS hend htwo (hsOpt_mem v hs)
        rcases Finset.mem_union.mp hsU with hvP | hvL
        · have hvCh : v ∈ Fp.charged := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
          have hvIns : v ∈ insOpt Fm'.qLeft Fp0.charged := by
            rw [← hFp_ins]; exact mem_insOpt_mr.mpr (Or.inr hvCh)
          rcases mem_insOpt_mr.mp hvIns with hq' | hc0
          · obtain ⟨j, hj, _, hUj⟩ := entryPending_upper v hvP
            rw [v10Upper_eq hj] at hUj
            exact (hqL v hq').2.2 j hj (by omega) (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUj).1).2
          · exact (Finset.mem_sdiff.mp hc0).2 hvP
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 hvL
    let S := canonicalM1InitStep hS hend H selected true 1 hb' (fun _ _ _ => rfl)
    obtain ⟨hE, hR, hW, hO⟩ := hpost hb' (fun _ _ _ => rfl)
    refine ⟨S.nextFrontier, hE, hR, hW, hO, ?_⟩
    rw [show decide (v10ColState C r 1 = .st2) = true by simp [htwo],
      show (if v10ColState C r 1 = .st2 then 1 else 2) = 1 by simp [htwo],
      ← hpool_eq_eff _ _ _ _ hq1_le (Or.inl rfl)]
    apply hlift_pool
    apply soundPool_paretoMap (leB := DP10.leBool)
      (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
    intro d hd
    exact init_pre_from_m1 S hd Finset.Subset.rfl hP_sub_pre hPX hactive hfreshFp
  · by_cases hc : ∃ u, firstLeftSlot C r = some u ∧ dist (ivQ C r 0) u = 1
    · obtain ⟨u, hu, hdu⟩ := hc
      have hb' : selected = true →
          (unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 1 := by
        intro hsel
        obtain ⟨_, _, hm1_prev, hdm_prev, sOpt, _, hsOpt_card⟩ := hsel_info hsel
        set rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
        have hr_next : cycNext (numIntervals_pos C) rM1 = r := by
          dsimp only [r, rM1]
          have ht_pos : 0 < t := hm.1
          rw [cycNext_eq_cycShift_one, cycShift_add, show (t - 1) + 1 = t by omega]
        have hc_le2 : (cornerUpperR_gen C rM1).card ≤ 2 :=
          card_le_two_of_sdiff_opt_le_one hsOpt_card
        have hUu := firstLeftSlot_mem hS hend hu
        have hu_ne_wA : u ≠ m1ActualA C rM1 := fun he => by
          have hclean0 : CleanAt C r 0 := cleanAt_of_cleanStrip hS (by omega)
          have htri_r0 : isTriEdge M.X C (deg3Idx C r) := h0 ▸ htri0
          have hnot_q1 := m1ActualA_not_next_ivQ1 hm1_prev hdm_prev (hr_next.symm ▸ htri_r0)
            (hr_next.symm ▸ hclean0) (hr_next.symm ▸ (he ▸ hdu))
          rw [hr_next] at hnot_q1
          rw [v10Upper_eq le_rfl] at hUu
          exact hnot_q1 (he ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUu).1).2)
        have hu_in_c : u ∈ cornerUpperR_gen C rM1 := by
          unfold cornerUpperR_gen
          refine Finset.mem_erase.mpr ⟨hu_ne_wA, ?_⟩
          rw [m1_apexUpper0_eq hm1_prev, hr_next]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨apexUpper_mem_X hUu, hdu⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (he | he | he)
          · exact upper_ne_p hS le_rfl hend (by omega) hUu he
          · exact upper_ne_p hS le_rfl hend (by omega) hUu he
          · exact (upper_ne_parents le_rfl hUu).1 he
        have hsub_er : unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt (firstLeftSlot C r) ∅) ⊆
            (cornerUpperR_gen C rM1).erase u := by
          intro v hv
          refine Finset.mem_erase.mpr ⟨?_, hsub_corner hsel hv⟩
          intro he
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_mr.mpr (Or.inl (he ▸ hu)))
        have h1 := Finset.card_le_card hsub_er
        have h2 := Finset.card_erase_add_one hu_in_c
        omega
      let S := canonicalM1InitStep hS hend H selected true 1 hb' (fun _ _ _ => rfl)
      obtain ⟨hE, hR, hW, hO⟩ := hpost hb' (fun _ _ _ => rfl)
      refine ⟨S.nextFrontier, hE, hR, hW, hO, ?_⟩
      rw [show decide (v10ColState C r 1 = .st2) = false by simp [htwo],
        show (if v10ColState C r 1 = .st2 then 1 else 2) = 2 by simp [htwo],
        ← hpool_eq_eff _ _ _ _ hq1_le (Or.inr rfl)]
      apply hlift_pool
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_m1_paid_left S hd Finset.Subset.rfl hP_sub_pre hPX hactive hfreshFp
    · have hb' : selected = true →
          (unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 2 := by
        intro hsel
        obtain ⟨_, _, _, _, _, _, hsOpt_card⟩ := hsel_info hsel
        exact (Finset.card_le_card (hsub_corner hsel)).trans (card_le_two_of_sdiff_opt_le_one hsOpt_card)
      let S := canonicalM1InitStep hS hend H selected false 2 hb' (fun u hu hd => False.elim (hc ⟨u, hu, hd⟩))
      obtain ⟨hE, hR, hW, hO⟩ := hpost hb' (fun u hu hd => False.elim (hc ⟨u, hu, hd⟩))
      refine ⟨S.nextFrontier, hE, hR, hW, hO, ?_⟩
      rw [show decide (v10ColState C r 1 = .st2) = false by simp [htwo],
        show (if v10ColState C r 1 = .st2 then 1 else 2) = 2 by simp [htwo],
        ← hpool_eq_eff _ _ _ _ hq1_le (Or.inr rfl)]
      apply hlift_pool
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_m1 S hd Finset.Subset.rfl hP_sub_pre hPX hactive hfreshFp

private def shiftXqVal_mr (k : State10) (v : Int) : Int :=
  v + if k.xq then W_N else 0

private def ShiftBound_mr (d1 d0 : DP10) : Prop :=
  ∀ k w, (k, w) ∈ d1 → NEG < w → ∃ v0, (k, v0) ∈ d0 ∧ w ≤ shiftXqVal_mr k v0

private lemma shiftXqVal_mr_le (k : State10) (v : Int) : shiftXqVal_mr k v ≤ v := by
  unfold shiftXqVal_mr
  cases k.xq with
  | false => simp
  | true => simp

private lemma shiftXqVal_mr_mono (k : State10) {a b : Int} (h : a ≤ b) :
    shiftXqVal_mr k a ≤ shiftXqVal_mr k b := by
  unfold shiftXqVal_mr; cases k.xq <;> simp <;> omega

private lemma mem_insertMax_ge_mr (k : State10) (v : Int) (d : DP10) (hv : NEG < v) :
    ∃ v', (k, v') ∈ DP10.insertMax k v d ∧ v ≤ v' := by
  induction d with
  | nil =>
    simp only [DP10.insertMax, show ¬ (v ≤ NEG) by omega, ↓reduceIte]
    exact ⟨v, List.mem_singleton_self _, le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [DP10.insertMax]
    by_cases he : (k == k') = true
    · have hk : k = k' := eq_of_beq he
      subst hk; simp only [he, ↓reduceIte]
      exact ⟨max v v', List.mem_cons_self .., le_max_left _ _⟩
    · have hf : (k == k') = false := Bool.eq_false_iff.mpr he
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hw, hle⟩ := ih
      exact ⟨w, List.mem_cons_of_mem _ hw, hle⟩

private lemma mem_insertMax_old_mr (k : State10) (v : Int) (d : DP10) {k' : State10} {w : Int}
    (hw : (k', w) ∈ d) : ∃ w', (k', w') ∈ DP10.insertMax k v d ∧ w ≤ w' := by
  induction d with
  | nil => cases hw
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [DP10.insertMax]
    rcases List.mem_cons.mp hw with heq | htl
    · cases heq
      by_cases he : (k == k') = true
      · simp only [he, ↓reduceIte]
        exact ⟨max v w, List.mem_cons_self .., le_max_right _ _⟩
      · have hf : (k == k') = false := Bool.eq_false_iff.mpr he
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨w, List.mem_cons_self .., le_refl _⟩
    · by_cases he : (k == k0) = true
      · simp only [he, ↓reduceIte]
        exact ⟨w, List.mem_cons_of_mem _ htl, le_refl _⟩
      · have hf : (k == k0) = false := Bool.eq_false_iff.mpr he
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨w', hw', hle⟩ := ih htl
        exact ⟨w', List.mem_cons_of_mem _ hw', hle⟩

private lemma mem_insertMax_cases_mr (k : State10) (v : Int) (d : DP10) {k' : State10} {w : Int}
    (hw : (k', w) ∈ DP10.insertMax k v d) :
    (k' = k ∧ w = v) ∨ (k', w) ∈ d ∨ (∃ w0, (k', w0) ∈ d ∧ k' = k ∧ w = max v w0) := by
  induction d with
  | nil =>
    simp only [DP10.insertMax] at hw
    split_ifs at hw with hle
    · cases hw
    · rcases List.mem_singleton.mp hw with heq
      cases heq; exact Or.inl ⟨rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [DP10.insertMax] at hw
    by_cases he : (k == k0) = true
    · have hk : k = k0 := eq_of_beq he
      subst hk; simp only [he, ↓reduceIte] at hw
      rcases List.mem_cons.mp hw with heq | htl
      · cases heq; exact Or.inr (Or.inr ⟨v0, List.mem_cons_self .., rfl, rfl⟩)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ htl))
    · have hf : (k == k0) = false := Bool.eq_false_iff.mpr he
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hw
      rcases List.mem_cons.mp hw with heq | htl
      · cases heq; exact Or.inr (Or.inl (List.mem_cons_self ..))
      · rcases ih htl with h1 | h2 | ⟨w0, hw0, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
        · exact Or.inr (Or.inr ⟨w0, List.mem_cons_of_mem _ hw0, h3, h4⟩)

private lemma shiftBound_insertMax_mr (k : State10) (v : Int) {acc1 acc0 : DP10}
    (h : ShiftBound_mr acc1 acc0) :
    ShiftBound_mr (DP10.insertMax k (shiftXqVal_mr k v) acc1) (DP10.insertMax k v acc0) := by
  intro k' w hmem hgt
  rcases mem_insertMax_cases_mr k (shiftXqVal_mr k v) acc1 hmem with ⟨rfl, rfl⟩ | hold | ⟨w0, hw0, rfl, rfl⟩
  · have hv : NEG < v := lt_of_lt_of_le hgt (shiftXqVal_mr_le k' v)
    obtain ⟨v', hv', hle⟩ := mem_insertMax_ge_mr k' v acc0 hv
    exact ⟨v', hv', shiftXqVal_mr_mono k' hle⟩
  · obtain ⟨v0, hv0, hle⟩ := h k' w hold hgt
    obtain ⟨v', hv', hle'⟩ := mem_insertMax_old_mr k v acc0 hv0
    exact ⟨v', hv', hle.trans (shiftXqVal_mr_mono k' hle')⟩
  · by_cases hmx : shiftXqVal_mr k' v ≥ w0
    · rw [max_eq_left hmx] at hgt ⊢
      have hv : NEG < v := lt_of_lt_of_le hgt (shiftXqVal_mr_le k' v)
      obtain ⟨v', hv', hle⟩ := mem_insertMax_ge_mr k' v acc0 hv
      exact ⟨v', hv', shiftXqVal_mr_mono k' hle⟩
    · rw [max_eq_right (le_of_not_ge hmx)] at hgt ⊢
      obtain ⟨v0, hv0, hle⟩ := h k' w0 hw0 hgt
      obtain ⟨v', hv', hle'⟩ := mem_insertMax_old_mr k' v acc0 hv0
      exact ⟨v', hv', hle.trans (shiftXqVal_mr_mono k' hle')⟩

private lemma initRunFromM1Entry_qExt1_mr (sel hL st2 : Bool) (qb : ℕ) (s : M1State) (sc0 : Int)
    (ch : Option (Bool × Bool)) :
    initRunFromM1Entry sel hL st2 1 qb s sc0 ch =
      (initRunFromM1Entry sel hL st2 0 qb s sc0 ch).map (fun kv => (kv.1, shiftXqVal_mr kv.1 kv.2)) := by
  cases ch with
  | none =>
    unfold initRunFromM1Entry
    by_cases hg : ((decide (sc0 ≤ NEG) || !sel || s.cs || s.xp) = true)
    · simp [hg]
    · simp [hg, shiftXqVal_mr]
  | some pq =>
    rcases pq with ⟨xp1, xq1⟩
    unfold initRunFromM1Entry
    by_cases hg : ((decide (sc0 ≤ NEG) || (s.xp && xp1) || (xp1 && xq1)) = true)
    · simp [hg]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      cases xq1 <;> simp [shiftXqVal_mr]; linarith

private lemma initRunFromM1_shiftBound_mr (sel hL st2 : Bool) (qb : ℕ) (d : DP14) :
    ShiftBound_mr (initRunFromM1 sel hL st2 1 qb d) (initRunFromM1 sel hL st2 0 qb d) := by
  unfold initRunFromM1
  have hinner : ∀ (s : M1State) (chs : List (Option (Bool × Bool))) (acc1 acc0 : DP10),
      ShiftBound_mr acc1 acc0 →
      ShiftBound_mr
        (chs.foldl (fun a' ch =>
          match initRunFromM1Entry sel hL st2 1 qb s (d.get s) ch with
          | none => a'
          | some (k, sc) => DP10.insertMax k sc a') acc1)
        (chs.foldl (fun a' ch =>
          match initRunFromM1Entry sel hL st2 0 qb s (d.get s) ch with
          | none => a'
          | some (k, sc) => DP10.insertMax k sc a') acc0) := by
    intro s chs
    induction chs with
    | nil => intro _ _ h; exact h
    | cons ch tl ih =>
      intro acc1 acc0 h
      rw [List.foldl_cons, List.foldl_cons, initRunFromM1Entry_qExt1_mr]
      cases initRunFromM1Entry sel hL st2 0 qb s (d.get s) ch with
      | none => simp only [Option.map_none]; exact ih acc1 acc0 h
      | some kv => simp only [Option.map_some]; exact ih _ _ (shiftBound_insertMax_mr kv.1 kv.2 h)
  have houter : ∀ (ss : List M1State) (acc1 acc0 : DP10),
      ShiftBound_mr acc1 acc0 →
      ShiftBound_mr
        (ss.foldl (fun acc' s =>
          m1Step1Choices.foldl (fun a' ch =>
            match initRunFromM1Entry sel hL st2 1 qb s (d.get s) ch with
            | none => a'
            | some (k, sc) => DP10.insertMax k sc a') acc') acc1)
        (ss.foldl (fun acc' s =>
          m1Step1Choices.foldl (fun a' ch =>
            match initRunFromM1Entry sel hL st2 0 qb s (d.get s) ch with
            | none => a'
            | some (k, sc) => DP10.insertMax k sc a') acc') acc0) := by
    intro ss
    induction ss with
    | nil => intro _ _ h; exact h
    | cons s tl ih =>
      intro acc1 acc0 h
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _ _ (hinner s m1Step1Choices acc1 acc0 h)
  exact houter M1State.all [] [] (fun _ _ h => by cases h)

private lemma soundDP10Pre_chargePrepaid_singleRight_shift_mr {M : MinimalCounterexample19_72}
    {C : OuterBoundary M.X} {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (hst : v10ColState C r 1 = .st1R) {anchor initialCharged base : Finset Plane} {F1 : RunFrontier M}
    (hR1 : RunReady C r anchor initialCharged base 1 F1)
    (hdef : Disjoint (v10Upper C r 1) (runDeferred F1))
    {d1 d0 : DP10} (hsh : ShiftBound_mr d1 d0)
    (hd : PrefixPrepay.SoundDP10Pre F1 anchor (entryPending C r) d0) :
    PrefixPrepay.SoundDP10Pre
      (chargePrepaid F1 (v10Upper C r 1) (fun _ hu => apexUpper_mem_X hu) hdef)
      anchor (entryPending C r) d1 := by
  classical
  have hcard1 : (v10Upper C r 1).card ≤ 1 := by rw [singleRight_upper_eq hst]; simp
  have hWN : W_N ≤ 0 := by decide
  intro kv hkv hgt
  rcases kv with ⟨k, w⟩
  obtain ⟨v, hmem, hw_le⟩ := hsh k w hkv hgt
  have hv_gt : NEG < v := lt_of_lt_of_le hgt (hw_le.trans (shiftXqVal_mr_le k v))
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hsc⟩ :=
    hd (k, v) hmem hv_gt
  refine ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, hcrn, hpaid, ?_⟩
  simp only [RunFrontier.penScorePre, chargePrepaid] at hsc ⊢
  cases hxq_val : k.xq with
  | false =>
    have hq_not_T : ivQ C r 1 ∉ T := fun h => by
      have := hxq.mp (hR1.hq.symm ▸ h); simp [hxq_val] at this
    have heq : openNbPlane M.X T ∩ ((F1.charged ∪ v10Upper C r 1) ∪ pre) =
        openNbPlane M.X T ∩ (F1.charged ∪ pre) := by
      apply Finset.Subset.antisymm
      · intro u hu
        obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
        refine Finset.mem_inter.mpr ⟨hn, ?_⟩
        rcases Finset.mem_union.mp hc with hc1 | hp
        · rcases Finset.mem_union.mp hc1 with hc0 | hU
          · exact Finset.mem_union_left _ hc0
          · obtain ⟨_, _, x, hxT, hdx⟩ := Finset.mem_filter.mp hn
            rcases hR1.hproc x (hsub hxT) with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, _⟩
            · exact Finset.mem_union_right _ (hpaid x hxT hxA u (singleRight_upper_pending hS le_rfl hend hst hU) hdx)
            · have hi_eq : i = 1 := by omega
              subst hi_eq
              exact False.elim (upper_not_adj_interior_p hS le_rfl hend le_rfl (by omega) hU hdx)
            · have hi_eq : i = 1 := by omega
              subst hi_eq
              exact absurd hxT hq_not_T
            · omega
        · exact Finset.mem_union_right _ hp
      · intro u hu
        obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
        exact Finset.mem_inter.mpr ⟨hn, (Finset.mem_union.mp hc).elim
          (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)) (fun h => Finset.mem_union_right _ h)⟩
    rw [heq]
    have hw_v : w ≤ v := by simpa [shiftXqVal_mr, hxq_val] using hw_le
    linarith
  | true =>
    have hsub_u : openNbPlane M.X T ∩ ((F1.charged ∪ v10Upper C r 1) ∪ pre) ⊆
        (openNbPlane M.X T ∩ (F1.charged ∪ pre)) ∪ v10Upper C r 1 := by
      intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      rcases Finset.mem_union.mp hc with hc1 | hp
      · rcases Finset.mem_union.mp hc1 with hc0 | hU
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_left _ hc0⟩)
        · exact Finset.mem_union_right _ hU
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_right _ hp⟩)
    have hcard_le : ((openNbPlane M.X T ∩ ((F1.charged ∪ v10Upper C r 1) ∪ pre)).card : Int) ≤
        ((openNbPlane M.X T ∩ (F1.charged ∪ pre)).card : Int) + 1 := by
      have c1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      exact_mod_cast (by omega : (openNbPlane M.X T ∩ ((F1.charged ∪ v10Upper C r 1) ∪ pre)).card ≤
        (openNbPlane M.X T ∩ (F1.charged ∪ pre)).card + 1)
    have hm := mul_le_mul_of_nonpos_left hcard_le hWN
    have hw_v : w ≤ v + W_N := by simpa [shiftXqVal_mr, hxq_val] using hw_le
    linarith

/-- **V2 One-Column (`intLen = 3`) Normalized M1 Clean-Run Entry (`v10_init_fromM1_win_len3_v2`).** -/
theorem v10_init_fromM1_win_len3_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fm : M1OutFrontier M} {pool : List DP14} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 pool))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hlen3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (selected : Bool)
    (hsel_info : selected = true →
      em_in = 2 ∧ (poolGet pid_in).1 = .m1 pool ∧
      let rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      IsM1Edge C rM1 ∧ m1Delta C rM1 ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C rM1 \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (U : Finset Plane)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) 3 U)
    (hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u)) :
    let r := cycShift (numIntervals_pos C) r0 t
    let anchor := insert (ivQ C r 0) Fm.proc
    let c := effectiveLast (effectiveFirst (v10ColState C r 1))
    let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
    ∃ initialCharged : Finset Plane, ∃ F1 : RunFrontier M,
      RunEntrySeparation C r anchor initialCharged ∧
      RunEndLayout C r anchor initialCharged 1 F1 ∧
      RunWinInv C r 3 1 (cleanWx C nodeGeom r0 rule t) U anchor F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      (entryPending C r ⊆ F1.charged ∪ runDeferred F1 ∪ insOpt sM ∅) ∧
      PrefixPrepay.SoundPool10Pre F1 anchor (entryPending C r)
        (poolInitRunFromM1 selected c.hasL (decide (v10ColState C r 1 = .st2)) c.qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) pool) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set anchor := insert (ivQ C r 0) Fm.proc
  have hend : 3 ≤ intLen C r := by omega
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU' : RunUSep C r (intLen C r) U := by simpa only [hlen3] using hU
  obtain ⟨F1, hE1, hR1, hW1, hO1, d1, hd1_mem, hs1⟩ :=
    v10_init_fromM1_win_v2 hg hcf ht hnm1 hhasT hcov hpool hinv hS hend selected hsel_info U hU' hU_init
  have hW1_3 : RunWinInv C r 3 1 (cleanWx C nodeGeom r0 rule t) U anchor F1 := by
    change RunWinInv C r (intLen C r) 1 (cleanWx C nodeGeom r0 rule t) U anchor F1 at hW1
    rwa [hlen3] at hW1
  have hP1_pre : PrefixPrepay.SoundDP10Pre F1 anchor (entryPending C r) d1 :=
    fun kv hkv hgt => (hs1 kv hkv hgt).to_anchor
  have hrn_none : F1.rNext = none := by
    have h := hR1.hrn; change F1.rNext = _ at h
    rw [h]; simp
  by_cases hst : v10ColState C r 1 = .st1R
  · have hdef : Disjoint (v10Upper C r 1) (runDeferred F1) :=
      first_upper_disjoint_no_flanks hS hend hR1.hp hR1.hq (by simpa using hR1.ht) (by simpa using hR1.hs)
        (by
          have hr := hR1.hr; change F1.rCur = if 1 = 1 then firstLeftSlot C r else _ at hr
          rw [hr]; simp [firstLeftSlot, hst, effectiveFirst, V10ColState.hasL]) hrn_none
    have hX1 : v10Upper C r 1 ⊆ M.X := fun _ hu => apexUpper_mem_X hu
    have hWx1 : Disjoint (v10Upper C r 1) (cleanWx C nodeGeom r0 rule t) :=
      v10Upper_disjoint_of_sep le_rfl (fun y hy => (hWx.hq y hy 1 (by omega)).1)
    have hU1 : Disjoint (v10Upper C r 1) U :=
      Finset.disjoint_left.mpr fun u hu huU => hU.hupper u huU 1 le_rfl hend hu
    obtain ⟨hW2, hpend2⟩ := hW1_3.chargePrepaid_singleRight hS hdef hWx1 hU1
    let G := chargePrepaid F1 (v10Upper C r 1) hX1 hdef
    have hL2 : RunEndLayout C r anchor F1.charged 1 G := by
      refine ⟨le_rfl, hR1.hp, hR1.hq, hR1.hproc, ?_, hR1.ht, hR1.hs, hR1.hr, hrn_none⟩
      intro u hu
      rcases Finset.mem_union.mp hu with hc | hU''
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨1, le_rfl, by omega, hU''⟩)
    have hpend_done : entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt none ∅ := by
      intro u hu
      have hne : u ∉ pendingFrom C r 1 := by
        have hemp := pendingFrom_end_empty hend; rw [hlen3] at hemp; simp [hemp]
      exact Finset.mem_union_left _ (hpend2 u hu hne)
    obtain ⟨d0, hd0_mem, hd1_eq⟩ := CertRuleBase.mem_paretoMap (by unfold poolInitRunFromM1 at hd1_mem; exact hd1_mem)
    have hshift_sound : PrefixPrepay.SoundDP10Pre G anchor (entryPending C r)
        (initRunFromM1 selected false false 1 2 d0) := by
      have hd1_eq' : d1 = initRunFromM1 selected false false 0 2 d0 := by
        change d1 = initRunFromM1 selected (effectiveFirst (v10ColState C r 1)).hasL
          (decide (v10ColState C r 1 = .st2)) (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) d0 at hd1_eq
        simpa [hst, effectiveFirst, V10ColState.hasL, V10ColState.qExt] using hd1_eq
      exact soundDP10Pre_chargePrepaid_singleRight_shift_mr hS hend hst hR1 hdef
        (initRunFromM1_shiftBound_mr selected false false 2 d0) (hd1_eq' ▸ hP1_pre)
    have hpool2 : PrefixPrepay.SoundPool10Pre G anchor (entryPending C r)
        (poolInitRunFromM1 selected false false 1 2 pool) :=
      soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs)
        (f := initRunFromM1 selected false false 1 2)
        (SA := fun d => d = d0) (fun _ h => h ▸ hshift_sound) ⟨d0, hd0_mem, rfl⟩
    refine ⟨F1.charged, G, hE1, hL2, hW2, hO1, ?_, ?_⟩
    · simpa only [hst, ↓reduceIte] using hpend_done
    · simpa [hst, effectiveFirst, effectiveLast, V10ColState.hasL, V10ColState.qExt] using hpool2
  · have hc_eq : effectiveLast (effectiveFirst (v10ColState C r 1)) = effectiveFirst (v10ColState C r 1) := by
      cases hs : v10ColState C r 1 <;> simp_all [effectiveFirst, effectiveLast]
    refine ⟨F1.charged, F1, hE1, runReady_to_endLayout le_rfl hR1 hrn_none, hW1_3, hO1, ?_, ?_⟩
    · intro u hu
      have hne : u ∉ pendingFrom C r 1 := by
        have hemp := pendingFrom_end_empty hend; rw [hlen3] at hemp; simp [hemp]
      simpa only [hst, ↓reduceIte] using hW1.hpending_cov u hu hne
    · rw [hc_eq]; exact ⟨d1, hd1_mem, hP1_pre⟩

/-! ## Section 3: V2 `SubStripCtx` Entry from `M1OutFrontier` (`sub_init_fromM1_win_v2`) -/

private lemma sub_leftSlot_zero_not_entryPending_mr {M : MinimalCounterexample19_72}
    {C : OuterBoundary M.X} {r : Fin (numIntervals C)} {off sz : ℕ}
    (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {u : Plane}
    (hu : subLeftSlot ctx pinL pinR 0 = some u) :
    u ∉ subEntryPending ctx pinL pinR := fun h =>
  (Finset.mem_sdiff.mp h).2 (mem_insOpt_mr.mpr (Or.inl hu))

private lemma sub_col0_qExt_bound_mr {M : MinimalCounterexample19_72}
    {C : OuterBoundary M.X} {r : Fin (numIntervals C)} {off sz : ℕ}
    (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) (hsz : 1 ≤ sz)
    {S : Finset Plane}
    (hS_sub : S ⊆ ctx.U ⟨0, by omega⟩)
    (hS_not_P : ∀ u ∈ subEntryPending ctx pinL pinR, u ∉ S)
    (hS_not_L : ∀ u, subLeftSlot ctx pinL pinR 0 = some u → u ∉ S) :
    S.card ≤ (subEffCol ctx pinL pinR 0).qExt := by
  classical
  have hne3 := subEffCol_ne_st3 ctx hsmall pinL pinR 0
  have hne1L : ctx.subColState 0 ≠ .st1L := fun h => by
    have h0 := ((ctx.sub_colState_st1L_iff (by omega)).mp h).2.1; omega
  cases hc : subEffCol ctx pinL pinR 0 with
  | st0 =>
    have h0 : ctx.subColState 0 = .st0 := by
      unfold subEffCol at hc; dsimp only at hc
      split_ifs at hc; exact hc
    have hcard0 := (ctx.sub_colState_st0_iff (by omega)).mp h0
    simpa [V10ColState.qExt] using (Finset.card_le_card hS_sub).trans hcard0.le
  | st1X =>
    have h1x : ctx.subColState 0 = .st1X := by
      unfold subEffCol at hc; dsimp only at hc
      split_ifs at hc; exact hc
    have hcard1 := ((ctx.sub_colState_st1X_iff (by omega)).mp h1x).1
    simpa [V10ColState.qExt] using (Finset.card_le_card hS_sub).trans hcard1.le
  | st1L =>
    suffices hE : S = ∅ by simp [hE, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hc1 : (ctx.U ⟨0, by omega⟩).card = 1 := by
      unfold subEffCol at hc; dsimp only at hc
      by_cases h1 : 0 = 0 ∧ pinL = true ∧ ctx.subColState 0 = .st1X
      · exact ((ctx.sub_colState_st1X_iff (by omega)).mp h1.2.2).1
      · rw [ite_eq_right h1] at hc
        by_cases h2 : 0 + 1 = sz ∧ pinR = true ∧ ctx.subColState 0 = .st1X
        · rw [ite_eq_left h2] at hc; cases hc
        · rw [ite_eq_right h2] at hc; exact False.elim (hne1L hc)
    have hL : subLeftSlot ctx pinL pinR 0 = some (ctx.subLeftPoint 0) := by
      simp [subLeftSlot, show 0 < sz by omega, hc, V10ColState.hasL]
    have hveq : v = ctx.subLeftPoint 0 :=
      Finset.card_le_one.mp hc1.le _ (hS_sub hv) _ (sub_leftSlot_mem ctx pinL pinR (by omega) hL)
    exact hS_not_L v (hveq ▸ hL) hv
  | st1R =>
    suffices hE : S = ∅ by simp [hE, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hc1 : (ctx.U ⟨0, by omega⟩).card = 1 := by
      unfold subEffCol at hc; dsimp only at hc
      by_cases h1 : 0 = 0 ∧ pinL = true ∧ ctx.subColState 0 = .st1X
      · rw [ite_eq_left h1] at hc; cases hc
      · rw [ite_eq_right h1] at hc
        by_cases h2 : 0 + 1 = sz ∧ pinR = true ∧ ctx.subColState 0 = .st1X
        · exact ((ctx.sub_colState_st1X_iff (by omega)).mp h2.2.2).1
        · rw [ite_eq_right h2] at hc; exact ((ctx.sub_colState_st1R_iff (by omega)).mp hc).1
    have hR : subRightSlot ctx pinL pinR 0 = some (ctx.subRightPoint 0) := by
      simp [subRightSlot, show 0 < sz by omega, hc, V10ColState.hasR]
    have hveq : v = ctx.subRightPoint 0 :=
      Finset.card_le_one.mp hc1.le _ (hS_sub hv) _ (sub_rightSlot_mem ctx pinL pinR (by omega) hR)
    exact hS_not_P v (sub_rightSlot_mem_entryPending ctx hsmall pinL pinR (by omega) (hveq ▸ hR)) hv
  | st2 =>
    have h2 : ctx.subColState 0 = .st2 := by
      unfold subEffCol at hc; dsimp only at hc
      split_ifs at hc; exact hc
    have hpair := sub_card_two_eq_pair ctx (by omega) ((ctx.sub_colState_st2_iff hsmall (by omega)).mp h2)
    suffices hE : S = ∅ by simp [hE, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvU := hS_sub hv
    rw [hpair.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hvU
    rcases hvU with rfl | rfl
    · have hL : subLeftSlot ctx pinL pinR 0 = some (ctx.subLeftPoint 0) := by
        simp [subLeftSlot, show 0 < sz by omega, hc, V10ColState.hasL]
      exact hS_not_L _ hL hv
    · have hR : subRightSlot ctx pinL pinR 0 = some (ctx.subRightPoint 0) := by
        simp [subRightSlot, show 0 < sz by omega, hc, V10ColState.hasR]
      exact hS_not_P _ (sub_rightSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hR) hv
  | st3 => exact False.elim (hne3 hc)

/-- **V2 Unified `SubStripCtx` Entry from `M1OutFrontier` (`sub_init_fromM1_win_v2`, `off = 0`):**
Works for `m5e`/`mnte`, `m5i`-L, and `mnti`-L under `JuncCovV2` + `SoundJuncPoolV2` + `WinInv3V2`,
handling BOTH `Fm.qLeft = some m1ActualA` and `(t = 1, rule.la = 0, pid = 9)`. -/
theorem sub_init_fromM1_win_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinR : Bool)
    {E : ℕ} (hE_lo : sz + 2 ≤ E) (hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Wx U : Finset Plane}
    (hU : SubRunUSep C (cycShift (numIntervals_pos C) r0 t) ctx E U)
    (hU0 : v10Upper C (cycShift (numIntervals_pos C) r0 t) 1 \ ctx.U ⟨0, by omega⟩ ⊆ U)
    (hWx0 : ∀ y ∈ Wx, ivP C (cycShift (numIntervals_pos C) r0 t) 0 ≠ y ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ≠ y ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) y ≠ 1)
    (hU0_pq : ∀ u ∈ U, ivP C (cycShift (numIntervals_pos C) r0 t) 0 ≠ u ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ≠ u ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) u ≠ 1)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hpinR_q0 : pinR = true → sz = 1 → (ctx.U ⟨0, by omega⟩).card = 1 →
      ∀ u ∈ ctx.U ⟨0, by omega⟩, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) u ≠ 1)
    {Fm : M1OutFrontier M} {pool : List DP14} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 pool))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm))
    (hWx_ch : ∀ y ∈ Wx, y ∉ Fm.charged)
    (hqL_Wx : ∀ q, Fm.qLeft = some q → ∀ y ∈ Wx, q ≠ y)
    (hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u))
    (selected : Bool)
    (hsel_info : selected = true →
      em_in = 2 ∧ (poolGet pid_in).1 = .m1 pool ∧
      let rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      IsM1Edge C rM1 ∧ m1Delta C rM1 ≤ Real.pi / 3 ∧
      CleanAt C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ ctx.U ⟨0, by omega⟩) ∧
        (cornerUpperR_gen C rM1 \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) :
    let r := cycShift (numIntervals_pos C) r0 t
    let anchor := insert (ivQ C r 0) Fm.proc
    ∃ F1 : RunFrontier M,
      SubEntrySep C r E ctx false pinR anchor ∧
      SubRunReady C r ctx false pinR anchor anchor 0 F1 ∧
      SubRunWinInv C r ctx false pinR E 0 Wx U anchor F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false pinR) F1 anchor
        (subActivePending ctx false pinR 0)
        (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
          (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
          (if ctx.subColState 0 = .st2 then 1 else 2) pool) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hE_le_r : E ≤ intLen C r := hE_le
  have hD : 0 + sz + 2 ≤ intLen C r := ctx.hM
  have htri1 : isTriEdge M.X C (intVert C r 1) := by simpa only [Nat.zero_add] using ctx.htri 0 (by omega)
  have h0 : intVert C r 0 = deg3Idx C r := intVert_zero C r
  have hm := hinv.hinv.hm1 Fm rfl
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
  obtain ⟨hEsep, hcov0, hown0, hfut_ch, _, hp1_sep, hq0_sep, hq1_sep, hqL_clean, hpend_q0⟩ :=
    subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctx (E := E) hsmall hsz hE_lo hE_le pinR
      htri0 hpinR_q0 hcovL hinvL
  have hqL_sep : ∀ q, Fm.qLeft = some q →
      q ≠ ivP C r 1 ∧ dist (ivP C r 1) q ≠ 1 ∧ q ≠ ivQ C r 0 ∧ q ≠ ivQ C r 1 ∧
      dist (ivQ C r 1) q ≠ 1 ∧ q ∉ subEntryPending ctx false pinR ∧
      (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
      (∀ y ∈ Wx, q ≠ y) ∧ q ∉ runFutureSet C r E 1 := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := hqL_clean q hq
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hqL_Wx q hq, h9⟩
  have hnb0 : unitNbs M.X (ivP C r 0) = {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) (by rw [h0]; exact deg3Idx_deg C r) htri0
    rw [next_intVert] at hnb0'; exact hnb0'
  have hnb_p1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} := by
    have hpv : C.poly.prev (intVert C r 1) = intVert C r 0 := prev_intVert_succ C r 0
    have hh := (deg4_tri_tri_unitNbs C (intVert C r 1) hdeg1
      (by rw [hpv]; exact htri0) htri1).2.2.2.2.2.2.2
    rw [hpv, next_intVert] at hh; exact hh
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r E 0 ∪ U)
  have hcov0_Fm : M1OutCov C Fm (intVert C r 0) := by rw [h0]; exact hcov.1
  obtain ⟨Fm', hF'p, hF'ch, hF'pc, hF'q, _, hcov', hpool', hcompl'⟩ :=
    outer_complChargeM1Out C hcov0_Fm hpool.toSoundPoolM1Out W
  have hW_notch : ∀ y ∈ W, y ∉ Fm.charged → y ∉ Fm'.charged := fun y hyW hyc hy' => by
    rw [hF'ch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyW)))
  have hWx_notch : ∀ y ∈ Wx, y ∉ Fm'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))) (hWx_ch y hy)
  have hfut_notch : ∀ v ∈ runFutureSet C r E 0, v ∉ Fm'.charged := fun v hv =>
    hW_notch v (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv))) (hfut_ch v hv)
  have hU_notch : ∀ u ∈ U, u ∉ Fm'.charged := fun u hu =>
    hW_notch u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) (hU_init.2.1 u hu)
  have hq0_notch : ivQ C r 0 ∉ Fm'.charged := hW_notch _ (Finset.mem_insert_self _ _) hq0_sep.2.1
  let P := subEntryPending ctx false pinR
  let r1 := subLeftSlot ctx false pinR 0
  let Fp0 := prepayM1Frontier Fm' P
  have hPX : P ⊆ M.X := fun _ hu => sub_entryPending_mem_X ctx false pinR hu
  have hP_contact : ∀ x ∈ Fm'.proc, x ≠ Fm'.pCur → ∀ u ∈ P, dist x u = 1 → u ∈ Fm'.charged := by
    intro x hx hne u hu hdx
    obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
    rcases Finset.mem_union.mp (hcov'.hcov_inner x hx hne (Finset.mem_filter.mpr ⟨hPX hu, hdx⟩)) with hk | hnb
    · rcases Finset.mem_insert.mp hk with rfl | hqch
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).2 hcov'.hpCur.symm)
      · rcases mem_insOpt_mr.mp hqch with hq' | hc
        · exact False.elim ((hqL_sep u (hF'q ▸ hq')).2.2.2.2.2.1 hu)
        · exact hc
    · rw [hcov'.hpCur] at hnb
      exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).1 (Finset.mem_filter.mp hnb).2)
  have hpool_pre0 : SoundPoolM1Out Fp0 pool := soundPoolM1Out_prepayFrontier P hpool' hP_contact
  have hr1_ne_p0 : ∀ u, r1 = some u → u ≠ ivP C r 0 := fun u hu =>
    (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) (sub_leftSlot_mem ctx false pinR (by omega) hu)).2.symm
  have hr1_ne_q0 : ∀ u, r1 = some u → u ≠ ivQ C r 0 := fun u hu =>
    (sub_upper_ne_q ctx hsmall (by omega) (sub_leftSlot_mem ctx false pinR (by omega) hu)).symm
  have hr1_st2 : ∀ u, r1 = some u → ctx.subColState 0 = .st2 := fun u hu => by
    have hhasL : (subEffCol ctx false pinR 0).hasL = true := by
      rw [← sub_leftSlot_isSome ctx false pinR (by omega)]
      change r1.isSome = true; rw [hu]; rfl
    have hne1L : ctx.subColState 0 ≠ .st1L := fun h => by
      have := ((ctx.sub_colState_st1L_iff (by omega)).mp h).2.1; omega
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    cases hc : ctx.subColState 0 with
    | st0 => simp [subEffCol, hc, V10ColState.hasL] at hhasL
    | st1L => exact absurd hc hne1L
    | st1R => simp [subEffCol, hc, V10ColState.hasL] at hhasL
    | st1X =>
      by_cases h2 : 0 + 1 = sz ∧ pinR = true <;> simp [subEffCol, hc, h2, V10ColState.hasL] at hhasL
    | st2 => rfl
    | st3 => exact absurd hc hne3
  -- Post-prepay `d9_orig → d9_qA` swap avoiding `m1ActualA` in `unitNbs M.X (ivQ C r 0) ∩ Fp.charged`:
  have hFp_ready :
      ∃ (Fp : M1OutFrontier M) (pool_eff : List DP14),
        Fp.proc = Fm'.proc ∧ Fp.pCur = Fm'.pCur ∧
        insOpt Fp.qLeft Fp.charged = insOpt Fm'.qLeft Fp0.charged ∧
        Fp.charged ⊆ Fp0.charged ∧
        P ⊆ Fp.preSet ∧
        (∀ q, Fp.qLeft = some q →
          q ≠ ivP C r 1 ∧ dist (ivP C r 1) q ≠ 1 ∧ q ≠ ivQ C r 0 ∧ q ≠ ivQ C r 1 ∧
          dist (ivQ C r 1) q ≠ 1 ∧ (∀ u, r1 = some u → q ≠ u)) ∧
        (∀ x ∈ Fp.proc, dist x (ivQ C r 0) = 1 → x = Fp.pCur ∨ Fp.qLeft = some x) ∧
        SoundPoolM1Out Fp pool_eff ∧
        (∀ has_L1 st1_is_2 q_ext1 qb_ext,
          q_ext1 ≤ 2 → (qb_ext = 1 ∨ qb_ext = 2) →
          poolInitRunFromM1 selected has_L1 st1_is_2 q_ext1 qb_ext pool_eff =
            poolInitRunFromM1 selected has_L1 st1_is_2 q_ext1 qb_ext pool) ∧
        (selected = true →
          m1ActualA C (cycShift (numIntervals_pos C) r0 (t - 1)) ∉
            unitNbs M.X (ivQ C r 0) ∩ Fp.charged) := by
    have hqL_base : ∀ q, Fp0.qLeft = some q →
        q ≠ ivP C r 1 ∧ dist (ivP C r 1) q ≠ 1 ∧ q ≠ ivQ C r 0 ∧ q ≠ ivQ C r 1 ∧
        dist (ivQ C r 1) q ≠ 1 ∧ (∀ u, r1 = some u → q ≠ u) := fun q hq => by
      obtain ⟨h1, h2, h3, h4, h5, _, h7, _, _⟩ := hqL_sep q (hF'q ▸ hq)
      exact ⟨h1, h2, h3, h4, h5, h7⟩
    have hq0_base : ∀ x ∈ Fp0.proc, dist x (ivQ C r 0) = 1 → x = Fp0.pCur ∨ Fp0.qLeft = some x := by
      intro x hx hd
      rcases hq0_sep.2.2 x (hF'p ▸ hx) hd with h | h
      · exact Or.inl (by show x = Fm'.pCur; rw [hF'pc, hcov0_Fm.hpCur]; exact h)
      · exact Or.inr (by show Fm'.qLeft = some x; rw [hF'q]; exact h)
    by_cases hsel : selected = true
    · obtain ⟨hem2, hp_eq, hm1_prev, hdm_prev, hclean0, _⟩ := hsel_info hsel
      set rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      set wA := m1ActualA C rM1
      have hr_next : cycNext (numIntervals_pos C) rM1 = r := by
        dsimp only [r, rM1]
        have ht_pos : 0 < t := hm.1
        rw [cycNext_eq_cycShift_one, cycShift_add, show (t - 1) + 1 = t by omega]
      rcases hinv.hm1_qLeft_em2 Fm rfl hem2 hm.1 with ⟨ht1, hla0, hpid9⟩ | hqL_wA
      · by_cases hbad : wA ∈ unitNbs M.X (ivQ C r 0) ∩ Fp0.charged
        · obtain ⟨hwA_nb_q0, hwA_ch0⟩ := Finset.mem_inter.mp hbad
          have hwA_X : wA ∈ M.X := (Finset.mem_filter.mp hwA_nb_q0).1
          have hdwA_q0 : dist (ivQ C r 0) wA = 1 := (Finset.mem_filter.mp hwA_nb_q0).2
          have hwA_notP : wA ∉ P := (Finset.mem_sdiff.mp hwA_ch0).2
          have hp_d9 : pool = [d9_orig] := by
            rw [hpid9, poolGet_nine_eq] at hp_eq; cases hp_eq; rfl
          subst hp_d9
          have hrM1_eq : rM1 = r0 := by
            dsimp only [rM1]; rw [ht1]; exact cycShift_zero (numIntervals_pos C) r0
          have hm1_0 : IsM1Edge C r0 := hrM1_eq ▸ hm1_prev
          set pA := C.poly.v (deg3Idx C rM1)
          set pB := C.poly.v (deg3Idx C r)
          have hproc_sub : Fp0.proc ⊆ {pA, pB} := by
            show Fm'.proc ⊆ {pA, pB}
            rw [hF'p]
            have hown_Fm : OwnedBefore C (winBaseIdx C r0 rule.la)
                (winOffExt C r0 rule.la rule.nodes.length)
                (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la 1) Fm.proc :=
              ht1 ▸ hinv.hinv.hown
            have hsub0 := m1_t1_la0_proc_subset hg (by omega) hla0 hm1_0 hown_Fm
            have hr1_eq : cycShift (numIntervals_pos C) r0 1 = r := by dsimp only [r]; rw [ht1]
            rwa [hr1_eq, ← hrM1_eq] at hsub0
          have hdpAwA : dist pA wA = 1 :=
            (Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := rM1)).1).2
          have hdpBwA : dist pB wA ≠ 1 := by
            have := (m1_actual_geometry hm1_prev).2.2.2.1
            rwa [hr_next] at this
          have hdpApB : dist pA pB = 1 := by
            have h1 := C.edge_dist_one (deg3Idx C rM1)
            rwa [m1_next_index hm1_prev, hr_next] at h1
          have hpCur_pB : Fp0.pCur = pB := by
            show Fm'.pCur = pB; rw [hF'pc, hcov0_Fm.hpCur, h0]
          have hwA_np : wA ∉ Fp0.proc := by
            intro hmem
            have h2 := hproc_sub hmem; rw [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with he | he
            · rw [he, dist_self] at hdpAwA; norm_num at hdpAwA
            · exact Fp0.hp_not_ch (by rw [hpCur_pB, ← he]; exact hwA_ch0)
          obtain ⟨d0, hd0_mem, hsd0⟩ := hpool_pre0
          rw [List.mem_singleton] at hd0_mem; subst hd0_mem
          have hpA_mem : pA ∈ Fp0.proc := by
            obtain ⟨T, _, hTsub, _, _, hTne, hTxp, _, _, _, _, _⟩ := hsd0 (.off true false false) (by decide)
            obtain ⟨x0, hx0⟩ := hTne rfl
            have hx2 := hproc_sub (hTsub hx0)
            rw [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact hTsub hx0
            · exfalso
              have := (hpCur_pB ▸ hTxp).mp hx0
              simp [M1State.xp] at this
          let Fp1 := m1OutMoveToQLeft Fp0 wA hwA_X hwA_np
          have hsd1 : SoundM1Out Fp1 d9_qA :=
            soundM1Out_d9_to_qA hproc_sub hpA_mem hpCur_pB hdpApB hdpBwA hwA_X hwA_np hdpAwA hwA_ch0 hsd0
          have hqL_none : Fm'.qLeft = none := by
            rw [hF'q]
            by_contra hne
            obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
            have hb2 := (hm.2.2.2.2.1 q hq).1
            simp [blockOf, ht1, hla0] at hb2
          have htri_r0 : isTriEdge M.X C (deg3Idx C r) := h0 ▸ htri0
          have hnot_q1 : dist (ivQ C r 1) wA ≠ 1 := by
            have := m1ActualA_not_next_ivQ1 hm1_prev hdm_prev (hr_next.symm ▸ htri_r0)
              (hr_next.symm ▸ hclean0) (hr_next.symm ▸ hdwA_q0)
            rwa [hr_next] at this
          have hnot_p1 : dist (ivP C r 1) wA ≠ 1 := by
            have := m1ActualA_not_next_ivP1 hm1_prev (hr_next.symm ▸ htri_r0) (hr_next.symm ▸ hdwA_q0)
            rwa [hr_next] at this
          have hwA_ne_q0 : wA ≠ ivQ C r 0 := fun he => by
            rw [he, dist_self] at hdwA_q0; norm_num at hdwA_q0
          refine ⟨Fp1, [d9_qA], rfl, rfl, ?_, Finset.erase_subset _ _, ?_, ?_, ?_,
            ⟨d9_qA, List.mem_singleton_self _, hsd1⟩,
            fun has_L1 st1_is_2 q_ext1 qb_ext hq1 hqb => by
              rw [hsel]; exact poolInitRunFromM1_d9_qA_eq has_L1 st1_is_2 q_ext1 qb_ext hq1 hqb,
            fun _ h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl⟩
          · dsimp only [Fp1, m1OutMoveToQLeft]
            rw [hqL_none]
            exact Finset.insert_erase hwA_ch0
          · intro u hu
            exact Finset.mem_erase.mpr ⟨fun he => hwA_notP (he ▸ hu), Finset.mem_union_right _ hu⟩
          · intro q hq
            change some wA = some q at hq; cases hq
            have hwA_ch' : wA ∈ Fm'.charged := (Finset.mem_sdiff.mp hwA_ch0).1
            refine ⟨fun he => hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) (he ▸ hwA_ch'),
              hnot_p1, hwA_ne_q0,
              fun he => hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) (he ▸ hwA_ch'),
              hnot_q1,
              fun u hu he => by
                have hd := sub_upper_dist_q ctx (sub_leftSlot_mem ctx false pinR (by omega) hu)
                dsimp only at hd
                rw [Nat.zero_add, ← he] at hd
                exact hnot_q1 hd⟩
          · intro x hx hd
            rcases hq0_base x hx hd with hcur | hq'
            · exact Or.inl hcur
            · change Fm'.qLeft = some x at hq'; rw [hqL_none] at hq'; cases hq'
        · exact ⟨Fp0, pool, rfl, rfl, rfl, Finset.Subset.rfl, Finset.subset_union_right,
            hqL_base, hq0_base, hpool_pre0, fun _ _ _ _ _ _ => rfl, fun _ => hbad⟩
      · have hwA_not_ch : wA ∉ Fp0.charged := fun h =>
          (Fm'.hq_sub wA (hF'q.trans hqL_wA)).2.1 (Finset.mem_sdiff.mp h).1
        exact ⟨Fp0, pool, rfl, rfl, rfl, Finset.Subset.rfl, Finset.subset_union_right,
          hqL_base, hq0_base, hpool_pre0, fun _ _ _ _ _ _ => rfl,
          fun _ h => hwA_not_ch (Finset.mem_inter.mp h).2⟩
    · exact ⟨Fp0, pool, rfl, rfl, rfl, Finset.Subset.rfl, Finset.subset_union_right,
        hqL_base, hq0_base, hpool_pre0, fun _ _ _ _ _ _ => rfl, fun h => absurd h hsel⟩
  obtain ⟨Fp, pool_eff, hFp_proc, hFp_pCur, hFp_ins, hFp_sub, hP_sub_pre,
    hqL_Fp, hq0_Fp, hpool_pre, hpool_eq_eff, hwA_out⟩ := hFp_ready
  have hq1_ext_bd : (unitNbs M.X (ivQ C r 1) ∩ (Fp.charged \ insOpt r1 ∅)).card ≤
      (subEffCol ctx false pinR 0).qExt := by
    apply sub_col0_qExt_bound_mr ctx hsmall false pinR hsz
    · intro v hv
      obtain ⟨hvNb, hvSD⟩ := Finset.mem_inter.mp hv
      have hvCh0 := hFp_sub (Finset.mem_sdiff.mp hvSD).1
      have hvCh' : v ∈ Fm'.charged := (Finset.mem_sdiff.mp hvCh0).1
      have hvV10 : v ∈ v10Upper C r 1 := by
        rw [v10Upper_eq le_rfl]
        refine Finset.mem_sdiff.mpr ⟨hvNb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; exact hfut_notch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) hvCh'
        · intro he; exact hfut_notch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 2) (by omega) (by omega)) hvCh'
        · intro he; exact hq0_notch (he ▸ hvCh')
        · intro he
          exact hfut_notch v ((mem_runFutureSet_iff C r E 0).mpr ⟨Fm'.hcharged_sub hvCh', Or.inr ⟨2, by omega, by omega, he⟩⟩) hvCh'
      by_contra hnotU
      exact hU_notch v (hU0 (Finset.mem_sdiff.mpr ⟨hvV10, hnotU⟩)) hvCh'
    · intro u hu hv; exact (Finset.mem_sdiff.mp (hFp_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1)).2 hu
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_mr.mpr (Or.inl hu))
  have hqb_Fp : selected = true →
      (unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt r1 ∅)).card ≤
        if ctx.subColState 0 = .st2 then 1 else 2 := by
    intro hsel
    obtain ⟨_, _, hm1_prev, _, _, sOpt, hsOpt_mem, hsOpt_card⟩ := hsel_info hsel
    set rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
    have hr_next : cycNext (numIntervals_pos C) rM1 = r := by
      dsimp only [r, rM1]
      have ht_pos : 0 < t := hm.1
      rw [cycNext_eq_cycShift_one, cycShift_add, show (t - 1) + 1 = t by omega]
    have hsub_c : unitNbs M.X (ivQ C r 0) ∩ (Fp.charged \ insOpt r1 ∅) ⊆ cornerUpperR_gen C rM1 := by
      intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh := (Finset.mem_sdiff.mp hsd).1
      have hvCh' := (Finset.mem_sdiff.mp (hFp_sub hvCh)).1
      have hv_ne_wA : v ≠ m1ActualA C rM1 := fun he =>
        hwA_out hsel (he ▸ Finset.mem_inter.mpr ⟨hnb, hvCh⟩)
      unfold cornerUpperR_gen
      refine Finset.mem_erase.mpr ⟨hv_ne_wA, ?_⟩
      rw [m1_apexUpper0_eq hm1_prev, hr_next]
      refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Fm'.hp_not_ch (by rw [hcov'.hpCur]; show ivP C r 0 ∈ Fm'.charged; rw [← h]; exact hvCh'),
        fun h => hfut_notch v (h ▸ ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) hvCh',
        fun h => hfut_notch v (h ▸ ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) hvCh'⟩
    by_cases hc2 : ctx.subColState 0 = .st2
    · simp only [hc2, ↓reduceIte]
      refine (Finset.card_le_card ?_).trans hsOpt_card
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨hsub_c hv, ?_⟩
      cases hs : sOpt with
      | none => exact Finset.notMem_empty _
      | some s =>
        rw [Finset.mem_singleton]
        intro he; subst he
        have hvU := hsOpt_mem v hs
        have hpair := sub_card_two_eq_pair ctx (by omega) ((ctx.sub_colState_st2_iff hsmall (by omega)).mp hc2)
        have hef2 : subEffCol ctx false pinR 0 = .st2 := by
          unfold subEffCol; simp [hc2]
        rw [hpair.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hvU
        rcases hvU with rfl | rfl
        · have hL : r1 = some (ctx.subLeftPoint 0) := by
            simp [r1, subLeftSlot, show 0 < sz by omega, hef2, V10ColState.hasL]
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_mr.mpr (Or.inl hL))
        · have hR : subRightSlot ctx false pinR 0 = some (ctx.subRightPoint 0) := by
            simp [subRightSlot, show 0 < sz by omega, hef2, V10ColState.hasR]
          have hvP := sub_rightSlot_mem_entryPending ctx hsmall false pinR (by omega) hR
          exact (Finset.mem_sdiff.mp (hFp_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1)).2 hvP
    · simp only [hc2, ↓reduceIte]
      exact (Finset.card_le_card hsub_c).trans (card_le_two_of_sdiff_opt_le_one hsOpt_card)
  let hS_step : M1RunInitStep Fp selected (subEffCol ctx false pinR 0).hasL
      (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
      (if ctx.subColState 0 = .st2 then 1 else 2) := {
    p1 := ivP C r 1, q1 := ivQ C r 1, qB := ivQ C r 0, r1 := r1
    hp1_X := C.mem_X _, hq1_X := ivQ_mem_X C r htri1, hqB_X := ivQ_mem_X C r htri0
    hr1_eq := sub_leftSlot_isSome ctx false pinR (by omega)
    hp1_fresh := ⟨by rw [hFp_proc, hF'p]; exact hp1_sep.1,
      fun hc => hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) (Finset.mem_sdiff.mp (hFp_sub hc)).1,
      fun h => by have hd := (ivQ_dists C r 0).2; rw [← h, dist_self] at hd; norm_num at hd,
      fun q hq => (hqL_Fp q hq).1⟩
    hq1_fresh := ⟨by rw [hFp_proc, hF'p]; exact hq1_sep.1,
      fun hc => hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) (Finset.mem_sdiff.mp (hFp_sub hc)).1,
      fun h => by have hd := (ivQ_dists C r 1).1; rw [h, dist_self] at hd; norm_num at hd,
      fun h => (ivQ_succ_dist_ge_one C r ctx.hT (j := 0) (by omega)).2 h.symm,
      fun q hq => (hqL_Fp q hq).2.2.2.1⟩
    hqB_fresh := ⟨by rw [hFp_proc, hF'p]; exact hq0_sep.1,
      fun hc => hq0_notch (Finset.mem_sdiff.mp (hFp_sub hc)).1,
      fun q hq => (hqL_Fp q hq).2.2.1⟩
    hp1_only_p := fun x hx hd => by rw [hFp_pCur, hF'pc, hcov0_Fm.hpCur]; exact hp1_sep.2 x (hF'p ▸ hFp_proc ▸ hx) hd
    hp1_ext := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh' := (Finset.mem_sdiff.mp (hFp_sub (Finset.mem_sdiff.mp hsd).1)).1
      rw [hnb_p1] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact Fm'.hp_not_ch (hcov'.hpCur ▸ hvCh')
      · exact hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 2) (by omega) (by omega)) hvCh'
      · exact hq0_notch hvCh'
      · exact hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) hvCh'
    hp1_no_qL := fun q hq => (hqL_Fp q hq).2.1
    hq1_no_proc := fun x hx => hq1_sep.2 x (hF'p ▸ hFp_proc ▸ hx)
    hq1_ext := hq1_ext_bd
    hq1_no_qL := fun q hq => (hqL_Fp q hq).2.2.2.2.1
    hqB_only_proc := hq0_Fp
    hqB_ext := hqb_Fp
    hr1_spec := fun u hu => by
      have hUr := sub_leftSlot_mem ctx false pinR (by omega) hu
      have huX := sub_upper_mem_X ctx hUr
      have hu_not_proc : u ∉ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := 1) (by omega) hUr).2.symm,
          (sub_upper_ne_q ctx hsmall (by omega) hUr).symm, hr1_ne_q0 u hu,
          fun hx => hEsep.hr0_fresh u hu (Finset.mem_insert_of_mem (hF'p ▸ hFp_proc ▸ hx))⟩
      refine ⟨huX, hu_not_proc, fun x hx hd => ?_, fun _ => decide_eq_true (hr1_st2 u hu)⟩
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxF
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 1) (by omega) hUr).1 hd)
      · exact Or.inl rfl
      · right; refine ⟨hxF, ?_⟩
        have hxFm' : x ∈ Fm'.proc := hFp_proc ▸ hxF
        have hxp : x ≠ Fm'.pCur := fun he =>
          (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUr).1 (by rwa [he, hcov'.hpCur] at hd)
        rcases Finset.mem_union.mp (hcov'.hcov_inner x hxFm' hxp (Finset.mem_filter.mpr ⟨huX, hd⟩)) with hk | hnb
        · rcases Finset.mem_insert.mp hk with heq | hqch
          · exact False.elim (hr1_ne_p0 u hu (heq.trans hcov'.hpCur))
          · have hu_ins : u ∈ insOpt Fp.qLeft Fp.charged := by
              rw [hFp_ins]
              rcases mem_insOpt_mr.mp hqch with hq' | hc
              · exact mem_insOpt_mr.mpr (Or.inl hq')
              · exact mem_insOpt_mr.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hc, sub_leftSlot_zero_not_entryPending_mr ctx false pinR hu⟩))
            rcases mem_insOpt_mr.mp hu_ins with hq' | hc
            · exact False.elim ((hqL_Fp u hq').2.2.2.2.2 u hu rfl)
            · exact hc
        · rw [hcov'.hpCur] at hnb
          exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUr).1 (Finset.mem_filter.mp hnb).2) }
  let F1 := hS_step.nextFrontier
  let anchor := insert (ivQ C r 0) Fm.proc
  have hF1_proc : F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) anchor) := by
    change insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) = _; rw [hFp_proc, hF'p]
  have hF1_ch_mem : ∀ v, v ∈ F1.charged →
      v = ivQ C r 0 ∨ v = ivP C r 0 ∨ Fm.qLeft = some v ∨ (v ∈ Fm'.charged ∧ v ∉ P) := by
    intro v hv
    have hv1 := (Finset.mem_sdiff.mp hv).1
    change v ∈ insert (ivQ C r 0) (insert Fp.pCur (insOpt Fp.qLeft Fp.charged)) at hv1
    rw [hFp_pCur, hFp_ins] at hv1
    rcases Finset.mem_insert.mp hv1 with rfl | hv2
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hv2 with rfl | hv3
      · exact Or.inr (Or.inl hcov'.hpCur)
      · rcases mem_insOpt_mr.mp hv3 with hq' | hc
        · exact Or.inr (Or.inr (Or.inl (hF'q ▸ hq')))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hc)))
  have hp0_ch1 : ivP C r 0 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_of_mem (by rw [hFp_pCur, hcov'.hpCur]; exact Finset.mem_insert_self _ _),
     fun h => by rcases mem_insOpt_mr.mp h with h1 | h0; exact hr1_ne_p0 _ h1 rfl; exact Finset.notMem_empty _ h0⟩
  have hq0_ch1 : ivQ C r 0 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_self _ _,
     fun h => by rcases mem_insOpt_mr.mp h with h1 | h0; exact hr1_ne_q0 _ h1 rfl; exact Finset.notMem_empty _ h0⟩
  have hFm'_to_F1 : ∀ v, v ∈ insert Fm'.pCur (insOpt Fm'.qLeft Fm'.charged) ∪ unitNbs M.X Fm'.pCur →
      v ∈ F1.charged ∪ runDeferred F1 ∪ P := by
    intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_right _ hvP
    · by_cases hvL : r1 = some v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_deferred_mr.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
      · rcases Finset.mem_union.mp hv with hk | hnb
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩))
          · show v ∈ insert (ivQ C r 0) (insert Fp.pCur (insOpt Fp.qLeft Fp.charged))
            rw [hFp_pCur, hFp_ins]
            rcases Finset.mem_insert.mp hk with rfl | hqc
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases mem_insOpt_mr.mp hqc with hq' | hc
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inl hq')))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvP⟩))))
          · rcases mem_insOpt_mr.mp h with h1 | h0
            · exact hvL h1
            · exact Finset.notMem_empty _ h0
        · rw [hcov'.hpCur, hnb0] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_,
              fun h => by rcases mem_insOpt_mr.mp h with h1 | h0; exact hvL h1; exact Finset.notMem_empty _ h0⟩))
            show _ ∈ insert (ivQ C r 0) (insert Fp.pCur (insOpt Fp.qLeft Fp.charged))
            rw [hFp_pCur, hFp_ins]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (mem_insOpt_mr.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hcov'.hpPrev_ch, hvP⟩))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl rfl)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
  have hready : SubRunReady C r ctx false pinR anchor anchor 0 F1 := by
    refine ⟨by omega, Finset.Subset.rfl, fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hFp_proc ▸ hF'p ▸ hxF))),
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), ?_, ?_, (fun _ h => by omega)⟩
    · intro x hx; rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl (by simp)⟩)
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr (by simp)⟩)
        · exact Or.inl hxA
    · intro u hu hch
      have huP := sub_pendingFrom_subset ctx false pinR 0 hu
      obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR huP
      rcases hF1_ch_mem u hch with rfl | rfl | hq' | ⟨_, hnotP⟩
      · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).2 rfl
      · exact (hqL_sep u hq').2.2.2.2.2.1 huP
      · exact hnotP huP
    · intro u hu hch
      have huP := sub_rightSlot_mem_entryPending ctx hsmall false pinR (by omega) hu
      have hUr := sub_rightSlot_mem ctx false pinR (by omega) hu
      rcases hF1_ch_mem u hch with rfl | rfl | hq' | ⟨_, hnotP⟩
      · exact sub_upper_ne_q ctx hsmall (by omega) hUr rfl
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUr).2 rfl
      · exact (hqL_sep u hq').2.2.2.2.2.1 huP
      · exact hnotP huP
  have hwin : SubRunWinInv C r ctx false pinR E 0 Wx U anchor F1 := by
    refine ⟨by omega, by omega, hE_le, ?_, ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [Nat.zero_add, prev_intVert_succ]; change ivP C r 0 ∈ F1.proc
        rw [hF1_proc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov0.hpCur]; exact Fm.hp_mem)))
      · rw [Nat.zero_add, prev_intVert_succ]; exact hp0_ch1
      · intro x hx hna v hv
        rw [hF1_proc] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hxA
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · rcases Finset.mem_insert.mp hxA with rfl | hxF
            · by_cases hvP : v ∈ P
              · exact Finset.mem_union_right _ hvP
              · by_cases hvW : v ∈ W
                · rcases Finset.mem_insert.mp hvW with rfl | hW'
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
                  · rcases Finset.mem_union.mp hW' with hWF | hUu
                    · rcases Finset.mem_union.mp hWF with hWx' | hFut
                      · exact False.elim ((hWx0 v hWx').2.2 (Finset.mem_filter.mp hv).2)
                      · rcases ((mem_runFutureSet_iff C r E 0).mp hFut).2 with ⟨j, _, _, rfl⟩ | ⟨j, _, _, rfl⟩
                        · by_cases hj : j = 1
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl rfl)))
                          · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.1 (Finset.mem_filter.mp hv).2)
                        · by_cases hj : j = 1
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl rfl))))
                          · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.1 (Finset.mem_filter.mp hv).2)
                    · exact False.elim ((hU0_pq v hUu).2.2 (Finset.mem_filter.mp hv).2)
                · by_cases hvFp : v ∈ Fm'.proc
                  · rcases hq0_sep.2.2 v (hF'p ▸ hvFp) (by rw [dist_comm]; exact (Finset.mem_filter.mp hv).2) with rfl | hqL
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp0_ch1)
                    · exact hFm'_to_F1 v (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inl (hF'q.symm ▸ hqL)))))
                  · exact hFm'_to_F1 v (hcompl' v (Finset.mem_filter.mp hv).1 hvW hvFp)
            · by_cases hxp : x = Fm.pCur
              · exact hFm'_to_F1 v (Finset.mem_union_right _ (by rwa [hF'pc, ← hxp]))
              · exact hFm'_to_F1 v (hcov'.hcov_inner x (hF'p ▸ hxF) (hF'pc ▸ hxp) hv)
    · intro v hvX hvNot hvProc
      by_cases hvq0 : v = ivQ C r 0
      · subst hvq0; exact Finset.mem_union_left _ hq0_ch1
      have hvNotW : v ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_union, not_or]
        simp only [Finset.mem_union, not_or, Nat.zero_add] at hvNot
        refine ⟨hvq0, ⟨⟨hvNot.1.1.1, fun hF => ?_⟩, hvNot.1.2⟩⟩
        rcases ((mem_runFutureSet_iff C r E 0).mp hF).2 with ⟨j, _, hj2, rfl⟩ | ⟨j, _, hj2, rfl⟩
        · by_cases hj : j = 1
          · subst hj; exact hvProc (hF1_proc ▸ Finset.mem_insert_self _ _)
          · exact hvNot.1.1.2 (ivP_mem_runFutureSet C r (E := E) (m := 1) (j := j) (by omega) hj2)
        · by_cases hj : j = 1
          · subst hj; exact hvProc (hF1_proc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hvNot.1.1.2 ((mem_runFutureSet_iff C r E 1).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
      have hcd := hcompl' v hvX hvNotW (fun h => hvProc (hF1_proc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF'p ▸ h)))))
      rcases Finset.mem_union.mp (hFm'_to_F1 v hcd) with hcd1 | hp'
      · exact hcd1
      · exact False.elim (hvNot (Finset.mem_union_right _ hp'))
    · intro v hv; rw [hnb_p1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp0_ch1)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq0_ch1)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · refine ⟨fun h => ?_, fun x hx hd => ?_⟩
      · rcases Finset.mem_insert.mp h with h0' | hxF
        · exact (ivQ_succ_dist_ge_one C r ctx.hT (j := 0) (by omega)).2 h0'.symm
        · exact hq1_sep.1 hxF
      · rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hq0_ch1
        · exact False.elim (hq1_sep.2 x hxF hd)
    · intro y hy hch
      rcases hF1_ch_mem y hch with rfl | rfl | hq' | ⟨hc', _⟩
      · exact (hWx0 _ hy).2.1 rfl
      · exact (hWx0 _ hy).1 rfl
      · exact (hqL_sep _ hq').2.2.2.2.2.2.2.1 _ hy rfl
      · exact hWx_notch y hy hc'
    · intro v hv hch
      rw [Nat.zero_add] at hv
      have hv0 : v ∈ runFutureSet C r E 0 := by
        rcases ((mem_runFutureSet_iff C r E 1).mp hv).2 with ⟨j, _, hj2, rfl⟩ | ⟨j, _, hj2, rfl⟩
        · exact ivP_mem_runFutureSet C r (E := E) (m := 0) (j := j) (by omega) hj2
        · exact (mem_runFutureSet_iff C r E 0).mpr ⟨((mem_runFutureSet_iff C r E 1).mp hv).1, Or.inr ⟨j, by omega, hj2, rfl⟩⟩
      rcases hF1_ch_mem v hch with rfl | rfl | hq' | ⟨hc', _⟩
      · rcases ((mem_runFutureSet_iff C r E 1).mp hv).2 with ⟨j, _, _, h⟩ | ⟨j, _, _, h⟩
        · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
        · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
      · rcases ((mem_runFutureSet_iff C r E 1).mp hv).2 with ⟨j, _, _, h⟩ | ⟨j, _, _, h⟩
        · exact (interval_p_p_dist_gt_one C r (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
        · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
      · exact (hqL_sep _ hq').2.2.2.2.2.2.2.2 hv
      · exact hfut_notch v hv0 hc'
    · refine Finset.disjoint_left.mpr fun x hx hxU => ?_
      rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hU.hp _ hxU 1 (by omega) (by omega) rfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact hU.hq _ hxU 1 (by omega) (by omega) rfl
        · rcases Finset.mem_insert.mp hxA with rfl | hxF
          · exact (hU0_pq _ hxU).2.1 rfl
          · exact Finset.disjoint_left.mp hU_init.1 hxF hxU
    · intro u hu hch
      rcases hF1_ch_mem u hch with rfl | rfl | hq' | ⟨hc', _⟩
      · exact (hU0_pq _ hu).2.1 rfl
      · exact (hU0_pq _ hu).1 rfl
      · exact hU_init.2.2 u hu hq'
      · exact hU_notch u hu hc'
    · refine Finset.disjoint_left.mpr fun u hu hd => ?_
      rcases mem_deferred_mr.mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
      · exact hU.hp _ hu 1 (by omega) (by omega) rfl
      · exact hU.hq _ hu 1 (by omega) (by omega) rfl
      · cases ht0
      · cases hs0
      · exact hU.hupper _ hu ⟨0, by omega⟩ (sub_leftSlot_mem ctx false pinR (by omega) hr0)
      · cases hrn0
    · intro x hx hna hxa
      rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd (Or.inl rfl) hna
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact absurd (Or.inr (Or.inl rfl)) hna
        · exact absurd hxA hxa
    · intro u hu hnot0
      exact Finset.mem_union_right _ (mem_insOpt_mr.mpr (Or.inl (sub_entryPending_diff_init ctx hsmall false pinR hsz hu hnot0)))
  have hq0_le2 : (subEffCol ctx false pinR 0).qExt ≤ 2 := by
    cases subEffCol ctx false pinR 0 <;> decide
  have hqb_or : (if ctx.subColState 0 = .st2 then 1 else 2) = 1 ∨
      (if ctx.subColState 0 = .st2 then 1 else 2) = 2 := by
    by_cases hc2 : ctx.subColState 0 = .st2 <;> simp [hc2]
  have hsound_pre : AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (subActivePending ctx false pinR 0)
      (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
        (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
        (if ctx.subColState 0 = .st2 then 1 else 2) pool) := by
    rw [subActivePending_zero, ← hpool_eq_eff _ _ _ _ hq0_le2 hqb_or]
    have hpool0 : PrefixPrepay.SoundPool10Pre F1 Fp.proc P
        (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
          (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
          (if ctx.subColState 0 = .st2 then 1 else 2) pool_eff) := by
      refine soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hpool_pre
      intro d hd
      exact init_pre_from_m1 hS_step hd Finset.Subset.rfl hP_sub_pre hPX
        (fun u hu => by
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          rw [hFp_pCur, hcov'.hpCur]
          exact (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).1)
        (Finset.disjoint_left.mpr fun u hu hx => by
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          change u ∈ F1.proc at hx; rw [hF1_proc] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact (sub_upper_not_adj_any_p ctx hsmall (k := 1) (by omega) hUj).2 rfl
          · rcases Finset.mem_insert.mp hx1 with rfl | hxA
            · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
            · exact hEsep.hpend_fresh u hu hxA)
    obtain ⟨d, hd, hs⟩ := hpool0
    refine AnchoredPrepay.SoundPool10Pre.of_initial (sub_pendingFrom_subset ctx false pinR 0) ⟨d, hd, ?_⟩
    intro kv hkv hgt
    obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hpaid, hsc⟩ := hs kv hkv hgt
    refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, hsc⟩
    intro x hx hxA u hu hdxu
    rcases Finset.mem_insert.mp hxA with rfl | hxF
    · exact False.elim (hpend_q0 u hu hdxu)
    · exact hpaid x hx (hFp_proc ▸ hF'p ▸ hxF) u hu hdxu
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc := by
    rw [hF1_proc]
    exact ownedBefore_insert C
      (ownedBefore_insert C
        (ownedBefore_insert C hown0
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
            interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) htri0⟩))
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
          interval_q_leftDeep hg ht hnm1 (j := 1) (by omega) htri1⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)⟩)
  exact ⟨F1, hEsep, hready, hwin, hown1, hsound_pre⟩

/-! ## Section 4: `em_out = 2` (`m1In`) Extraction Under `WinInv3V2` (`runWin_extract_m1In_v2`, `subRunWin_extract_m1In_v2`) -/

private lemma stepPbToEnd_cs_false_mr {d : DP13} {end_ext : Nat} {s' : State13}
    (hcs : ∀ s, NEG < d.get s → s.cs = false)
    (hgt : NEG < (stepPbToEnd end_ext d).get s') :
    s'.cs = false := by
  rw [stepPbToEnd, DP13.get_ofFn] at hgt
  set evalSB : State13 × Bool → Int := fun sb =>
    let (t, sc) := stepPbToEndEdge sb.1 (d.get sb.1) end_ext sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp_n⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt
  dsimp only [evalSB] at hgt
  set res := stepPbToEndEdge s (d.get s) end_ext xp_n with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt
  have hv_gt : NEG < d.get s := by
    by_contra hle; push Not at hle
    have : res.2 = NEG := by simp [hres_def, stepPbToEndEdge, hle]
    rw [this] at hgt; exact absurd hgt (lt_irrefl _)
  have hguard : (d.get s ≤ NEG || (s.xp && xp_n)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have : res.2 = NEG := by simp [hres_def, stepPbToEndEdge, ht]
    rw [this] at hgt; exact absurd hgt (lt_irrefl _)
  have hscf : s.cs = false := hcs s hv_gt
  have hres1 : res.1 =
      if !(s.ne || xp_n) then .empty
      else if xp_n then .on true s.cs
      else .off s.xp s.cq s.cs := by
    simp [hres_def, stepPbToEndEdge, hguard]
  rw [← hs'_eq, hres1, hscf]
  cases (s.ne || xp_n) <;> cases xp_n <;> rfl

/-- Zero-cost `eraseChargedRun` transport for `PrefixPrepay.SoundDP10Pre`. -/
private lemma soundDP10Pre_eraseChargedRun {M : MinimalCounterexample19_72}
    {F : RunFrontier M} {anchor pending : Finset Plane} {d : DP10}
    (Sw : Finset Plane) (hd : PrefixPrepay.SoundDP10Pre F anchor pending d) :
    PrefixPrepay.SoundDP10Pre (eraseChargedRun F Sw) anchor pending d := by
  classical
  intro kv hkv hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hsc⟩ :=
    hd kv hkv hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sw))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hbits, hxp, hxq, hxt,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun h => (hcq h).imp id (fun hp => hpre_sub hp),
    fun t ht h => (hct t ht h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcr u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcrn u hu h).imp id (fun hp => hpre_sub hp),
    fun x hxT hxA u huP hdx => hpre_sub (hpaid x hxT hxA u huP hdx), ?_⟩
  simpa [RunFrontier.penScorePre, eraseChargedRun, pre', openNb_inter_preSwap] using hsc

/-- **V2 Pool-Lifted `m1In` Exit (`outer_extractRunToM1In_v2_cov`):**
Allows `{m1ActualB C rM1}` to be excluded from `hqB_ext` by re-deferring `{m1ActualB C rM1}` via
`eraseChargedRun` when `dist S.qB (m1ActualB C rM1) = 1 ∧ m1ActualB C rM1 ∈ F.charged`, combining
`soundDP13_extractRunToFrontier_preSet_prepay` (for `s' ≠ .off true true true`) with
`soundM1In_extractRunToM1In_prepay` (for `s' = .off true true true`) to produce `M1InCovV2` and
`SoundPoolM1InV2 (m1ActualB C rM1)`. -/
theorem outer_extractRunToM1In_v2_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {anchor pending : Finset Plane} {P : List DP10}
    (rM1 : Fin (numIntervals C))
    (hM1 : IsM1Edge C rM1)
    (hrM1_idx : deg3Idx C rM1 = C.poly.next (C.poly.next i))
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    (hcov : PrefixPrepay.Coverage C F i pending)
    (hP : PrefixPrepay.SoundPool10Pre F anchor pending P)
    (S : PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false)
    (hpending_done : pending ⊆ F.charged ∪ runDeferred F ∪ insOpt S.sM ∅)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (deg3Idx C rM1)))
    (hpE_not_proc : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (deg3Idx C rM1) ≠ S.qB)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (deg3Idx C rM1)) = 1 → x = S.pB)
    (hpE_ext : unitNbs M.X (C.poly.v (deg3Idx C rM1)) ∩ S.nextFrontier.charged = ∅)
    (hqB_only_qM : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (hqB_no_closed :
      (∀ s, F.sPrev = some s → dist S.qB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist S.qB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist S.qB t ≠ 1))
    (hwB_not_proc : m1ActualB C rM1 ∉ S.nextFrontier.proc)
    (hwB_ne_sM : dist S.qB (m1ActualB C rM1) = 1 → S.sM ≠ some (m1ActualB C rM1))
    (hqB_ext : st_M_is_3 = false →
      ((unitNbs M.X S.qB ∩ (insOpt S.sM F.charged \ {m1ActualB C rM1})) ∪
        (S.sM.elim ∅ fun sm =>
          if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2)
    (hrNext_none : F.rNext = none)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB ∨ x = S.qB) →
      unitNbs M.X x ⊆
        insert (C.poly.v (deg3Idx C rM1)) (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪
          unitNbs M.X (C.poly.v (deg3Idx C rM1))) :
    ∃ FM : M1InFrontier M,
      FM.proc = insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc) ∧
      FM.charged ⊆ insert S.pB S.nextFrontier.charged ∧
      FM.pCur = C.poly.v (deg3Idx C rM1) ∧
      FM.qSel = S.qB ∧
      M1InCovV2 C FM rM1 ∧
      SoundPoolM1InV2 (m1ActualB C rM1) FM
        (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P) := by
  classical
  set wB := m1ActualB C rM1
  set pEnd := C.poly.v (deg3Idx C rM1)
  have hprev_E : C.poly.prev (deg3Idx C rM1) = C.poly.next i := by rw [hrM1_idx, C.poly.prev_next]
  have hd_pBpE : dist (C.poly.v (C.poly.next i)) pEnd = 1 := by
    have := C.edge_dist_one (C.poly.next i); rwa [← hrM1_idx] at this
  have hqB_dist_pE : dist S.qB pEnd = 1 := by
    rw [hqB_eq, dist_comm]; exact (qInt_dists hd_pBpE).2
  have hdpE_wB : dist pEnd wB ≠ 1 := (m1_actual_geometry hM1).2.2.1
  have hwB_X : wB ∈ M.X := (m1_actual_geometry hM1).2.1
  have hwB_ne_pE : wB ≠ pEnd := by
    have hwB_bd : wB ∈ bdIntNbs M.X C (deg3Idx C (cycNext (numIntervals_pos C) rM1)) :=
      (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1
    have hne_prev : wB ≠ C.poly.v (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) rM1))) :=
      (Finset.mem_erase.mp hwB_bd).1
    rwa [← m1_next_index hM1, C.poly.prev_next] at hne_prev
  have hwB_ne_qB : wB ≠ S.qB := fun he => by
    rw [← he, dist_comm] at hqB_dist_pE; exact hdpE_wB hqB_dist_pE
  by_cases hbad : dist S.qB wB = 1 ∧ wB ∈ F.charged
  · -- Re-defer `{wB}` via `eraseChargedRun F {wB}`!
    obtain ⟨hdqB_wB, hwB_chF⟩ := hbad
    have hwB_ne_sM0 : S.sM ≠ some wB := hwB_ne_sM hdqB_wB
    have hwB_ne_pB : wB ≠ S.pB := fun he => hwB_not_proc (he ▸ Finset.mem_insert_self _ _)
    have hwB_not_Fproc : wB ∉ F.proc := fun hx => hwB_not_proc (Finset.mem_insert_of_mem hx)
    have hwB_ne_pPrev : wB ≠ F.pPrev := fun he => hwB_not_Fproc (he ▸ F.hp_mem)
    have hwB_ne_qPrev : wB ≠ F.qPrev := fun he => hwB_not_Fproc (he ▸ F.hq_mem)
    have hwB_ne_tPrev : ∀ t0, F.tPrev = some t0 → wB ≠ t0 := fun t0 ht0 he =>
      hqB_no_closed.2.2 t0 ht0 (he ▸ hdqB_wB)
    have hwB_ne_sPrev : ∀ s0, F.sPrev = some s0 → wB ≠ s0 := fun s0 hs0 he =>
      hqB_no_closed.1 s0 hs0 (he ▸ hdqB_wB)
    have hwB_ne_rCur : ∀ r0, F.rCur = some r0 → wB ≠ r0 := fun r0 hr0 he =>
      hqB_no_closed.2.1 r0 hr0 (he ▸ hdqB_wB)
    let F_er := eraseChargedRun F {wB}
    have hpb_ch_er : extractPbCharged F_er S.sM false = extractPbCharged F S.sM false \ {wB} := by
      ext v
      unfold extractPbCharged
      change v ∈ insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur (insOpt S.sM (F.charged \ {wB})))))) ↔
        v ∈ insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur (insOpt S.sM F.charged))))) \ {wB}
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, mem_insOpt_mr]
      constructor
      · rintro (rfl | rfl | ht0 | hs0 | hr0 | hsm | ⟨hc, hne⟩)
        · exact ⟨Or.inl rfl, fun h => hwB_ne_pPrev h.symm⟩
        · exact ⟨Or.inr (Or.inl rfl), fun h => hwB_ne_qPrev h.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl ht0)), fun h => hwB_ne_tPrev _ ht0 h.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hs0))), fun h => hwB_ne_sPrev _ hs0 h.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0)))), fun h => hwB_ne_rCur _ hr0 h.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm))))), fun h => hwB_ne_sM0 (h ▸ hsm)⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))), hne⟩
      · rintro ⟨rfl | rfl | ht0 | hs0 | hr0 | hsm | hc, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ht0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hne⟩)))))
    let S_er : PrepayExtractPbStep F_er anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false :=
      { pB := S.pB
        qB := S.qB
        sM := S.sM
        hpB_X := S.hpB_X
        hqB_X := S.hqB_X
        hs_eq := S.hs_eq
        hr_eq := S.hr_eq
        ht_eq := S.ht_eq
        hsM_eq := S.hsM_eq
        hpB_fresh := ⟨S.hpB_fresh.1, fun h => S.hpB_fresh.2 (by rw [hpb_ch_er] at h; exact (Finset.mem_sdiff.mp h).1)⟩
        hpB_only_pq := S.hpB_only_pq
        hpB_ext := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hpB_e := Finset.eq_empty_iff_forall_notMem.mp S.hpB_ext
          exact hpB_e v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1).1,
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2⟩⟩)
        hpB_no_closed := S.hpB_no_closed
        hqB_fresh := ⟨S.hqB_fresh.1, fun h => S.hqB_fresh.2 (by rw [hpb_ch_er] at h; exact (Finset.mem_sdiff.mp h).1)⟩
        hqB_only_qMpB := S.hqB_only_qMpB
        hsM_spec := fun sm hsm => by
          have hs := S.hsM_spec sm hsm
          refine ⟨hs.1, hs.2.1, hs.2.2.1, fun x hx hd => ?_⟩
          rcases hs.2.2.2 x hx hd with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h3,
              Finset.notMem_singleton.mpr (fun he => hwB_ne_sM0 (he ▸ hsm))⟩)))
          · exact Or.inr (Or.inr (Or.inr h4)) }
    have hSer_proc : S_er.nextFrontier.proc = S.nextFrontier.proc := rfl
    have hSer_ch : S_er.nextFrontier.charged = S.nextFrontier.charged \ {wB} := hpb_ch_er
    have hwB_in_chS : wB ∈ S.nextFrontier.charged := by
      change wB ∈ extractPbCharged F S.sM false
      unfold extractPbCharged
      simp [mem_insOpt_mr, hwB_chF]
    let FM_er : M1InFrontier M :=
      { proc := insert S.qB (insert pEnd S.nextFrontier.proc)
        hproc_sub := Finset.insert_subset S.hqB_X
          (Finset.insert_subset (C.mem_X (deg3Idx C rM1)) S.nextFrontier.hproc_sub)
        charged := insert S.pB S_er.nextFrontier.charged
        hcharged_sub := Finset.insert_subset S.hpB_X S_er.nextFrontier.hcharged_sub
        pCur := pEnd
        qSel := S.qB
        hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        hq_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert, hSer_ch]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), fun h => hpE_not_ch (Finset.mem_sdiff.mp h).1⟩
        hq_not_ch := by
          rw [Finset.mem_insert, hSer_ch]; push Not
          exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), fun h => S.hqB_fresh.2 (Finset.mem_sdiff.mp h).1⟩
        hqp_ne := hpE_ne_qB.symm }
    have hqB_ext_er : st_M_is_3 = false →
        ((unitNbs M.X S_er.qB ∩ insOpt S_er.sM F_er.charged) ∪
          (S_er.sM.elim ∅ fun sm =>
            if dist S_er.qB sm = 1 ∨ sm ∈ F_er.charged ∨ (∀ t0, F_er.tPrev = some t0 → dist t0 sm ≠ 1)
            then ∅ else {sm})).card ≤ 2 := by
      intro h3
      refine (Finset.card_le_card ?_).trans (hqB_ext h3)
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, ?_⟩)
        rcases mem_insOpt_mr.mp (Finset.mem_inter.mp h1).2 with hsm | hc
        · exact Finset.mem_sdiff.mpr ⟨mem_insOpt_mr.mpr (Or.inl hsm),
            Finset.notMem_singleton.mpr (fun he => hwB_ne_sM0 (he ▸ hsm))⟩
        · obtain ⟨hcF, hne⟩ := Finset.mem_sdiff.mp hc
          exact Finset.mem_sdiff.mpr ⟨mem_insOpt_mr.mpr (Or.inr hcF), hne⟩
      · refine Finset.mem_union_right _ ?_
        have htP : F_er.tPrev = F.tPrev := rfl
        dsimp only [S_er] at h2 ⊢
        rw [htP] at h2
        cases hs : S.sM with
        | none =>
          rw [hs] at h2; exact h2
        | some sm =>
          rw [hs] at h2
          simp only [Option.elim_some] at h2 ⊢
          have hsm_iff : sm ∈ F_er.charged ↔ sm ∈ F.charged :=
            ⟨fun h => (Finset.mem_sdiff.mp h).1,
             fun h => Finset.mem_sdiff.mpr ⟨h, Finset.notMem_singleton.mpr (fun he => hwB_ne_sM0 (he ▸ hs))⟩⟩
          simpa only [hsm_iff] using h2
    -- Prove `SoundM1InV2 wB FM_er (extractRunToM1In ... d)` for each `d` satisfying `SoundDP10Pre F`:
    have hsound_d : ∀ d, PrefixPrepay.SoundDP10Pre F anchor pending d →
        SoundM1InV2 wB FM_er (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d) := by
      intro d hd
      have hA_pre := soundDP13_extractRunToFrontier_preSet_prepay S pEnd {wB}
        (Finset.singleton_subset_iff.mpr hwB_in_chS)
        (C.mem_X (deg3Idx C rM1)) hpE_not_proc hpE_not_ch hpE_ne_qB (fun _ h => by cases h)
        hpE_only_pB
        (show (unitNbs M.X pEnd ∩ (S.nextFrontier.charged \ {wB})).card ≤ 0 by
          refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)
          rw [Finset.eq_empty_iff_forall_notMem] at hpE_ext ⊢
          exact fun v hv => hpE_ext v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1⟩))
        (fun _ h => by cases h) hd
      have hM_er := soundM1In_extractRunToM1In_prepay S_er pEnd
        (C.mem_X (deg3Idx C rM1)) hpE_not_proc
        (fun h => hpE_not_ch (by rw [hSer_ch] at h; exact (Finset.mem_sdiff.mp h).1))
        hpE_ne_qB hpE_only_pB
        (by
          rw [Finset.eq_empty_iff_forall_notMem] at hpE_ext ⊢
          exact fun v hv => hpE_ext v (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
            by have h2 := (Finset.mem_inter.mp hv).2; rw [hSer_ch] at h2; exact (Finset.mem_sdiff.mp h2).1⟩))
        hqB_only_qM hqB_dist_pE hqB_no_closed hqB_ext_er
        (soundDP10Pre_eraseChargedRun {wB} hd)
      set dA := extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d
      set scB := extractRunM1BranchBScore M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 d
      intro s' hgt
      by_cases hst : (s' == .off true true true) = true
      · have hs'_eq : s' = .off true true true := eq_of_beq hst
        subst hs'_eq
        obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, hsc⟩ := hM_er (.off true true true) hgt
        refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, fun _ hq_not => ?_, hsc⟩
        exact False.elim (hq_not (h7.mpr rfl))
      · have hst_f : (s' == .off true true true) = false := Bool.eq_false_iff.mpr hst
        have hget_eq : (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d).get s' = dA.get s' := by
          rw [DPBridge.extractRunToM1In, DP13.get_ofFn]
          change (if s' == .off true true true then max (dA.get s') scB else dA.get s') = dA.get s'
          simp [hst_f]
        rw [hget_eq] at hgt ⊢
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, _, hwPre, hsc⟩ := hA_pre s' hgt
        have hcs_f : s'.cs = false := stepPbToEnd_cs_false_mr (fun s hs => extractRunToPb_cs_false hs) hgt
        have hqB_not_T : S.qB ∉ T := by
          intro hmem
          rcases Finset.mem_insert.mp (hsub hmem) with heq | hmem2
          · exact hpE_ne_qB heq.symm
          · exact S.hqB_fresh.1 hmem2
        refine ⟨T, pre, hsub.trans (Finset.subset_insert _ _), hpre, hind, hne, hxp, hcp,
          by simp [FM_er, hqB_not_T, hcs_f], hcq S.qB rfl, ?_, ?_⟩
        · intro _ _ hnb
          refine hwPre wB (Finset.mem_singleton_self _) ?_
          obtain ⟨_, hw_not_T, x, hxT, hdx⟩ := Finset.mem_filter.mp hnb
          have hx_ne : x ≠ pEnd := fun he => hdpE_wB (he ▸ hdx)
          exact Finset.mem_filter.mpr ⟨hwB_X, fun h => hw_not_T (Finset.mem_erase.mp h).2,
            x, Finset.mem_erase.mpr ⟨hx_ne, hxT⟩, hdx⟩
        · simpa only [Frontier.penScorePre, FM_er, hSer_ch] using hsc
    have hPM : SoundPoolM1InV2 wB FM_er
        (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P) :=
      soundPool_paretoMap (leB := DP13.leBool)
        (fun _ _ hle hs => SoundM1InV2.mono_leBool hle hs)
        hsound_d hP
    -- `M1InCovV2` from un-erased coverage:
    have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev
        (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur (insOpt S.sM F.charged))))) →
        w ∈ FM_er.charged ∨ w = wB := by
      intro w hw
      by_cases he : w = wB
      · exact Or.inr he
      · left
        refine Finset.mem_insert_of_mem ?_
        rw [hSer_ch]
        refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr he⟩
        change w ∈ extractPbCharged F S.sM false
        simpa [extractPbCharged] using hw
    have hfold_cov : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt S.sM ∅ →
        v ∈ insert FM_er.pCur (insert FM_er.qSel FM_er.charged) ∪ unitNbs M.X FM_er.pCur ∪ {wB} := by
      intro v hv
      have hmem : v ∈ FM_er.charged ∨ v = wB := by
        rcases Finset.mem_union.mp hv with hcd | hsm
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact hch_old v (by simp [mem_insOpt_mr, hc])
          · rcases mem_deferred_mr.mp hd with rfl | rfl | ht | hs | hr | hrn
            · exact hch_old _ (by simp [mem_insOpt_mr])
            · exact hch_old _ (by simp [mem_insOpt_mr])
            · exact hch_old _ (by simp [mem_insOpt_mr, ht])
            · exact hch_old _ (by simp [mem_insOpt_mr, hs])
            · exact hch_old _ (by simp [mem_insOpt_mr, hr])
            · rw [hrNext_none] at hrn; cases hrn
        · rcases mem_insOpt_mr.mp hsm with hs | h0
          · exact hch_old v (by simp [mem_insOpt_mr, hs])
          · cases h0
      rcases hmem with hc | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hlift_un : ∀ v,
        v ∈ insert pEnd (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪ unitNbs M.X pEnd →
        v ∈ insert FM_er.pCur (insert FM_er.qSel FM_er.charged) ∪ unitNbs M.X FM_er.pCur ∪ {wB} := by
      intro v hv
      rcases Finset.mem_union.mp hv with hL | hR
      · rcases Finset.mem_insert.mp hL with rfl | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · rcases Finset.mem_insert.mp h2 with rfl | hcS
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            · by_cases he : v = wB
              · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (by rw [hSer_ch]; exact Finset.mem_sdiff.mpr ⟨hcS, Finset.notMem_singleton.mpr he⟩)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
    refine ⟨FM_er, rfl, Finset.insert_subset_insert _ (by rw [hSer_ch]; exact Finset.sdiff_subset),
      rfl, rfl, ⟨rfl, ?_, ?_, ?_⟩, hPM⟩
    · rw [hprev_E, ← hpB_eq]; exact Finset.mem_insert_self _ _
    · rw [hprev_E]; exact ⟨htri_end, hqB_eq⟩
    · intro x hx hne v hv
      have hx_cases : x = S.qB ∨ x = S.pB ∨ x ∈ F.proc := by
        have hm : x ∈ insert S.qB (insert FM_er.pCur (insert S.pB F.proc)) := hx
        rcases Finset.mem_insert.mp hm with rfl | hm1
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hm1 with h | hm2
          · exact absurd h hne
          · exact Or.inr (Finset.mem_insert.mp hm2)
      rcases hx_cases with rfl | rfl | hx_old
      · exact hlift_un v (hact_cov S.qB (Or.inr (Or.inr rfl)) hv)
      · exact hlift_un v (hact_cov S.pB (Or.inr (Or.inl rfl)) hv)
      · by_cases hact : runIsActive F x
        · exact hlift_un v (hact_cov x (Or.inl hact) hv)
        · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hcd | hpend
          · exact hfold_cov v (Finset.mem_union_left _ hcd)
          · exact hfold_cov v (hpending_done hpend)
  · -- `¬ (dist S.qB wB = 1 ∧ wB ∈ F.charged)`: un-erased `outer_extractRunToM1In_prepay_cov` applies directly!
    have hqB_ext_un : st_M_is_3 = false →
        ((unitNbs M.X S.qB ∩ insOpt S.sM F.charged) ∪
          (S.sM.elim ∅ fun sm =>
            if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
            then ∅ else {sm})).card ≤ 2 := by
      intro h3
      refine (Finset.card_le_card ?_).trans (hqB_ext h3)
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, ?_⟩)
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h1).2, Finset.notMem_singleton.mpr ?_⟩
        intro he; subst he
        have hd1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        rcases mem_insOpt_mr.mp (Finset.mem_inter.mp h1).2 with hsm | hcF
        · exact hwB_ne_sM hd1 hsm
        · exact hbad ⟨hd1, hcF⟩
      · exact Finset.mem_union_right _ h2
    obtain ⟨FM, hprocM, hchM, hpM, hqM, hcovM, hPM⟩ :=
      outer_extractRunToM1In_prepay_cov C rM1 hrM1_idx hcov hP S hpending_done
        hpB_eq htri_end hqB_eq hpE_not_proc hpE_not_ch hpE_ne_qB hpE_only_pB hpE_ext
        hqB_only_qM hqB_no_closed hqB_ext_un hrNext_none hact_cov
    -- Upgrade `SoundPoolM1In` to `SoundPoolM1InV2` using `M1InCov`:
    obtain ⟨dM, hdM_mem, hsdM⟩ := hPM
    have hsdM_v2 : SoundM1InV2 wB FM dM := by
      intro s' hgt
      obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, hsc⟩ := hsdM s' hgt
      refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, fun hw_nch _ hnb => ?_, hsc⟩
      exfalso
      obtain ⟨_, _, x, hxT, hdx⟩ := Finset.mem_filter.mp hnb
      have hx_ne : x ≠ FM.pCur := fun he => hdpE_wB (by rw [he, hpM] at hdx; exact hdx)
      have hv_cov := hcovM.hcov_inner x (h1 hxT) hx_ne (Finset.mem_filter.mpr ⟨hwB_X, hdx⟩)
      rcases Finset.mem_union.mp hv_cov with hL | hR
      · rcases Finset.mem_insert.mp hL with he | hL1
        · exact hwB_ne_pE (he.trans hpM)
        · rcases Finset.mem_insert.mp hL1 with he | hc
          · exact hwB_ne_qB (he.trans hqM)
          · exact hw_nch hc
      · exact hdpE_wB (by have hR2 := (Finset.mem_filter.mp hR).2; rwa [hpM] at hR2)
    exact ⟨FM, hprocM, hchM.le, hpM, hqM, M1InCov.toV2 hcovM, ⟨dM, hdM_mem, hsdM_v2⟩⟩

/-- Close `M1InCovV2` + `SoundPoolM1InV2` + `pNext ∉ Fmi.charged` directly into `WinInv3V2` (`em_out = 2`). -/
theorem winInv3V2_finish_nonM1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (htL_true : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {Fmi : M1InFrontier M} {P_out : List DP13} {pid_out : Nat}
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) Fmi.proc)
    (hpNext_not_ch : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) ∉ Fmi.charged)
    (hmcov1 : M1InCovV2 C Fmi (cycShift (numIntervals_pos C) r0 (t + 1)))
    (hP1 : SoundPoolM1InV2 (m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) Fmi P_out) :
    JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.m1In Fmi) ∧
    SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1In Fmi) (.std P_out) ∧
    WinInv3V2 C nodeGeom r0 rule pid_out 2 (t + 1) (.m1In Fmi) := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let b1 := blockOf rule.la (t + 1)
  let r := cycShift (numIntervals_pos C) r0 t
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  have hb_lt : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hb1_eq : b1 = b + 1 := blockOf_succ rule.la t
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hwin : WinInvV2 C nodeGeom r0 rule (t + 1) (.m1In Fmi) :=
    { hown := hown1
      hch_disj := fun h => absurd rfl (h Fmi)
      hstd := fun _ h => nomatch h
      hm1 := fun _ h => nomatch h
      hm1In := fun Fmi' hEq => by
        cases hEq
        refine ⟨⟨ht1, hm1_next⟩, hpNext_not_ch, ?_⟩
        have hbl : b1 - 1 < blocks.length := by omega
        have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
        have hsh_b1 : shiftVert C i₀ (off b1) = iNext := shiftVert_winOffExt_blockOf C r0 (by omega)
        have hstep : off b1 = off b + intLen C r := by rw [hb1_eq]; exact winOffExt_blockOf_succ C r0 ht
        have hpos := intLen_pos C r
        have hprev_eq : C.poly.prev iNext = shiftVert C i₀ (off b1 - 1) := by
          have h1 := shiftVert_next C i₀ (off b1 - 1)
          rw [show off b1 - 1 + 1 = off b1 by omega, hsh_b1] at h1; rw [← h1, C.poly.prev_next]
        refine ⟨by omega, hbl, ?_⟩
        change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'hbl) .q0 Fmi.qSel
        rw [hmcov1.hq_tri.2, hge]
        change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b]'hb_lt) .q0
          (qInt (C.poly.v (C.poly.prev iNext)) (C.poly.v iNext))
        rw [hprev_eq, ← hsh_b1, show b1 - 1 = b by omega]
        exact LeftEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact htL_true)) }
  exact ⟨⟨hmcov1, rfl⟩, hP1,
    { hinv := hwin
      hs_of_ne1 := fun _ _ h => nomatch h
      hs_first := fun _ _ h => nomatch h
      hm1In_iff := ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => ⟨Fmi, rfl⟩⟩
      hs_shared := fun _ => trivial
      hm1_qLeft_em2 := fun _ h => nomatch h }⟩

private lemma runWin_active_nbs_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r)
    {anchor initialCharged Wx U : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (Esep : RunEntrySeparation C r anchor initialCharged)
    (H : RunEndLayout C r anchor initialCharged m F)
    (W : RunWinInv C r (intLen C r) m Wx U anchor F)
    (hWx : RunWxSep C r (intLen C r) Wx) (hU : RunUSep C r (intLen C r) U)
    (hmE : m + 2 = intLen C r)
    (sM : Option Plane)
    (hpend_done : entryPending C r ⊆ F.charged ∪ runDeferred F ∪ insOpt sM ∅)
    {x v : Plane} (hx : runIsActive F x ∨ x = ivP C r (m + 1) ∨ x = ivQ C r (m + 1))
    (hv : v ∈ unitNbs M.X x) :
    v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ ∨
    v = ivP C r (m + 1) ∨ v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨
    (x = ivQ C r (m + 1) ∧ (v ∈ Wx ∨ v ∈ U)) := by
  classical
  have hm : 1 ≤ m := H.hm
  have htriM : isTriEdge M.X C (intVert C r m) := hS.htri m (by omega)
  have htriB : isTriEdge M.X C (intVert C r (m + 1)) := hS.htri (m + 1) (by omega)
  have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
  have hdv : dist x v = 1 := (Finset.mem_filter.mp hv).2
  have hcompl_or : ∀ w ∈ M.X, w ∉ Wx → w ∉ runFutureSet C r (intLen C r) m →
      w ∉ U → w ∉ entryPending C r → w ∉ F.proc →
      w ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ := fun w hwX hwW hwF hwU hwE hwP =>
    Finset.mem_union_left _ (W.hcompl w hwX (by simp [hwW, hwF, hwU, hwE]) hwP)
  have hact_mem : ∀ w, runIsActive F w → w ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ := fun w ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (by
      rcases ha with rfl | rfl | ht0
      · exact mem_deferred_mr.mpr (Or.inl rfl)
      · exact mem_deferred_mr.mpr (Or.inr (Or.inl rfl))
      · exact mem_deferred_mr.mpr (Or.inr (Or.inr (Or.inl ht0)))))
  rcases hx with (rfl | rfl | ht0) | rfl | rfl
  · have hm_sub : m = m - 1 + 1 := by omega
    have hpv : C.poly.prev (intVert C r m) = intVert C r (m - 1) := by
      conv_lhs => rw [hm_sub]; exact prev_intVert_succ C r (m - 1)
    have hnb : unitNbs M.X (ivP C r m) = {ivP C r (m - 1), ivP C r (m + 1), ivQ C r (m - 1), ivQ C r m} := by
      have hh := (deg4_tri_tri_unitNbs C (intVert C r m) (hS.hdeg m hm (by omega))
        (by rw [hpv]; exact hS.htri (m - 1) (by omega)) htriM).2.2.2.2.2.2.2
      rw [hpv, next_intVert] at hh; simpa only [ivP, ivQ, show m - 1 + 1 = m by omega] using hh
    rw [H.hp, hnb] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have hp2 : ivP C r (m - 1) ∈ F.charged := by have h := W.hcov.hpPrev2_ch; rw [hpv] at h; exact h
      exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hp2))
    · exact Or.inr (Or.inl rfl)
    · by_cases hm1 : m = 1
      · subst hm1; exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ W.hq0_ch))
      · by_cases hvP : ivQ C r (m - 1) ∈ F.proc
        · by_cases hact : runIsActive F (ivQ C r (m - 1))
          · exact Or.inl (hact_mem _ hact)
          · have hna : ivQ C r (m - 1) ∉ anchor := by
              rcases (show 2 ≤ m - 1 ∨ m - 1 = 1 by omega) with h2 | h1
              · exact (Esep.q (m - 1) h2 (by omega)).1
              · rw [h1]; exact W.hq1_anchor.1
            exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch _ hvP hact hna)))
        · refine Or.inl (hcompl_or _ (ivQ_mem_X C r (hS.htri (m - 1) (by omega)))
            (fun hW => (hWx.hq _ hW (m - 1) (by omega)).2 rfl) ?_
            (fun hUu => hU.hq _ hUu (m - 1) (by omega) rfl) ?_ hvP)
          · intro hF
            rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hF).2 with ⟨k, _, hk2, he⟩ | ⟨k, _, hk2, he⟩
            · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m - 1) (j₂ := k) (by omega) hk2).2.2 he
            · exact (interval_q_q_dist_gt_one C r hS.hT (j₁ := m - 1) (j₂ := k) (by omega) hk2).2.2 he
          · intro hE'; obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper _ hE'
            exact upper_ne_q hS hj hjD (by omega) hU' rfl
    · exact Or.inl (hact_mem _ (Or.inr (Or.inl H.hq.symm)))
  · rw [H.hq] at hdv
    by_cases hvE : v ∈ entryPending C r
    · exact Or.inl (hpend_done hvE)
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.hq v hvW m (by omega)).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim (hU.hq_adj v hvU m (by omega) hdv)
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) m
    · rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hvF).2 with ⟨k, _, hk2, rfl⟩ | ⟨k, _, _, rfl⟩
      · by_cases hk : k = m + 1
        · subst hk; exact Or.inr (Or.inl rfl)
        · exact False.elim ((interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := k) (by omega) hk2).2.1 hdv)
      · have hk : k = m + 1 := by omega
        subst hk; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact Or.inl (hact_mem v hact)
      · by_cases hvA : v ∈ anchor
        · by_cases hm1 : m = 1
          · have hvq0 : v = ivQ C r 0 := W.hq1_anchor.2 v hvA (by rw [dist_comm, ← hm1]; exact hdv)
            exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (hvq0 ▸ W.hq0_ch)))
          · exact False.elim ((Esep.q m (by omega) (by omega)).2.2 v hvA (by rw [dist_comm]; exact hdv))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA)))
    · exact Or.inl (hcompl_or v hvX hvW hvF hvU hvE hvP)
  · obtain ⟨hm2, hmt, rfl⟩ := H.provenance x ht0
    by_cases hvE : v ∈ entryPending C r
    · exact Or.inl (hpend_done hvE)
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.ht v hvW (m - 1) (by omega) (by omega) hmt).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim ((hU.ht v hvU (m - 1) (by omega) (by omega) hmt).2 hdv)
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) m
    · rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hvF).2 with ⟨k, _, hk2, rfl⟩ | ⟨k, _, hk2, rfl⟩
      · exact False.elim ((merged_far_p hS (j := m - 1) (i := k) (by omega) hk2 hmt).1 hdv)
      · exact False.elim ((merged_far_q hS (j := m - 1) (i := k) (by omega) hk2 hmt).1 hdv)
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact Or.inl (hact_mem v hact)
      · by_cases hvA : v ∈ anchor
        · exact False.elim ((Esep.t (m - 1) (by omega) (by omega) hmt).2.2 v hvA (by rw [dist_comm]; exact hdv))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA)))
    · exact Or.inl (hcompl_or v hvX hvW hvF hvU hvE hvP)
  · have hnbB : unitNbs M.X (ivP C r (m + 1)) = {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
        (by rw [prev_intVert_succ]; exact htriM) htriB).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh; exact hh
    rw [hnbB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl (hact_mem _ (Or.inl H.hp.symm))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (hact_mem _ (Or.inr (Or.inl H.hq.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · by_cases hvE : v ∈ entryPending C r
    · exact Or.inl (hpend_done hvE)
    by_cases hvW : v ∈ Wx
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hvW⟩)))
    by_cases hvU : v ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr hvU⟩)))
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) m
    · rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hvF).2 with ⟨k, _, _, rfl⟩ | ⟨k, _, _, rfl⟩
      · rcases (show k = m + 1 ∨ k = m + 2 by omega) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hk : k = m + 1 := by omega
        subst hk; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact Or.inl (hact_mem v hact)
      · by_cases hvA : v ∈ anchor
        · exact False.elim ((Esep.q (m + 1) (by omega) (by omega)).2.2 v hvA (by rw [dist_comm]; exact hdv))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA)))
    · exact Or.inl (hcompl_or v hvX hvW hvF hvU hvE hvP)

private lemma ownedBefore_next_m1ActualB_notMem {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {proc : Finset Plane}
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) proc) :
    m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1)) ∉ proc := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b1 := blockOf rule.la (t + 1)
  let rM1 := cycShift (numIntervals_pos C) r0 (t + 1)
  let iNext2 := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 2))
  have hl1 : intLen C rM1 = 1 := (hg.hmatch (t + 1) ht1).2.2.2.2.1 hm1_next
  have hnt : ¬ isTriEdge M.X C (deg3Idx C rM1) := (hg.hm1_nt (t + 1) ht1 hm1_next).2.2
  have hb1_lt : b1 < blocks.length := blockOf_lt_length nodeGeom ht1
  have hb2_eq : blockOf rule.la (t + 2) = b1 + 1 := blockOf_succ rule.la (t + 1)
  have hstep_b1 : off (b1 + 1) = off b1 + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht1
    rwa [hl1] at this
  have hnext_rM1 : cycNext (numIntervals_pos C) rM1 = cycShift (numIntervals_pos C) r0 (t + 2) := by
    dsimp only [rM1]; rw [cycNext_eq_cycShift_one, cycShift_add]
  have hiB_eq : deg3Idx C (cycNext (numIntervals_pos C) rM1) = iNext2 := congrArg (deg3Idx C) hnext_rM1
  have hwB_bd : m1ActualB C rM1 ∈ bdIntNbs M.X C iNext2 := by
    rw [← hiB_eq]; exact (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1
  have hwB_nb : m1ActualB C rM1 ∈ unitNbs M.X (C.poly.v iNext2) :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_bd).2).2
  have hwB_ne_pPrev : m1ActualB C rM1 ≠ C.poly.v (C.poly.prev iNext2) :=
    (Finset.mem_erase.mp hwB_bd).1
  have hown2 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 2)) proc := by
    rw [hb2_eq]; intro x hx
    rcases hown x hx with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
    · right; refine ⟨b1, Nat.lt_succ_self _, hb1_lt, .p1, ?_⟩
      change LeftEndpoint C i₀ (off b1) (off (b1 + 1)) (blocks[b1]'hb1_lt) .p1 (C.poly.v (shiftVert C i₀ (off b1)))
      rw [← show off (b1 + 1) - 1 = off b1 by omega]; exact LeftEndpoint.p1 (by omega)
    · right; exact ⟨i0, by omega, hbl0, kL0, hx0⟩
  exact ownedBefore_m1_nb_notMem_proc hg hcf (t := t + 2) (by omega) (by omega)
    (by simpa [rM1] using hl1) (by simpa [rM1] using hnt) hown2 hwB_nb hwB_ne_pPrev

private lemma v10LeftSlot_not_next_end_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : v10LeftSlot C r j = some u)
    (hcard_ge2_if1 : j = 1 → 2 ≤ (v10Upper C r 1).card) :
    dist (ivQ C r (j + 1)) u ≠ 1 := by
  classical
  intro hd
  have hL : (v10ColState C r j).hasL = true := by rw [← v10LeftSlot_isSome, hu]; rfl
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj hend (v10_positive_of_slot (Or.inl hL))
  have hl : A.l = u := by simpa [v10LeftSlot, hL, v10LeftPoint, hA] using hu
  rw [← hl] at hd
  have he := (upper_adj_next_iff hS hj hend A.hl).mp hd
  have ht : MergedAt C r j := ⟨he ▸ apexUpper_mem_X A.hl,
    fun hn => upper_ne_p hS hj hend (by omega) A.hl (he.trans hn)⟩
  have hR : (v10ColState C r j).hasR = true := by
    have hmem : mergedApex C r j ∈ v10Upper C r j := he ▸ A.hl
    have hpos : 0 < (v10Upper C r j).card := Finset.Nonempty.card_pos ⟨_, hmem⟩
    by_cases hcard : 2 ≤ (v10Upper C r j).card
    · unfold v10ColState; split_ifs <;> simp_all [V10ColState.hasR]
    · have hj2 : 2 ≤ j := by
        by_contra hlt; have hj1 : j = 1 := by omega
        subst hj1; exact hcard (hcard_ge2_if1 rfl)
      have hc1 : (v10Upper C r j).card = 1 := by omega
      have hprev : mergedApex C r (j - 1) ∈ v10Upper C r j := by
        unfold v10ColState at hL; split_ifs at hL <;> simp_all [V10ColState.hasL]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have heq : mergedApex C r (j - 1) = mergedApex C r j :=
        (Finset.mem_singleton.mp (hw ▸ hprev)).trans (Finset.mem_singleton.mp (hw ▸ hmem)).symm
      have hmt0 : MergedAt C r (j - 1) := ⟨apexUpper_mem_X hprev,
        fun hn => upper_ne_p hS hj hend (k := j) (by omega) hprev (by simpa only [show j - 1 + 1 = j by omega] using hn)⟩
      exact False.elim ((merged_far_q hS (j := j - 1) (i := j + 1) (by omega) (by omega) hmt0).1
        (by rw [heq, dist_comm]; exact OuterV10Geom.mergedApex_dist_right C r j))
  have hne := A.sl_ne hS (by omega) (v10_both_slots_card hS hj hend hL hR)
  exact hne ((A.right_merge_all hS hj hend ht).trans he.symm)

/-- **V2 Clean-Run `m1In` Exit (`runWin_extract_m1In_v2`):**
Replaces the raw `(unitNbs ...).card ≤ 2` hypothesis of `runWin_extract_m1In_winInv3` with the
exact `em_out = 2` (`m1_sel`) reservation `(cornerUpperL_gen C r m).card ≤ 2` + `m1Delta ≤ π / 3`! -/
theorem runWin_extract_m1In_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (hdm_next : m1Delta C (cycShift (numIntervals_pos C) r0 (t + 1)) ≤ Real.pi / 3)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M} {P : List DP10} {pid_out : ℕ}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunEndLayout C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged m F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) m
      (cleanWx C nodeGeom r0 rule t) ∅ anchor F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hmE : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (sM : Option Plane)
    (hsM_sub : ∀ sm, sM = some sm → v10RightSlot C (cycShift (numIntervals_pos C) r0 t) m = some sm)
    (hpend_done : entryPending C (cycShift (numIntervals_pos C) r0 t) ⊆
      F.charged ∪ runDeferred F ∪ insOpt sM ∅)
    (hP : PrefixPrepay.SoundPool10Pre F anchor (entryPending C (cycShift (numIntervals_pos C) r0 t)) P)
    (M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex))
    (hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex))
    (ht_eq : F.tPrev.isSome = true → t_Mm1_ex = true)
    (hst3 : sM.isSome = true → st_M_is_3 = (v10ColState C (cycShift (numIntervals_pos C) r0 t) m).is3)
    (hqB_corner : st_M_is_3 = false →
      let r := cycShift (numIntervals_pos C) r0 t
      (cornerUpperL_gen C r (intLen C r - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r (intLen C r - 3)).card ≤ 2 ∧
        ∀ sm, sM = some sm → dist (ivQ C r (m + 1)) sm = 1)) :
    ∃ Fmi' : M1InFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.m1In Fmi') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M t_Mm1_ex st_M_is_3 P)) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 2 (t + 1) (.m1In Fmi') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set rM1 := cycShift (numIntervals_pos C) r0 (t + 1)
  set Wx := cleanWx C nodeGeom r0 rule t
  have hm : 1 ≤ m := H.hm
  have hend : 3 ≤ intLen C r := by omega
  have hrM1_next : cycNext (numIntervals_pos C) r = rM1 := by
    dsimp only [r, rM1]; rw [cycNext_eq_cycShift_one, cycShift_add]
  have hM1_edge : IsM1Edge C rM1 :=
    ⟨(hg.hmatch (t + 1) ht1).2.2.2.2.1 hm1_next, (hg.hm1_nt (t + 1) ht1 hm1_next).2.2⟩
  have hWx : RunWxSep C r (intLen C r) Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hlast : intVert C r (m + 2) = deg3Idx C rM1 := by
    rw [← hrM1_next, hmE]; exact intVert_last C r
  have htriB : isTriEdge M.X C (intVert C r (m + 1)) := hS.htri (m + 1) (by omega)
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C r (m + 2))) := by rw [prev_intVert_succ]; exact htriB
  have hdegE : (unitNbs M.X (ivP C r (m + 2))).card = 3 := by
    show (unitNbs M.X (C.poly.v (intVert C r (m + 2)))).card = 3; rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C r (m + 2)) = {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)} := by
    have hh := (deg3_unitNbs_of_tri_in C (intVert C r (m + 2)) hdegE htriE).2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh; exact hh
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [hrM1_next, ← hlast]; exact htriE
  obtain ⟨⟨S, hSpB, hSqB, hSsM⟩⟩ := runWin_build_extractStep hS Esep H hmE sM hsM_sub M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex
    st_M_is_3 false hs_eq hr_eq ht_eq hst3
  have hpE_not_proc : ivP C r (m + 2) ∉ S.nextFrontier.proc := by
    intro hx; rcases Finset.mem_insert.mp hx with he | hxF
    · rw [hSpB] at he
      have hd := C.edge_dist_one (intVert C r (m + 1))
      rw [next_intVert, show m + 1 + 1 = m + 2 by omega] at hd
      change dist (ivP C r (m + 1)) (ivP C r (m + 2)) = 1 at hd
      rw [he, dist_self] at hd; norm_num at hd
    · rcases H.hproc _ hxF with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
      · exact (Esep.p (m + 2) (by omega) (by omega)).1 hxA
      · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.2 he.symm
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.2 he.symm
      · exact upper_ne_p hS hi1 (by omega) (by omega)
          (v10RightSlot_mem hS hi1 (by omega) (v10RightSlot_merge hS hi1 (by omega) hmt)) he.symm
  have hpE_not_ch_F : ivP C r (m + 2) ∉ F.charged := by
    intro hc; rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, _, hU'⟩
    · exact (Esep.p (m + 2) (by omega) (by omega)).2.1 hc0
    · exact hpE_not_proc (Finset.mem_insert_of_mem hx)
    · exact upper_ne_p hS hi1 (by omega) (by omega) hU' rfl
  have hpE_not_chS : ivP C r (m + 2) ∉ S.nextFrontier.charged := by
    intro hc
    have h1 : ivP C r (m + 2) ∈ extractPbCharged F sM false := by
      simpa only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ↓reduceIte, hSsM] using hc
    unfold extractPbCharged at h1; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_mr] at h1
    rcases h1 with he | he | ht0 | hs0 | hr0 | hsm | hcF
    · exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hp.symm.trans he.symm)
    · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hq.symm.trans he.symm)
    · obtain ⟨_, hmt, he⟩ := H.provenance _ ht0
      exact upper_ne_p hS (by omega) (by omega) (by omega)
        (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) he.symm
    · rw [H.hs] at hs0; split at hs0
      · cases hs0
      · unfold columnRightOpen at hs0; split at hs0
        · cases hs0
        · exact upper_ne_p hS (by omega) (by omega) (by omega) (v10RightSlot_mem hS (by omega) (by omega) hs0) rfl
    · rw [H.hr] at hr0; split at hr0
      · rename_i hm1; subst hm1; exact upper_ne_p hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend hr0) rfl
      · unfold columnLeftOpen at hr0; split at hr0
        · cases hr0
        · rw [show m - 1 + 1 = m by omega] at hr0
          exact upper_ne_p hS hm (by omega) (by omega) (v10LeftSlot_mem hS hm (by omega) hr0) rfl
    · exact upper_ne_p hS hm (by omega) (by omega) (v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)) rfl
    · exact hpE_not_ch_F hcF
  have hWx_not_chS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have h1 : y ∈ extractPbCharged F sM false := by
      simpa only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ↓reduceIte, hSsM] using hc
    unfold extractPbCharged at h1; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_mr] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact hWx.hp _ hy m (by omega) H.hp.symm
    · exact (hWx.hq _ hy m (by omega)).2 H.hq.symm
    · obtain ⟨_, hmt, he⟩ := H.provenance _ ht0
      exact (hWx.ht _ hy (m - 1) (by omega) (by omega) hmt).2 he.symm
    · rw [H.hs] at hs0; split at hs0
      · cases hs0
      · unfold columnRightOpen at hs0; split at hs0
        · cases hs0
        · exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep (by omega)
            (fun z hz => (hWx.hq z hz (m - 1) (by omega)).1)) (v10RightSlot_mem hS (by omega) (by omega) hs0) hy
    · rw [H.hr] at hr0; split at hr0
      · rename_i hm1; subst hm1
        exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep le_rfl
          (fun z hz => (hWx.hq z hz 1 (by omega)).1)) (firstLeftSlot_mem hS hend hr0) hy
      · unfold columnLeftOpen at hr0; split at hr0
        · cases hr0
        · rw [show m - 1 + 1 = m by omega] at hr0
          exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep hm
            (fun z hz => (hWx.hq z hz m (by omega)).1)) (v10LeftSlot_mem hS hm (by omega) hr0) hy
    · exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep hm
        (fun z hz => (hWx.hq z hz m (by omega)).1)) (v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)) hy
    · exact W.hWx_ch y hy hcF
  have hp3_Wx : ivP C r (m + 3) ∈ Wx := by
    rw [mem_cleanWx_iff]
    refine ⟨by have := blockOf_lt_length nodeGeom ht1; rw [blockOf_succ] at this; exact this, ?_⟩
    change ivP C r (m + 3) = ivP C r (intLen C r + 1)
    rw [show m + 3 = intLen C r + 1 by omega]
  have hE_eq : C.poly.v (deg3Idx C rM1) = ivP C r (m + 2) := by rw [← hlast]
  -- `S.nextFrontier.proc` is `OwnedBefore ... (blockOf rule.la (t + 1))`, so `m1ActualB C rM1 ∉ S.nextFrontier.proc`!
  have hown_S : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc := by
    change OwnedBefore C _ _ _ _ (insert S.pB F.proc)
    rw [hSpB, blockOf_succ]
    refine ownedBefore_insert C hown (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .p1, ?_⟩)
    rw [show m + 1 = intLen C r - 1 by omega]; exact interval_p_leftP1 ht
  have hwB_not_procS : m1ActualB C rM1 ∉ S.nextFrontier.proc :=
    ownedBefore_next_m1ActualB_notMem hg hcf ht1 hm1_next hown_S
  -- `S.sM ≠ some (m1ActualB C rM1)` when `dist S.qB (m1ActualB C rM1) = 1` by `m1ActualB_not_prev_apexUpper`!
  have hwB_ne_sM : dist S.qB (m1ActualB C rM1) = 1 → S.sM ≠ some (m1ActualB C rM1) := by
    intro hdqB hsm
    rw [hSsM] at hsm; rw [hSqB] at hdqB
    have hUsm : m1ActualB C rM1 ∈ v10Upper C r m :=
      v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)
    have hcleanB : CleanAt C r ((m - 1) + 1) := cleanAt_of_cleanStrip hS (by omega)
    have htriPrev : isTriEdge M.X C (C.poly.prev (deg3Idx C rM1)) := by
      rw [← hlast]; exact htriE
    exact m1ActualB_not_prev_apexUpper hrM1_next hM1_edge hdm_next (n := m - 1) (by omega)
      hcleanB htriPrev (by simpa only [show (m - 1) + 2 = m + 1 by omega] using hdqB)
      (by simpa only [v10Upper] using hUsm)
  -- Bound `hqB_ext` excluding `{m1ActualB C rM1}` using `cornerUpperL_gen`:
  have hqB_ext' : st_M_is_3 = false →
      ((unitNbs M.X S.qB ∩ (insOpt S.sM F.charged \ {m1ActualB C rM1})) ∪
        (S.sM.elim ∅ fun sm =>
          if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2 := by
    intro hf
    rw [hSqB, hSsM]
    have hY_sub : unitNbs M.X (ivQ C r (m + 1)) ∩ (insOpt sM F.charged \ {m1ActualB C rM1}) ⊆
        cornerUpperL_gen C r (intLen C r - 3) := by
      intro u hu
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hu
      obtain ⟨hch, hne_wB⟩ := Finset.mem_sdiff.mp hsd
      have hnp_ch : ∀ j, m < j → j ≤ intLen C r → ivP C r j ∉ F.charged := fun j hj hjD hc => by
        rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, _, hU'⟩
        · exact (Esep.p j (by omega) hjD).2.1 hc0
        · rcases H.hproc _ hx with hxA | ⟨i, _, _, he | he⟩ | ⟨i, hi1, _, hmt, he⟩
          · exact (Esep.p j (by omega) hjD).1 hxA
          · by_cases hij : i + 1 = j
            · have hd := C.edge_dist_one (intVert C r i); rw [next_intVert, hij] at hd
              change dist (ivP C r i) (ivP C r j) = 1 at hd
              rw [he, dist_self] at hd; norm_num at hd
            · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := j) (by omega) hjD).2.2 he.symm
          · by_cases hij : i + 1 = j
            · have hd := (ivQ_dists C r i).2; rw [hij, he, dist_self] at hd; norm_num at hd
            · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := j) (by omega) hjD).2.2 he.symm
          · exact upper_ne_p hS hi1 (by omega) hjD
              (v10RightSlot_mem hS hi1 (by omega) (v10RightSlot_merge hS hi1 (by omega) hmt)) he.symm
        · exact upper_ne_p hS hi1 (by omega) hjD hU' rfl
      unfold cornerUpperL_gen
      refine Finset.mem_erase.mpr ⟨by rw [hrM1_next]; exact Finset.notMem_singleton.mp hne_wB, ?_⟩
      rw [show intLen C r - 3 + 1 = m by omega, m1_apexUpperL_eq hrM1_next hM1_edge hmE]
      refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases mem_insOpt_mr.mp hch with hsm | hcF
      · have hUsm := v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)
        exact ⟨fun h => upper_ne_p hS hm (by omega) (by omega) hUsm h,
          fun h => upper_ne_p hS hm (by omega) (by omega) hUsm h,
          fun h => upper_ne_q hS hm (by omega) (by omega) hUsm h⟩
      · exact ⟨fun h => hnp_ch (m + 1) (by omega) (by omega) (h ▸ hcF),
          fun h => hnp_ch (m + 2) (by omega) (by omega) (h ▸ hcF),
          fun h => F.hq_not_ch (H.hq.symm ▸ h ▸ hcF)⟩
    rcases hqB_corner hf with hle1 | ⟨hcard, hsm_adj⟩
    · have hZ_le1 : (sM.elim (∅ : Finset Plane) fun sm =>
          if dist (ivQ C r (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm}).card ≤ 1 := by
        cases sM with
        | none => simp
        | some sm =>
          dsimp only [Option.elim_some]
          split_ifs
          · simp
          · rw [Finset.card_singleton]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_le_card hY_sub).trans hle1) hZ_le1)
    · have hempty : (sM.elim (∅ : Finset Plane) fun sm =>
          if dist (ivQ C r (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm}) = ∅ := by
        cases hs : sM with
        | none => rfl
        | some sm =>
          dsimp only [Option.elim_some]
          rw [if_pos (Or.inl (hsm_adj sm hs))]
      rw [hempty, Finset.union_empty]
      exact (Finset.card_le_card hY_sub).trans hcard
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C r (m + 2)) (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪
        unitNbs M.X (ivP C r (m + 2)) := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)))
    simp only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ↓reduceIte, hSsM]
    unfold extractPbCharged; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_mr]
    rcases Finset.mem_union.mp hv with hcd | hsm
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
      · rcases mem_deferred_mr.mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ht0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
        · rw [H.hrn] at hrn0; cases hrn0
    · rcases mem_insOpt_mr.mp hsm with hsm | h0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
      · exact False.elim (Finset.notMem_empty _ h0)
  obtain ⟨FM, hprocM, hchM_sub, _, _, hcovM, hPM⟩ :=
    outer_extractRunToM1In_v2_cov C rM1 hM1_edge
      (by rw [next_intVert, next_intVert]; exact hlast.symm)
      W.hcov hP S (hSsM.symm ▸ hpend_done)
      (by rw [next_intVert, hSpB]) (by rw [next_intVert]; exact htriB)
      (by rw [next_intVert, ← hlast, hSqB])
      (by rw [hE_eq]; exact hpE_not_proc)
      (by rw [hE_eq]; exact hpE_not_chS)
      (by rw [hE_eq, hSqB]; exact fun h => by have hd := (ivQ_dists C r (m + 1)).2; rw [h, dist_self] at hd; norm_num at hd)
      (by
        rw [hE_eq]; intro x hx hd
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · rfl
        · exfalso
          rcases H.hproc x hxF with hxA | ⟨i, _, _, rfl | rfl⟩ | ⟨i, _, _, hmt, rfl⟩
          · exact (Esep.p (m + 2) (by omega) (by omega)).2.2 x hxA hd
          · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.1 hd
          · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.1 hd
          · exact (merged_far_p hS (j := i) (i := m + 2) (by omega) (by omega) hmt).1 hd)
      (by
        rw [hE_eq, Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        rw [hnbE] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact hch)
        · exact hWx_not_chS _ hp3_Wx hch
        · exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact hch))
      (fun x hx hd => (S.hqB_only_qMpB x (Finset.mem_insert_of_mem hx) hd).resolve_right
        (fun h => S.hpB_fresh.1 (h ▸ hx)))
      ⟨fun s hs0 hd => by
        rw [hSqB] at hd
        rw [H.hs] at hs0; split at hs0
        · cases hs0
        · unfold columnRightOpen at hs0; split at hs0
          · cases hs0
          · exact (upper_far_q_right hS (j := m - 1) (k := m + 1) (by omega) (by omega) (by omega) (by omega)
              (v10RightSlot_mem hS (by omega) (by omega) hs0)).2.1 (by rw [dist_comm]; exact hd),
       fun r0' hr0 hd => by
        rw [hSqB] at hd
        rw [H.hr] at hr0; split at hr0
        · rename_i hm1; subst hm1
          unfold firstLeftSlot at hr0
          split_ifs at hr0 with hL1
          · have hst23 : v10ColState C r 1 = .st2 ∨ v10ColState C r 1 = .st3 := by
              cases hc : v10ColState C r 1 <;> simp [hc, effectiveFirst, V10ColState.hasL] at hL1 ⊢
            have hcard2 : 2 ≤ (v10Upper C r 1).card := by
              by_contra hlt
              have h01 : (v10Upper C r 1).card = 0 ∨ (v10Upper C r 1).card = 1 := by omega
              rcases hst23 with h2 | h3
              · rcases h01 with h0 | h1
                · unfold v10ColState at h2; simp [h0] at h2
                · unfold v10ColState at h2; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h2
                  split_ifs at h2
              · rcases h01 with h0 | h1
                · unfold v10ColState at h3; simp [h0] at h3
                · unfold v10ColState at h3; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h3
                  split_ifs at h3
            have hhasL1 : (v10ColState C r 1).hasL = true := by
              rcases hst23 with h2 | h3 <;> simp [*, V10ColState.hasL]
            have hslot1 : v10LeftSlot C r 1 = some r0' := by
              simpa only [v10LeftSlot, hhasL1, ite_true] using hr0
            exact v10LeftSlot_not_next_end_mr hS le_rfl (by omega) hslot1 (fun _ => hcard2) hd
        · rename_i hmne
          unfold columnLeftOpen at hr0; split at hr0
          · cases hr0
          · rw [show m - 1 + 1 = m by omega] at hr0
            exact v10LeftSlot_not_next_end_mr hS hm (by omega) hr0 (fun h => absurd h hmne) hd,
       fun t0 ht0 hd => by
        rw [hSqB] at hd
        obtain ⟨_, hmt, he⟩ := H.provenance t0 ht0
        rw [he] at hd
        exact (merged_far_q hS (j := m - 1) (i := m + 1) (by omega) (by omega) hmt).1 (by rw [dist_comm]; exact hd)⟩
      hwB_not_procS hwB_ne_sM hqB_ext' H.hrn
      (by
        rw [hE_eq]
        intro x hx v hv
        have hx' : runIsActive F x ∨ x = ivP C r (m + 1) ∨ x = ivQ C r (m + 1) := by
          rcases hx with ha | h1 | h2
          · exact Or.inl ha
          · exact Or.inr (Or.inl (h1.trans hSpB))
          · exact Or.inr (Or.inr (h2.trans hSqB))
        rcases runWin_active_nbs_mr hS Esep H W hWx (runUSep_empty C r (intLen C r)) hmE sM hpend_done hx' hv with
          hcd | rfl | rfl | rfl | ⟨_, hvW | hvU⟩
        · exact htarget_of_cd v hcd
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
        · obtain ⟨_, he⟩ := mem_cleanWx_iff.mp hvW
          have hv_eq : v = ivP C r (m + 3) := by
            rw [he]
            change ivP C r (intLen C r + 1) = ivP C r (m + 3)
            rw [show m + 3 = intLen C r + 1 by omega]
          exact Finset.mem_union_right _ (by rw [hv_eq, hnbE]; simp)
        · exact False.elim (Finset.notMem_empty _ hvU))
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) FM.proc := by
    rw [hprocM, hE_eq]
    refine ownedBefore_insert C (ownedBefore_insert C hown_S (Or.inl ?_)) (Or.inr ?_)
    · show C.poly.v (intVert C r (m + 2)) = _
      rw [blockOf_succ, winOffExt_blockOf_succ C r0 ht, ← hmE,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
    · rw [hSqB, blockOf_succ]
      refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .q0, ?_⟩
      have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
      have hpos : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + 1 ≤
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := by
        rw [hstep]; change _ + 1 ≤ _ + intLen C r; omega
      have hq_eq : ivQ C r (m + 1) =
          qInt (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
              (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1)))
            (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
              (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1)))) := by
        show qInt (C.poly.v (intVert C r (m + 1))) (C.poly.v (intVert C r (m + 2))) = _
        rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 1),
          intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2),
          hstep, show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + intLen C r - 1 =
            winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (m + 1) by omega,
          show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + intLen C r =
            winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (m + 2) by omega]
      rw [hq_eq]
      exact LeftEndpoint.q0 hpos
        (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact htL))
  have hpNext_not_ch : C.poly.v (C.poly.next (deg3Idx C rM1)) ∉ FM.charged := by
    intro hc
    have hc1 := hchM_sub hc
    have hpN_eq : C.poly.v (C.poly.next (deg3Idx C rM1)) = ivP C r (m + 3) := by
      rw [← hlast, next_intVert]
    rcases Finset.mem_insert.mp hc1 with he | hcS
    · rw [hSpB] at he
      have hprev : C.poly.prev (deg3Idx C rM1) = intVert C r (m + 1) := by
        rw [← hlast, prev_intVert_succ]
      exact C.poly.prev_ne_next (deg3Idx C rM1) (C.poly.v_inj (by rw [hprev]; exact he.symm))
    · exact hWx_not_chS _ (hpN_eq ▸ hp3_Wx) hcS
  have ⟨hJ, hSnd, hW3⟩ :=
    winInv3V2_finish_nonM1_m1In (pid_out := pid_out) ht ht1 hm1_next htL hown1 hpNext_not_ch hcovM hPM
  exact ⟨FM, hJ, hSnd, hW3⟩

private lemma subRunWin_prev_mem_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {off sz : ℕ} (ctx : SubStripCtx C r off sz) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} {anchor base : Finset Plane} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F) :
    (∀ s0, F.sPrev = some s0 → 2 ≤ sz ∧ s0 ∈ ctx.U ⟨sz - 2, by omega⟩) ∧
    (∀ u0, F.rCur = some u0 → u0 ∈ ctx.U ⟨sz - 1, by omega⟩) := by
  refine ⟨fun s0 hs0 => ?_, fun u0 hu0 => ?_⟩
  · rw [H.hs] at hs0
    by_cases h0 : sz - 1 = 0
    · rw [ite_eq_left h0] at hs0; cases hs0
    · rw [ite_eq_right h0] at hs0; unfold subColRightOpen at hs0; split_ifs at hs0
      exact ⟨by omega, by simpa only [show sz - 1 - 1 = sz - 2 by omega] using sub_rightSlot_mem ctx pinL pinR (i := sz - 1 - 1) (by omega) hs0⟩
  · rw [H.hr] at hu0
    by_cases h0 : sz - 1 = 0
    · rw [ite_eq_left h0] at hu0; simpa only [h0] using sub_leftSlot_mem ctx pinL pinR (i := 0) (by omega) hu0
    · rw [ite_eq_right h0] at hu0; unfold subColLeftOpen at hu0; split_ifs at hu0
      simpa only [show sz - 1 - 1 + 1 = sz - 1 by omega] using sub_leftSlot_mem ctx pinL pinR (i := sz - 1 - 1 + 1) (by omega) hu0

private lemma subRunWin_end_flags_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} (hpin : ¬ (pinL = true ∧ pinR = true))
    {E : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL pinR E (sz - 1) Wx U anchor F) :
    let s := subEffRawState ctx pinL (sz - 1)
    F.rNext = none ∧
    F.tPrev.isSome = s.merged ∧
    F.sPrev.isSome = (decide (2 ≤ sz) && s.prevPrev.hasR && !s.merged) ∧
    F.rCur.isSome = (s.prev.hasL && !s.merged) ∧
    (subRightSlot ctx pinL pinR (sz - 1)).isSome = (subEffCol ctx pinL pinR (sz - 1)).hasR ∧
    subEntryPending ctx pinL pinR ⊆ F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ ∧
    (pinR = false → (subEffCol ctx pinL pinR (sz - 1)).hasR = s.prev.hasR) ∧
    (∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1)) := by
  classical
  have hprev_eq : (subEffRawState ctx pinL (sz - 1)).prev = subEffCol ctx pinL false (sz - 1) := by
    cases h1 : sz - 1 with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        change (ctx.subRawState 1).prev = subEffCol ctx pinL false 1
        rw [ctx.subRawState_prev 1]; unfold subEffCol; simp
      | succ n =>
        change (ctx.subRawState (n + 2)).prev = subEffCol ctx pinL false (n + 2)
        rw [ctx.subRawState_prev (n + 2)]; unfold subEffCol; simp
  have hhasL_eq : (subEffCol ctx pinL pinR (sz - 1)).hasL = (subEffRawState ctx pinL (sz - 1)).prev.hasL := by
    rw [hprev_eq]
    cases hpR : pinR with
    | false => rfl
    | true =>
      have hpL : pinL = false := by cases pinL <;> simp_all
      subst hpL; unfold subEffCol
      simp only [Bool.false_eq_true, false_and, and_false, ite_false]
      split_ifs with h
      · rw [h.2.2]; rfl
      · rfl
  have hrNext_none : F.rNext = none := by
    rw [H.hrn]
    split_ifs with hcond
    · exfalso
      have hspec := sub_uR_true_spec ctx hsmall (k := sz - 1 - 1) (by omega) hcond.2
      omega
    · rfl
  have hmerged_eq : (subEffRawState ctx pinL (sz - 1)).merged =
      if 2 ≤ sz then decide (MergedAt C r (off + sz - 1)) else false := by
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2]
      have hsucc : sz - 1 = (sz - 2) + 1 := by omega
      have hrm : (subEffRawState ctx pinL (sz - 1)).merged = (ctx.subRawState (sz - 1)).merged := by
        cases h1 : sz - 1 with
        | zero => omega
        | succ m => cases m <;> rfl
      rw [hrm, hsucc]
      change (frozenAdvance (ctx.subRawState (sz - 2)) (sz - 2 + 2)
        (ctx.subColState (sz - 2 + 1)) (ctx.subRawBranch (sz - 2))).merged = _
      have hb := (ctx.subRawBranch_spec hsmall (n := sz - 2) (by omega)).2.1
      have hme : (ctx.subRawBranch (sz - 2)).budget.exists = (ctx.subRouteAt (sz - 2)).budget.exists := by
        rw [← hb]; rfl
      change (ctx.subRawBranch (sz - 2)).budget.exists = _
      rw [hme]; unfold SubStripCtx.subRouteAt
      rw [dite_eq_left (by omega : sz - 2 + 1 < sz), show off + (sz - 2) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]
        have hst : ∀ b : Bool, (if b = true then FrozenBudget.two else FrozenBudget.three).exists = true := by decide
        split_ifs
        all_goals first | rfl | exact hst _
      · rw [ite_eq_right hm, decide_eq_false hm]; rfl
    · rw [ite_eq_right h2, show sz - 1 = 0 by omega]; rfl
  have ht_prov : ∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1) := by
    intro t0 ht0; rw [H.ht] at ht0
    by_cases h0 : sz - 1 = 0
    · rw [ite_eq_left h0] at ht0; cases ht0
    · rw [ite_eq_right h0] at ht0; unfold subColMerged at ht0
      rw [show off + (sz - 1 - 1) + 1 = off + sz - 1 by omega] at ht0
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm] at ht0; exact ⟨by omega, hm, (Option.some.inj ht0).symm⟩
      · rw [ite_eq_right hm] at ht0; cases ht0
  have ht_isSome : F.tPrev.isSome = (subEffRawState ctx pinL (sz - 1)).merged := by
    rw [hmerged_eq, H.ht]
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2, ite_eq_right (show sz - 1 ≠ 0 by omega)]
      unfold subColMerged; rw [show off + (sz - 1 - 1) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]; rfl
      · rw [ite_eq_right hm, decide_eq_false hm]; rfl
    · rw [ite_eq_right h2, ite_eq_left (show sz - 1 = 0 by omega)]; rfl
  have hs_isSome : F.sPrev.isSome =
      (decide (2 ≤ sz) && (subEffRawState ctx pinL (sz - 1)).prevPrev.hasR &&
        !(subEffRawState ctx pinL (sz - 1)).merged) := by
    rw [hmerged_eq, H.hs]
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2, ite_eq_right (show sz - 1 ≠ 0 by omega), decide_eq_true h2, Bool.true_and]
      have hpp : (subEffRawState ctx pinL (sz - 1)).prevPrev = subEffCol ctx pinL pinR (sz - 2) := by
        have h1 : (subEffRawState ctx pinL (sz - 1)).prevPrev = subEffCol ctx pinL false (sz - 2) := by
          cases h2' : sz - 2 with
          | zero => rw [show sz - 1 = 1 by omega]; rfl
          | succ n =>
            rw [show sz - 1 = (n + 1) + 1 by omega]
            change (ctx.subRawState ((n + 1) + 1)).prevPrev = subEffCol ctx pinL false (n + 1)
            rw [ctx.subRawState_prevPrev (n + 1)]; unfold subEffCol; simp
        rw [h1]
        cases hpR : pinR with
        | false => rfl
        | true =>
          have hpL : pinL = false := by cases pinL <;> simp_all
          subst hpL; unfold subEffCol; simp [show sz - 2 + 1 ≠ sz by omega]
      rw [hpp, ← sub_rightSlot_isSome ctx pinL pinR (i := sz - 2) (by omega)]
      unfold subColRightOpen
      rw [show sz - 1 - 1 = sz - 2 by omega, show off + (sz - 2) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]; simp
      · rw [ite_eq_right hm, decide_eq_false hm]; simp
    · rw [ite_eq_right h2, ite_eq_left (show sz - 1 = 0 by omega), decide_eq_false h2]; rfl
  have hr_isSome : F.rCur.isSome =
      ((subEffRawState ctx pinL (sz - 1)).prev.hasL && !(subEffRawState ctx pinL (sz - 1)).merged) := by
    rw [hmerged_eq, H.hr, ← hhasL_eq, ← sub_leftSlot_isSome ctx pinL pinR (i := sz - 1) (by omega)]
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2, ite_eq_right (show sz - 1 ≠ 0 by omega)]
      unfold subColLeftOpen
      rw [show sz - 1 - 1 + 1 = sz - 1 by omega, show off + (sz - 1 - 1) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]; simp
      · rw [ite_eq_right hm, decide_eq_false hm]; simp
    · have h0 : sz - 1 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_left h0, h0]; simp
  have hpend_done : subEntryPending ctx pinL pinR ⊆
      F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ := fun u hu =>
    W.hpending_cov u hu (by rw [sub_pendingFrom_end_empty ctx pinL pinR hsz]; exact Finset.notMem_empty _)
  refine ⟨hrNext_none, ht_isSome, hs_isSome, hr_isSome,
    sub_rightSlot_isSome ctx pinL pinR (by omega), hpend_done, ?_, ht_prov⟩
  intro hF; subst hF; rw [hprev_eq]

private lemma subRunWin_sM_spec_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} {E : ℕ} {anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL pinR anchor)
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (hpinR_ang : pinR = true → (ctx.U ⟨sz - 1, by omega⟩).card = 1 →
      ∀ w ∈ ctx.U ⟨sz - 1, by omega⟩, ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C r (off + (sz - 1) + 1) + uVec (walkAngle C (deg3Idx C r) (off + (sz - 1) + 1) + a))
    {u : Plane} (hu : subRightSlot ctx pinL pinR (sz - 1) = some u) :
    u ∈ M.X ∧ u ∉ F.proc ∧
    (∀ x ∈ F.proc, dist x u = 1 →
      x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ anchor ∧ u ∈ subEntryPending ctx pinL pinR)) := by
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hUu := sub_rightSlot_mem ctx pinL pinR (by omega) hu
  have huP := sub_rightSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hu
  have hu_not_proc : u ∉ F.proc := fun hx => by
    rcases H.hproc u hx with hxA | ⟨i, _, he | he⟩ | ⟨i, _, hm, he⟩
    · exact hEsep.hpend_fresh u huP hxA
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUu).2 he.symm
    · exact sub_upper_ne_q ctx hsmall (by omega) hUu he.symm
    · by_cases heq : i + 1 = sz - 1
      · have hL := sub_leftSlot_merge ctx hsmall pinL pinR (i := i) (by omega) hm
        rw [heq] at hL
        exact sub_leftSlot_ne_rightSlot ctx hsmall pinL pinR (i := sz - 1) (by omega) hL hu he.symm
      · exact (sub_rightSlot_far_merged ctx hsmall pinL pinR (i := i) (k := sz - 1) (by omega) (by omega) hm
          (fun _ => hpinR_ang) hu).2 he.symm
  refine ⟨sub_upper_mem_X ctx hUu, hu_not_proc, fun x hx hd => ?_⟩
  rcases H.hproc x hx with hxA | ⟨i, _, rfl | rfl⟩ | ⟨i, _, hm, rfl⟩
  · exact Or.inr (Or.inr ⟨hxA, huP⟩)
  · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUu).1 hd)
  · by_cases he : i = sz - 1
    · subst he; exact Or.inl H.hq.symm
    · by_cases he1 : i + 1 = sz - 1
      · exact False.elim (sub_rightSlot_not_prev ctx hsmall pinL pinR (i := sz - 1) (by omega)
          (fun _ => by omega) hu (by simpa only [show off + (sz - 1) = off + i + 1 by omega] using hd))
      · have hfar := sub_upper_far_q_left ctx hsmall (i := ⟨sz - 1, by omega⟩) (k := off + i + 1)
          (by dsimp only; omega) hUu
        exact False.elim (hfar.2.1 hd)
  · by_cases he1 : i + 1 = sz - 1
    · refine Or.inr (Or.inl ?_)
      rw [H.ht, ite_eq_right (show sz - 1 ≠ 0 by omega)]
      unfold subColMerged; rw [show sz - 1 - 1 = i by omega, ite_eq_left hm]
    · exact False.elim ((sub_rightSlot_far_merged ctx hsmall pinL pinR (i := i) (k := sz - 1) (by omega) (by omega) hm
        (fun _ => hpinR_ang) hu).1 hd)

private lemma subRunWin_active_nbs_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} {E : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL pinR anchor)
    (hWx : SubRunWxSep C r ctx E Wx)
    (hU_hq : ∀ u ∈ U, ∀ j, off + 1 ≤ j → j < E → ivQ C r j ≠ u)
    (hU_ht : ∀ u ∈ U, ∀ k, k + 1 < sz → MergedAt C r (off + k + 1) →
      mergedApex C r (off + k + 1) ≠ u ∧ dist (mergedApex C r (off + k + 1)) u ≠ 1)
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL pinR E (sz - 1) Wx U anchor F)
    (ht_prov : ∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1)) :
    let sM := subRightSlot ctx pinL pinR (sz - 1)
    let tgt := F.charged ∪ runDeferred F ∪ insOpt sM ∅
    (unitNbs M.X F.pPrev ⊆ insert (ivP C r (off + sz + 1)) (insert F.qPrev tgt)) ∧
    (U = ∅ → unitNbs M.X F.qPrev ⊆ insert (ivP C r (off + sz + 1)) (insert (ivQ C r (off + sz + 1)) tgt)) ∧
    (∀ t0, F.tPrev = some t0 → unitNbs M.X t0 ⊆ tgt) := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  have hpend_done : subEntryPending ctx pinL pinR ⊆
      F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ := fun u hu =>
    W.hpending_cov u hu (by rw [sub_pendingFrom_end_empty ctx pinL pinR hsz]; exact Finset.notMem_empty _)
  have hcd_sub : F.charged ∪ runDeferred F ⊆ F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ :=
    Finset.subset_union_left
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; rw [H.hp, hkm] at hv
    by_cases h2 : 2 ≤ sz
    · have hnb : unitNbs M.X (ivP C r (off + sz)) =
          {ivP C r (off + sz - 1), ivP C r (off + sz + 1), ivQ C r (off + sz - 1), ivQ C r (off + sz)} := by
        have hprev : C.poly.prev (intVert C r (off + sz)) = intVert C r (off + sz - 1) := by
          rw [show off + sz = (off + sz - 1) + 1 by omega]; exact prev_intVert_succ C r _
        have hd4 : (unitNbs M.X (ivP C r (off + sz))).card = 4 := by
          simpa only [show off + (sz - 1) + 1 = off + sz by omega] using (ctx.hclean (sz - 1) (by omega) (by omega)).1
        have htL : isTriEdge M.X C (intVert C r (off + sz - 1)) := by
          simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega)
        have htR : isTriEdge M.X C (intVert C r (off + sz)) := by
          simpa only [show off + (sz - 1) + 1 = off + sz by omega] using ctx.htri (sz - 1) (by omega)
        have hh := (deg4_tri_tri_unitNbs C (intVert C r (off + sz)) hd4
          (by rw [hprev]; exact htL) htR).2.2.2.2.2.2.2
        rw [hprev, next_intVert] at hh
        have hqeq : qInt (C.poly.v (intVert C r (off + sz - 1))) (C.poly.v (intVert C r (off + sz))) =
            ivQ C r (off + sz - 1) := by
          show qInt (C.poly.v (intVert C r (off + sz - 1))) (C.poly.v (intVert C r (off + sz))) =
            qInt (C.poly.v (intVert C r (off + sz - 1))) (C.poly.v (intVert C r (off + sz - 1 + 1)))
          rw [show off + sz - 1 + 1 = off + sz by omega]
        rw [hqeq] at hh; exact hh
      rw [hnb] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _ ?_)))
        have hchp := W.hcov.hpPrev2_ch
        rw [hkm, show off + sz = (off + sz - 1) + 1 by omega, prev_intVert_succ] at hchp
        exact hchp
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        by_cases hqp : ivQ C r (off + sz - 1) ∈ F.proc
        · by_cases hna : runIsActive F (ivQ C r (off + sz - 1))
          · rcases hna with he | he | ht0
            · exact hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl he)))
            · exact hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl he))))
            · exact hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inr (Or.inl ht0)))))
          · have hnotA : ivQ C r (off + sz - 1) ∉ anchor := by
              by_cases hsz2 : sz = 2
              · subst hsz2; exact W.hq0_anchor.1
              · intro ha; exact (hEsep.hq (off + sz - 1) (by omega) (by omega)
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega)) _ ha).1 rfl
            exact hcd_sub (Finset.mem_union_left _ (W.hclosed_ch _ hqp hna hnotA))
        · have hnotW : ivQ C r (off + sz - 1) ∉
              Wx ∪ runFutureSet C r E (off + (sz - 1) + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
            simp only [Finset.mem_union, not_or]
            refine ⟨⟨⟨fun hW => (hWx.hq _ hW (off + sz - 1) (by omega) (by omega)
                (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega))).2 rfl, fun hF => ?_⟩,
              fun hUu => hU_hq _ hUu (off + sz - 1) (by omega) (by omega) rfl⟩,
              fun hP => by
                obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx pinL pinR hP
                exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl⟩
            rcases ((mem_runFutureSet_iff C r E (off + (sz - 1) + 1)).mp hF).2 with ⟨j, _, _, he⟩ | ⟨j, _, _, he⟩
            · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + sz - 1) (j₂ := j) (by omega) (by omega)).2.2 he
            · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + sz - 1) (j₂ := j) (by omega) (by omega)).2.2 he
          have htL : isTriEdge M.X C (intVert C r (off + sz - 1)) := by
            simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega)
          exact hcd_sub (W.hcompl _ (ivQ_mem_X C r htL) hnotW hqp)
      · exact Finset.mem_insert_of_mem (H.hq ▸ hkm ▸ Finset.mem_insert_self _ _)
    · have hsz1 : sz = 1 := by omega
      have hp0 := W.hp0_nbs.resolve_right (by omega)
      have hv' := hp0 (by simpa only [hsz1] using hv)
      rcases Finset.mem_insert.mp hv' with rfl | hv1
      · simpa only [hsz1] using Finset.mem_insert_self (ivP C r (off + 2)) _
      · rcases Finset.mem_insert.mp hv1 with rfl | hc
        · exact Finset.mem_insert_of_mem (by
            have hq1 : F.qPrev = ivQ C r (off + 1) := by rw [H.hq, hkm, hsz1]
            rw [hq1]; exact Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _ hc)))
  · intro hU0 v hv
    have hvX := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    rw [H.hq, hkm] at hdv
    by_cases hvP : v ∈ F.proc
    · by_cases hna : runIsActive F v
      · rcases hna with he | he | ht0
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl he)))))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl he))))))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inr (Or.inl ht0)))))))
      · by_cases hvA : v ∈ anchor
        · by_cases hsz1 : sz = 1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _
              (W.hq0_anchor.2 v hvA (by rw [dist_comm]; simpa only [hsz1] using hdv)))))
          · exact False.elim ((hEsep.hq (off + sz) (by omega) (by omega)
              (by simpa only [hkm] using ctx.htri (sz - 1) (by omega)) v hvA).2 (by rw [dist_comm]; exact hdv))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _ (W.hclosed_ch v hvP hna hvA))))
    · by_cases hvE : v ∈ subEntryPending ctx pinL pinR
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpend_done hvE))
      · by_cases hvWx : v ∈ Wx
        · exact False.elim ((hWx.hq v hvWx (off + sz) (by omega) (by omega)
            (by simpa only [hkm] using ctx.htri (sz - 1) (by omega))).1 hdv)
        · by_cases hvFut : v ∈ runFutureSet C r E (off + (sz - 1) + 1)
          · rcases ((mem_runFutureSet_iff C r E (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, _, _, rfl⟩ | ⟨j, _, _, rfl⟩
            · by_cases hj : j = off + sz + 1
              · subst hj; exact Finset.mem_insert_self _ _
              · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + sz) (j₂ := j) (by omega) (by omega)).2.1 hdv)
            · by_cases hj : j = off + sz + 1
              · subst hj; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + sz) (j₂ := j) (by omega) (by omega)).2.1 hdv)
          · have hnotW : v ∉ Wx ∪ runFutureSet C r E (off + (sz - 1) + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
              simp [hU0, hvWx, hvFut, hvE]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (W.hcompl v hvX hnotW hvP)))
  · intro t0 ht0 v hv
    obtain ⟨_, hmt, rfl⟩ := ht_prov t0 ht0
    have hvX := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    by_cases hvP : v ∈ F.proc
    · by_cases hna : runIsActive F v
      · rcases hna with he | he | ht'
        · exact hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl he)))
        · exact hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl he))))
        · exact hcd_sub (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inr (Or.inl ht')))))
      · by_cases hvA : v ∈ anchor
        · exact False.elim (hEsep.ht (sz - 2) (by omega) (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)
            v hvA (by rw [dist_comm, show off + (sz - 2) + 1 = off + sz - 1 by omega]; exact hdv))
        · exact hcd_sub (Finset.mem_union_left _ (W.hclosed_ch v hvP hna hvA))
    · by_cases hvE : v ∈ subEntryPending ctx pinL pinR
      · exact hpend_done hvE
      · by_cases hvWx : v ∈ Wx
        · exact False.elim ((hWx.ht v hvWx (sz - 2) (by omega)
            (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)).1
            (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv))
        · by_cases hvU : v ∈ U
          · exact False.elim ((hU_ht v hvU (sz - 2) (by omega)
              (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)).2
              (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv))
          · by_cases hvFut : v ∈ runFutureSet C r E (off + (sz - 1) + 1)
            · exfalso
              rcases ((mem_runFutureSet_iff C r E (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, _, _, rfl⟩ | ⟨j, _, _, rfl⟩
              · exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := j) (by omega) (by omega)
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)).1
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv)
              · exact (sub_merged_far_q ctx (k := sz - 2) (j := j) (by omega) (by omega)
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)
                  (by omega) (by omega)).1
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv)
            · have hnotW : v ∉ Wx ∪ runFutureSet C r E (off + (sz - 1) + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
                simp [hvWx, hvFut, hvU, hvE]
              exact hcd_sub (W.hcompl v hvX hnotW hvP)

private lemma subRunWin_build_extractStep_mr {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    {E : ℕ} (_hE_eq : E = off + sz + 2) (_hE_le : E ≤ intLen C r)
    {Wx anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL false anchor)
    (H : SubRunReady C r ctx pinL false anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL false E (sz - 1) Wx ∅ anchor F)
    (hdegB : (unitNbs M.X (ivP C r (off + sz + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C r (off + sz + 1)))
    (st_M_is_3 leave_s : Bool)
    (hst3 : st_M_is_3 = true → 2 ≤ sz → MergedAt C r (off + sz - 1) →
      ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm → dist (mergedApex C r (off + sz - 1)) sm ≠ 1) :
    let s := subEffRawState ctx pinL (sz - 1)
    Nonempty { S : PrepayExtractPbStep F anchor (subEntryPending ctx pinL false)
        (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged st_M_is_3 leave_s //
      S.pB = ivP C r (off + sz + 1) ∧ S.qB = ivQ C r (off + sz + 1) ∧
      S.sM = subRightSlot ctx pinL false (sz - 1) } := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hE_lo := W.hE_lo
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  obtain ⟨_, ht_eq, hs_eq, hr_eq, hsM_eq', _, hhasR_eq, ht_prov⟩ :=
    subRunWin_end_flags_mr ctx hsmall hsz (pinL := pinL) (pinR := false) (by simp) H W
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem_mr ctx hsz H
  let sM := subRightSlot ctx pinL false (sz - 1)
  have hnbB : unitNbs M.X (ivP C r (off + sz + 1)) =
      {ivP C r (off + sz), ivP C r (off + sz + 2), ivQ C r (off + sz), ivQ C r (off + sz + 1)} := by
    have hpv := prev_intVert_succ C r (off + sz)
    have htL : isTriEdge M.X C (intVert C r (off + sz)) := by
      simpa only [hkm] using ctx.htri (sz - 1) (by omega)
    have hh := (deg4_tri_tri_unitNbs C (intVert C r (off + sz + 1)) hdegB
      (by rw [hpv]; exact htL) htriB).2.2.2.2.2.2.2
    rw [hpv, next_intVert] at hh; exact hh
  have hpB_not_proc : ivP C r (off + sz + 1) ∉ F.proc := fun hx => by
    rcases H.hproc _ hx with hxA | ⟨i, _, he | he⟩ | ⟨i, _, hm, he⟩
    · exact (hEsep.hp (off + sz + 1) (by omega) (by omega) _ hxA).1 rfl
    · by_cases his : i = sz - 1
      · subst his; rw [hkm] at he
        have hd := C.edge_dist_one (intVert C r (off + sz)); rw [intVert_next] at hd
        change dist (ivP C r (off + sz)) (ivP C r (off + sz + 1)) = 1 at hd
        rw [he, dist_self] at hd; exact zero_ne_one hd
      · exact (interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
    · by_cases his : i = sz - 1
      · subst his; rw [hkm] at he
        have hd := (ivQ_dists C r (off + sz)).2; rw [he, dist_self] at hd; exact zero_ne_one hd
      · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
    · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 1) (by omega) (by omega) hm).2 he.symm
  have hpB_not_ch : ivP C r (off + sz + 1) ∉ extractPbCharged F sM leave_s := by
    intro hc; unfold extractPbCharged at hc; simp only [Finset.mem_insert, mem_insOpt_mr] at hc
    rcases hc with he | he | ht0 | hs0 | hr0 | hrest
    · rw [H.hp, hkm] at he
      have hd := C.edge_dist_one (intVert C r (off + sz)); rw [intVert_next] at hd
      change dist (ivP C r (off + sz)) (ivP C r (off + sz + 1)) = 1 at hd
      rw [← he, dist_self] at hd; exact zero_ne_one hd
    · rw [H.hq, hkm] at he
      have hd := (ivQ_dists C r (off + sz)).2; rw [← he, dist_self] at hd; exact zero_ne_one hd
    · obtain ⟨_, hm, he⟩ := ht_prov _ ht0
      have heq : off + sz - 1 = off + (sz - 2) + 1 := by omega
      have hm' : MergedAt C r (off + (sz - 2) + 1) := by rwa [← heq]
      rw [heq] at he
      exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := off + sz + 1) (by omega) (by omega) hm').2 he.symm
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hsPrev_mem _ hs0).2).2 rfl
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hrCur_mem _ hr0)).2 rfl
    · have hfc : ivP C r (off + sz + 1) ∉ F.charged :=
        W.hfut_ch _ (ivP_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega))
      cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ite_true, mem_insOpt_mr] at hrest
        rcases hrest with hsm | hcF
        · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega)
            (sub_rightSlot_mem ctx pinL false (by omega) hsm)).2 rfl
        · exact hfc hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ite_false] at hrest
        exact hfc hrest
  have hpB_only : ∀ x ∈ F.proc, dist x (ivP C r (off + sz + 1)) = 1 → x = F.pPrev ∨ x = F.qPrev := fun x hx hd => by
    rcases H.hproc x hx with hxA | ⟨i, _, rfl | rfl⟩ | ⟨i, _, hm, rfl⟩
    · exact False.elim ((hEsep.hp (off + sz + 1) (by omega) (by omega) x hxA).2 hd)
    · by_cases he : i = sz - 1
      · subst he; exact Or.inl H.hp.symm
      · exact False.elim ((interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
    · by_cases he : i = sz - 1
      · subst he; exact Or.inr H.hq.symm
      · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
    · exact False.elim ((sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 1) (by omega) (by omega) hm).1 hd)
  have hpB_ext : unitNbs M.X (ivP C r (off + sz + 1)) ∩ (F.charged \ (if leave_s then insOpt sM ∅ else ∅)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hvCh := (Finset.mem_sdiff.mp hsd).1
    rw [hnbB] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (by rw [H.hp, hkm]; exact hvCh)
    · exact W.hfut_ch _ (ivP_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) (by omega)) hvCh
    · exact F.hq_not_ch (by rw [H.hq, hkm]; exact hvCh)
    · exact W.hfut_ch _ (ivQ_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega) htriB) hvCh
  have hqB_not_proc : ivQ C r (off + sz + 1) ∉ insert (ivP C r (off + sz + 1)) F.proc := fun hx => by
    rcases Finset.mem_insert.mp hx with he | hxF
    · have hd := (ivQ_dists C r (off + sz + 1)).1; rw [he, dist_self] at hd; exact zero_ne_one hd
    · rcases H.hproc _ hxF with hxA | ⟨i, _, he | he⟩ | ⟨i, _, hm, he⟩
      · exact (hEsep.hq (off + sz + 1) (by omega) (by omega) htriB _ hxA).1 rfl
      · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
      · by_cases his : i = sz - 1
        · subst his; rw [hkm] at he
          exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off + sz) (by omega)).2 he.symm
        · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
      · exact (sub_merged_far_q ctx (k := i) (j := off + sz + 1) (by omega) (by omega) hm (by omega) (by omega)).2 he.symm
  have hqB_not_ch : ivQ C r (off + sz + 1) ∉ extractPbCharged F sM leave_s := by
    intro hc; unfold extractPbCharged at hc; simp only [Finset.mem_insert, mem_insOpt_mr] at hc
    rcases hc with he | he | ht0 | hs0 | hr0 | hrest
    · rw [H.hp, hkm] at he
      exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + sz) (j₂ := off + sz + 1) le_rfl (by omega)).2.2 he.symm
    · rw [H.hq, hkm] at he
      exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off + sz) (by omega)).2 he.symm
    · obtain ⟨_, hm, he⟩ := ht_prov _ ht0
      exact (sub_merged_far_q ctx (k := sz - 2) (j := off + sz + 1) (by omega) (by omega)
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm) (by omega) (by omega)).2
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using he.symm)
    · exact sub_upper_ne_q ctx hsmall (by omega) (hsPrev_mem _ hs0).2 rfl
    · exact sub_upper_ne_q ctx hsmall (by omega) (hrCur_mem _ hr0) rfl
    · have hfc : ivQ C r (off + sz + 1) ∉ F.charged :=
        W.hfut_ch _ (ivQ_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega) htriB)
      cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ite_true, mem_insOpt_mr] at hrest
        rcases hrest with hsm | hcF
        · exact sub_upper_ne_q ctx hsmall (by omega) (sub_rightSlot_mem ctx pinL false (by omega) hsm) rfl
        · exact hfc hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ite_false] at hrest
        exact hfc hrest
  have hqB_only : ∀ x ∈ insert (ivP C r (off + sz + 1)) F.proc, dist x (ivQ C r (off + sz + 1)) = 1 →
      x = F.qPrev ∨ x = ivP C r (off + sz + 1) := fun x hx hd => by
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact Or.inr rfl
    · rcases H.hproc x hxF with hxA | ⟨i, _, rfl | rfl⟩ | ⟨i, _, hm, rfl⟩
      · exact False.elim ((hEsep.hq (off + sz + 1) (by omega) (by omega) htriB x hxA).2 hd)
      · exact False.elim ((interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
      · by_cases he : i = sz - 1
        · subst he; exact Or.inl H.hq.symm
        · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
      · exact False.elim ((sub_merged_far_q ctx (k := i) (j := off + sz + 1) (by omega) (by omega) hm (by omega) (by omega)).1 hd)
  have hsM_sp : ∀ sm, sM = some sm →
      sm ∈ M.X ∧ sm ∉ insert (ivP C r (off + sz + 1)) F.proc ∧ sm ≠ ivQ C r (off + sz + 1) ∧
      (∀ x ∈ F.proc, dist x sm = 1 →
        x = F.qPrev ∨ (st_M_is_3 = false ∧ F.tPrev = some x) ∨ sm ∈ F.charged ∨
        (x ∈ anchor ∧ sm ∈ subEntryPending ctx pinL false)) := by
    intro sm hsm
    have hUsm := sub_rightSlot_mem ctx pinL false (by omega) hsm
    obtain ⟨hsmX, hsm_np, hsm_adj⟩ := subRunWin_sM_spec_mr ctx hsmall hsz hEsep H (fun h => by cases h) hsm
    refine ⟨hsmX, fun hx => ?_, (sub_upper_ne_q ctx hsmall (by omega) hUsm).symm, fun x hx hd => ?_⟩
    · rcases Finset.mem_insert.mp hx with he | hxF
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) hUsm).2 he.symm
      · exact hsm_np hxF
    · rcases hsm_adj x hx hd with hq | ht0 | hA
      · exact Or.inl hq
      · cases h3 : st_M_is_3 with
        | false => exact Or.inr (Or.inl ⟨rfl, ht0⟩)
        | true =>
          obtain ⟨h2, hm, rfl⟩ := ht_prov x ht0
          exact False.elim (hst3 h3 h2 hm sm hsm hd)
      · exact Or.inr (Or.inr (Or.inr hA))
  exact ⟨⟨{
    pB := ivP C r (off + sz + 1), qB := ivQ C r (off + sz + 1), sM := sM
    hpB_X := C.mem_X _, hqB_X := ivQ_mem_X C r htriB
    hs_eq := hs_eq, hr_eq := hr_eq, ht_eq := fun h => ht_eq.symm.trans h
    hsM_eq := hsM_eq'.trans (hhasR_eq rfl)
    hpB_fresh := ⟨hpB_not_proc, hpB_not_ch⟩
    hpB_only_pq := hpB_only
    hpB_ext := hpB_ext
    hpB_no_closed :=
      ⟨fun s0 hs0 => (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hsPrev_mem s0 hs0).2).1,
       fun u0 hu0 => (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hrCur_mem u0 hu0)).1,
       fun t0 ht0 => by
         obtain ⟨_, hm, rfl⟩ := ht_prov t0 ht0
         have heq : off + sz - 1 = off + (sz - 2) + 1 := by omega
         have hm' : MergedAt C r (off + (sz - 2) + 1) := by rwa [← heq]
         rw [dist_comm, heq]
         exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := off + sz + 1) (by omega) (by omega) hm').1,
       fun sm hsm => (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega)
         (sub_rightSlot_mem ctx pinL false (by omega) hsm)).1⟩
    hqB_fresh := ⟨hqB_not_proc, hqB_not_ch⟩
    hqB_only_qMpB := hqB_only
    hsM_spec := hsM_sp
  }, rfl, rfl, rfl⟩⟩

/-- **V2 Unified `SubStripCtx` `m1In` Exit (`subRunWin_extract_m1In_v2`, `E = off + sz + 2 = intLen C r`):**
Replaces the raw `(unitNbs ...).card ≤ 2` hypothesis of `subRunWin_extract_m1In_winInv3` with
`(cornerUpperL_gen C rt (intLen C rt - 3)).card ≤ 2` + `m1Delta ≤ π / 3`! -/
theorem subRunWin_extract_m1In_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (hdm_next : m1Delta C (cycShift (numIntervals_pos C) r0 (t + 1)) ≤ Real.pi / 3)
    {off sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    (hE_eq : off + sz + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hU_last : ctx.U ⟨sz - 1, by omega⟩ ⊆ v10Upper C (cycShift (numIntervals_pos C) r0 t) (off + sz))
    (hdegB : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1)))
    {anchor base : Finset Plane} {F : RunFrontier M} {P : List DP10} {pid_out : ℕ}
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) ctx pinL false anchor)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t))
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctx pinL false anchor base (sz - 1) F)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctx pinL false
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (sz - 1) (cleanWx C nodeGeom r0 rule t) ∅ anchor F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hP : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL false) F base
      (subActivePending ctx pinL false (sz - 1)) P)
    (hr0_not_qB : sz = 1 → pinL = true →
      ∀ u0, subLeftSlot ctx pinL false 0 = some u0 →
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (off + 2)) u0 ≠ 1)
    (st_M_is_3 : Bool)
    (hst3 : st_M_is_3 = true → 2 ≤ sz →
      MergedAt C (cycShift (numIntervals_pos C) r0 t) (off + sz - 1) →
      ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm →
        dist (mergedApex C (cycShift (numIntervals_pos C) r0 t) (off + sz - 1)) sm ≠ 1)
    (hqB_corner : st_M_is_3 = false →
      let r' := cycShift (numIntervals_pos C) r0 t
      (cornerUpperL_gen C r' (intLen C r' - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r' (intLen C r' - 3)).card ≤ 2 ∧
        ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm →
          dist (ivQ C r' (off + sz + 1)) sm = 1)) :
    let s := subEffRawState ctx pinL (sz - 1)
    ∃ Fmi' : M1InFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.m1In Fmi') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1In Fmi')
        (.std (poolExtractRunToM1In (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
          s.merged st_M_is_3 P)) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 2 (t + 1) (.m1In Fmi') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  let rM1 := cycShift (numIntervals_pos C) r0 (t + 1)
  let Wx := cleanWx C nodeGeom r0 rule t
  let sM := subRightSlot ctx pinL false (sz - 1)
  have hE_rt : off + sz + 2 = intLen C rt := hE_eq
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  have hrM1_next : cycNext (numIntervals_pos C) rt = rM1 := by
    dsimp only [rt, rM1]; rw [cycNext_eq_cycShift_one, cycShift_add]
  have hM1_edge : IsM1Edge C rM1 :=
    ⟨(hg.hmatch (t + 1) ht1).2.2.2.2.1 hm1_next, (hg.hm1_nt (t + 1) ht1 hm1_next).2.2⟩
  have hP0 : PrefixPrepay.SoundPool10Pre F anchor (subEntryPending ctx pinL false) P :=
    AnchoredPrepay.SoundPool10Pre.to_anchor (subActivePending_end ctx pinL false hsz ▸ hP)
  obtain ⟨hrn, _, _, _, _, hpend_done, _, ht_prov⟩ :=
    subRunWin_end_flags_mr ctx hsmall hsz (pinL := pinL) (pinR := false) (by simp) H W
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem_mr ctx hsz H
  obtain ⟨⟨S, hSpB, hSqB, hSsM⟩⟩ := subRunWin_build_extractStep_mr ctx hsmall hsz pinL
    hE_eq.symm le_rfl hEsep H W hdegB htriB st_M_is_3 false hst3
  have hlast : intVert C rt (off + sz + 2) = deg3Idx C rM1 := by
    rw [← hrM1_next, hE_eq]; exact intVert_last C rt
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C rt (off + sz + 2))) := by
    rw [prev_intVert_succ]; exact htriB
  have hdegE : (unitNbs M.X (ivP C rt (off + sz + 2))).card = 3 := by
    show (unitNbs M.X (C.poly.v (intVert C rt (off + sz + 2)))).card = 3; rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C rt (off + sz + 2)) =
      {ivP C rt (off + sz + 1), ivP C rt (off + sz + 3), ivQ C rt (off + sz + 1)} := by
    have hh := (deg3_unitNbs_of_tri_in C (intVert C rt (off + sz + 2)) hdegE htriE).2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh; exact hh
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [hrM1_next, ← hlast]; exact htriE
  have hpE_not_proc : ivP C rt (off + sz + 2) ∉ S.nextFrontier.proc := by
    intro hx; rcases Finset.mem_insert.mp hx with he | hxF
    · rw [hSpB] at he
      have hd := C.edge_dist_one (intVert C rt (off + sz + 1)); rw [intVert_next] at hd
      change dist (ivP C rt (off + sz + 1)) (ivP C rt (off + sz + 2)) = 1 at hd
      rw [he, dist_self] at hd; norm_num at hd
    · rcases H.hproc _ hxF with hxA | ⟨i, _, he | he⟩ | ⟨i, _, hm, he⟩
      · exact (hEsep.hp (off + sz + 2) (by omega) (by omega) _ hxA).1 rfl
      · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
      · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
      · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).2 he.symm
  have hS_ch_cases : ∀ v ∈ S.nextFrontier.charged,
      v = ivP C rt (off + sz) ∨ v = ivQ C rt (off + sz) ∨ F.tPrev = some v ∨
      F.sPrev = some v ∨ F.rCur = some v ∨ sM = some v ∨ v ∈ F.charged := by
    intro v hc
    have h1 : v ∈ extractPbCharged F sM false := by
      simpa only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ite_false, hSsM] using hc
    unfold extractPbCharged at h1
    simp only [Bool.not_false, ite_true, Finset.mem_insert, mem_insOpt_mr] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact Or.inl (H.hp.trans (by rw [hkm]))
    · exact Or.inr (Or.inl (H.hq.trans (by rw [hkm])))
    · exact Or.inr (Or.inr (Or.inl ht0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcF)))))
  have hpE_not_chS : ivP C rt (off + sz + 2) ∉ S.nextFrontier.charged := by
    intro hc
    rcases hS_ch_cases _ hc with he | he | ht0 | hs0 | hr0 | hsm | hcF
    · exact (interval_p_p_dist_gt_one C rt (j₁ := off + sz) (j₂ := off + sz + 2) le_rfl (by omega)).2.2 he.symm
    · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + sz) (j₂ := off + sz + 2) le_rfl (by omega)).2.2 he.symm
    · obtain ⟨_, hm, he⟩ := ht_prov _ ht0
      exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := off + sz + 2) (by omega) (by omega)
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)).2
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using he.symm)
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (hsPrev_mem _ hs0).2).2 rfl
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (hrCur_mem _ hr0)).2 rfl
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (sub_rightSlot_mem ctx pinL false (by omega) hsm)).2 rfl
    · exact W.hfut_ch _ (ivP_mem_runFutureSet C rt (E := intLen C rt) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) (by omega)) hcF
  have hWx_not_chS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases hS_ch_cases y hc with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact hWx.hp _ hy (off + sz) (by omega) (by omega) rfl
    · exact (hWx.hq _ hy (off + sz) (by omega) (by omega)
        (by simpa only [hkm] using ctx.htri (sz - 1) (by omega))).2 rfl
    · obtain ⟨_, hm, rfl⟩ := ht_prov _ ht0
      exact (hWx.ht _ hy (sz - 2) (by omega) (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)).2
        (by simp [show off + (sz - 2) + 1 = off + sz - 1 by omega])
    · have hd := sub_upper_dist_q ctx (hsPrev_mem y hs0).2; dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 2) + 1) (by omega) (by omega) (ctx.htri (sz - 2) (by omega))).1 hd
    · have hd := sub_upper_dist_q ctx (hrCur_mem y hr0); dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
    · have hd := sub_upper_dist_q ctx (sub_rightSlot_mem ctx pinL false (by omega) hsm); dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
    · exact W.hWx_ch y hy hcF
  have hp3_Wx : ivP C rt (off + sz + 3) ∈ Wx := by
    rw [mem_cleanWx_iff]
    refine ⟨by have := blockOf_lt_length nodeGeom ht1; rw [blockOf_succ] at this; exact this, ?_⟩
    change ivP C rt (off + sz + 3) = ivP C rt (intLen C rt + 1)
    rw [show off + sz + 3 = intLen C rt + 1 by omega]
  have hE_eq_v : C.poly.v (deg3Idx C rM1) = ivP C rt (off + sz + 2) := by rw [← hlast]
  have hown_S : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc := by
    change OwnedBefore C _ _ _ _ (insert S.pB F.proc)
    rw [hSpB, blockOf_succ]
    refine ownedBefore_insert C hown ?_
    refine Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .p1, ?_⟩
    have hpos : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + 1 ≤
        winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := by
      rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
    have hsub : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1 =
        winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 1) := by
      rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
    show LeftEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C rt (off + sz + 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 1), ← hsub]
    exact LeftEndpoint.p1 hpos
  have hwB_not_procS : m1ActualB C rM1 ∉ S.nextFrontier.proc :=
    ownedBefore_next_m1ActualB_notMem hg hcf ht1 hm1_next hown_S
  have hwB_ne_sM : dist S.qB (m1ActualB C rM1) = 1 → S.sM ≠ some (m1ActualB C rM1) := by
    intro hdqB hsm
    rw [hSsM] at hsm; rw [hSqB] at hdqB
    have hUsm : m1ActualB C rM1 ∈ v10Upper C rt (off + sz) :=
      hU_last (sub_rightSlot_mem ctx pinL false (by omega) hsm)
    have hcleanB : CleanAt C rt ((off + sz - 1) + 1) := by
      have htL0 : isTriEdge M.X C (intVert C rt (off + sz)) := by
        simpa only [hkm] using ctx.htri (sz - 1) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simpa only [show (off + sz - 1) + 1 + 1 = off + sz + 1 by omega] using hdegB
      · simpa only [show (off + sz - 1) + 1 + 1 = off + sz + 1 by omega] using htriB
      · simpa only [show (off + sz - 1) + 1 = off + sz by omega] using htL0
    have htriPrev : isTriEdge M.X C (C.poly.prev (deg3Idx C rM1)) := by
      rw [← hlast]; exact htriE
    exact m1ActualB_not_prev_apexUpper hrM1_next hM1_edge hdm_next (n := off + sz - 1) (by omega)
      hcleanB htriPrev (by simpa only [show (off + sz - 1) + 2 = off + sz + 1 by omega] using hdqB)
      (by simpa only [v10Upper] using hUsm)
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C rt (off + sz + 2)) (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪
        unitNbs M.X (ivP C rt (off + sz + 2)) := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)))
    simp only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ite_false, hSsM]
    unfold extractPbCharged; simp only [Bool.not_false, ite_true, Finset.mem_insert, mem_insOpt_mr]
    rcases Finset.mem_union.mp hv with hcd | hsm
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
      · rcases mem_deferred_mr.mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ht0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
        · rw [hrn] at hrn0; cases hrn0
    · rcases mem_insOpt_mr.mp hsm with hsm | h0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
      · exact False.elim (Finset.notMem_empty _ h0)
  have hact := subRunWin_active_nbs_mr ctx hsmall hsz hEsep hWx
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _)) H W ht_prov
  have hqB_ext' : st_M_is_3 = false →
      ((unitNbs M.X S.qB ∩ (insOpt S.sM F.charged \ {m1ActualB C rM1})) ∪
        (S.sM.elim ∅ fun sm =>
          if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2 := by
    intro hf
    rw [hSqB, hSsM]
    have hY_sub : unitNbs M.X (ivQ C rt (off + sz + 1)) ∩ (insOpt sM F.charged \ {m1ActualB C rM1}) ⊆
        cornerUpperL_gen C rt (intLen C rt - 3) := by
      intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      obtain ⟨hch, hne_wB⟩ := Finset.mem_sdiff.mp hsd
      unfold cornerUpperL_gen
      refine Finset.mem_erase.mpr ⟨by rw [hrM1_next]; exact Finset.notMem_singleton.mp hne_wB, ?_⟩
      rw [show intLen C rt - 3 + 1 = off + sz by omega, m1_apexUpperL_eq hrM1_next hM1_edge hE_rt]
      refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases mem_insOpt_mr.mp hch with hsm | hcF
      · have hUsm := sub_rightSlot_mem ctx pinL false (by omega) hsm
        exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) hUsm).2.symm,
          (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) hUsm).2.symm,
          (sub_upper_ne_q ctx hsmall (by omega) hUsm).symm⟩
      · exact ⟨fun h => W.hfut_ch v (h ▸ ivP_mem_runFutureSet C rt (E := intLen C rt) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega)) hcF,
          fun h => W.hfut_ch v (h ▸ ivP_mem_runFutureSet C rt (E := intLen C rt) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) (by omega)) hcF,
          fun h => F.hq_not_ch (by rw [H.hq, hkm, ← h]; exact hcF)⟩
    rcases hqB_corner hf with hle1 | ⟨hcard, hsm_adj⟩
    · have hZ_le1 : (sM.elim (∅ : Finset Plane) fun sm =>
          if dist (ivQ C rt (off + sz + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm}).card ≤ 1 := by
        cases sM with
        | none => simp
        | some sm =>
          dsimp only [Option.elim_some]
          split_ifs
          · simp
          · rw [Finset.card_singleton]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_le_card hY_sub).trans hle1) hZ_le1)
    · have hempty : (sM.elim (∅ : Finset Plane) fun sm =>
          if dist (ivQ C rt (off + sz + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm}) = ∅ := by
        cases hs : sM with
        | none => rfl
        | some sm =>
          dsimp only [Option.elim_some]
          rw [if_pos (Or.inl (hsm_adj sm hs))]
      rw [hempty, Finset.union_empty]
      exact (Finset.card_le_card hY_sub).trans hcard
  obtain ⟨FM, hprocM, hchM_sub, _, _, hcovM, hPM⟩ :=
    outer_extractRunToM1In_v2_cov C rM1 hM1_edge
      (by rw [hkm, next_intVert, next_intVert]; exact hlast.symm)
      W.hcov hP0 S (hSsM.symm ▸ hpend_done)
      (by rw [hkm, next_intVert, hSpB]) (by rw [hkm, next_intVert]; exact htriB)
      (by rw [hkm, next_intVert, ← hlast, hSqB])
      (by rw [hE_eq_v]; exact hpE_not_proc)
      (by rw [hE_eq_v]; exact hpE_not_chS)
      (by rw [hE_eq_v, hSqB]; exact fun h => by have hd := (ivQ_dists C rt (off + sz + 1)).2; rw [h, dist_self] at hd; norm_num at hd)
      (by
        rw [hE_eq_v]; intro x hx hd
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · rfl
        · exfalso
          rcases H.hproc x hxF with hxA | ⟨i, _, rfl | rfl⟩ | ⟨i, _, hm, rfl⟩
          · exact (hEsep.hp (off + sz + 2) (by omega) (by omega) x hxA).2 hd
          · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
          · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
          · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).1 hd)
      (by
        rw [hE_eq_v, Finset.eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        rw [hnbE] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact hch)
        · exact hWx_not_chS _ hp3_Wx hch
        · exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact hch))
      (fun x hx hd => (S.hqB_only_qMpB x (Finset.mem_insert_of_mem hx) hd).resolve_right (fun h => S.hpB_fresh.1 (h ▸ hx)))
      ⟨fun s0 hs0 hd => by
        rw [hSqB] at hd
        obtain ⟨_, hUs⟩ := hsPrev_mem s0 hs0
        have hfar := sub_upper_far_q_right ctx hsmall (i := ⟨sz - 2, by omega⟩) (k := off + sz + 1)
          (by dsimp only; omega) (by omega) hUs
        exact hfar.2.1 (by rw [dist_comm]; exact hd),
       fun u0 hu0 hd => by
        rw [hSqB] at hd; rw [H.hr] at hu0
        by_cases h0 : sz - 1 = 0
        · rw [ite_eq_left h0] at hu0
          cases hpL : pinL with
          | false =>
            exact sub_leftSlot_not_next ctx hsmall false false (i := 0) (by omega)
              (fun _ _ => Or.inl rfl) (hpL ▸ hu0) (by simpa only [show off + 0 + 2 = off + sz + 1 by omega] using hd)
          | true =>
            exact hr0_not_qB (by omega) hpL u0 hu0 (by simpa only [show off + 2 = off + sz + 1 by omega] using hd)
        · rw [ite_eq_right h0] at hu0; unfold subColLeftOpen at hu0; split_ifs at hu0
          exact sub_leftSlot_not_next ctx hsmall pinL false (i := sz - 1) (by omega)
            (fun _ h => absurd h h0) (by simpa only [show sz - 1 - 1 + 1 = sz - 1 by omega] using hu0)
            (by simpa only [show off + (sz - 1) + 2 = off + sz + 1 by omega] using hd),
       fun t0 ht0 hd => by
        rw [hSqB] at hd
        obtain ⟨_, hm, rfl⟩ := ht_prov t0 ht0
        exact (sub_merged_far_q ctx (k := sz - 2) (j := off + sz + 1) (by omega) (by omega)
          (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)
          (by omega) (by omega)).1 (by rw [dist_comm]; simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hd)⟩
      hwB_not_procS hwB_ne_sM hqB_ext' hrn
      (by
        rw [hE_eq_v]; intro x hx v hv
        rcases hx with (rfl | rfl | ht0) | rfl | rfl
        · have hv1 := hact.1 hv
          rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
          · rcases Finset.mem_insert.mp hv2 with rfl | hcd
            · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl rfl)))))
            · exact htarget_of_cd v hcd
        · have hv1 := hact.2.1 rfl hv
          rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
          · rcases Finset.mem_insert.mp hv2 with rfl | hcd
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
            · exact htarget_of_cd v hcd
        · exact htarget_of_cd v (hact.2.2 x ht0 hv)
        · rw [hSpB] at hv
          have hnbB' := (deg4_tri_tri_unitNbs C (intVert C rt (off + sz + 1)) hdegB
            (by rw [prev_intVert_succ]; simpa only [hkm] using ctx.htri (sz - 1) (by omega)) htriB).2.2.2.2.2.2.2
          rw [prev_intVert_succ, next_intVert] at hnbB'; rw [hnbB'] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inl (H.hp.trans (by rw [hkm])).symm))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl (H.hq.trans (by rw [hkm])).symm)))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
        · have hvX := (Finset.mem_filter.mp hv).1
          have hdv : dist (ivQ C rt (off + sz + 1)) v = 1 := by rw [← hSqB]; exact (Finset.mem_filter.mp hv).2
          by_cases hvP : v ∈ insert S.pB F.proc
          · rcases S.hqB_only_qMpB v hvP (by rw [dist_comm, hSqB]; exact hdv) with rfl | rfl
            · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deferred_mr.mpr (Or.inr (Or.inl rfl)))))
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · have hvNotF : v ∉ F.proc := fun h => hvP (Finset.mem_insert_of_mem h)
            by_cases hvE' : v ∈ subEntryPending ctx pinL false
            · exact htarget_of_cd v (hpend_done hvE')
            · by_cases hvWx' : v ∈ Wx
              · rw [mem_cleanWx_iff] at hvWx'
                obtain ⟨_, hve⟩ := hvWx'
                have hv_eq : v = ivP C rt (off + sz + 3) := by
                  rw [hve]
                  show C.poly.v _ = C.poly.v (intVert C rt (off + sz + 3))
                  rw [show off + sz + 3 = intLen C rt + 1 by omega,
                    intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (intLen C rt + 1),
                    ← Nat.add_assoc, ← winOffExt_blockOf_succ C r0 ht]
                exact Finset.mem_union_right _ (by rw [hnbE, hv_eq]; simp)
              · by_cases hvFut : v ∈ runFutureSet C rt (intLen C rt) (off + (sz - 1) + 1)
                · rcases ((mem_runFutureSet_iff C rt (intLen C rt) (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, _, _, rfl⟩ | ⟨j, _, _, rfl⟩
                  · have hj_cases : j = off + sz + 1 ∨ j = off + sz + 2 := by omega
                    rcases hj_cases with rfl | rfl
                    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
                    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                  · have hj_eq : j = off + sz + 1 := by omega
                    subst hj_eq; rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
                · have hnotW : v ∉ Wx ∪ runFutureSet C rt (intLen C rt) (off + (sz - 1) + 1) ∪ ∅ ∪ subEntryPending ctx pinL false := by
                    simp [hvWx', hvFut, hvE']
                  exact htarget_of_cd v (Finset.mem_union_left _ (W.hcompl v hvX hnotW hvNotF)))
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) FM.proc := by
    rw [hprocM]
    refine ownedBefore_insert C (ownedBefore_insert C hown_S (Or.inl ?_)) (Or.inr ?_)
    · rw [← hlast, hE_eq, intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (intLen C rt),
        blockOf_succ, ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
    · rw [hSqB, blockOf_succ]
      refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .q0, ?_⟩
      show LeftEndpoint C _ _ _ _ .q0 (qInt (C.poly.v (intVert C rt (off + sz + 1))) (C.poly.v (intVert C rt (off + sz + 2))))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 1),
        intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 2)]
      have hpos : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + 1 ≤
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      have hsub1 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1 =
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      have hsub0 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) =
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 2) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      rw [← hsub1, ← hsub0]
      exact LeftEndpoint.q0 hpos (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact htL))
  have hpNext_not_ch : C.poly.v (C.poly.next (deg3Idx C rM1)) ∉ FM.charged := by
    intro hc
    have hc1 := hchM_sub hc
    have hpN_eq : C.poly.v (C.poly.next (deg3Idx C rM1)) = ivP C rt (off + sz + 3) := by
      rw [← hlast, next_intVert]
    rcases Finset.mem_insert.mp hc1 with he | hcS
    · rw [hSpB] at he
      have hprev : C.poly.prev (deg3Idx C rM1) = intVert C rt (off + sz + 1) := by
        rw [← hlast, prev_intVert_succ]
      exact C.poly.prev_ne_next (deg3Idx C rM1) (C.poly.v_inj (by rw [hprev]; exact he.symm))
    · exact hWx_not_chS _ (hpN_eq ▸ hp3_Wx) hcS
  have ⟨hJ, hSnd, hW3⟩ :=
    winInv3V2_finish_nonM1_m1In (pid_out := pid_out) ht ht1 hm1_next htL hown1 hpNext_not_ch hcovM hPM
  exact ⟨FM, hJ, hSnd, hW3⟩

/-! ## Section 5: V2 M1-Entry Wrappers for `A5`/`Ant`, `E5_*`/`Ent_*`, `mnti`, and `S3nt` -/

/-- **Universal V2 `fromM1` Non-Tri Preparation (`preBodyStd_of_winInv3V2_m1_nt`):**
Closes `WinInv3V2 ... t (.m1 Fm)` + `SoundJuncPoolV2 ... (.m1 Fm) (.m1 P)` into
`PreBodyStd ... t F'` (`F'.qCur = none, F'.sCur = none, F'.preSet = ∅`) with
`SoundPool13 F' (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))` whenever
`(nodeGeom (rule.nodes[t]'ht)).t0 = false`. -/
theorem preBodyStd_of_winInv3V2_m1_nt {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {pid_in em_in : Nat}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 P))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm)) :
    ∃ F' : Frontier M,
      F'.proc = Fm.proc ∧ F'.pCur = Fm.pCur ∧ F'.qCur = none ∧ F'.sCur = none ∧
      SoundPool13 F' (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)) ∧
      PreBodyStd C nodeGeom r0 rule t F' := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
  let iCur := deg3Idx C r
  have hb_lt : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht.le
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have hnt_cur : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 ht0f hnm1
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
  have hm := hinv.hinv.hm1 Fm rfl
  have hM1_prev : IsM1Edge C rM1 := ⟨hm.2.1, hm.2.2.1⟩
  have hnext_rM1 : cycNext (numIntervals_pos C) rM1 = r := by
    dsimp only [rM1, r]
    have ht_pos : 0 < t := hm.1
    rw [cycNext_eq_cycShift_one, cycShift_add, show (t - 1) + 1 = t by omega]
  set wB := m1ActualB C rM1
  have hwB_bd : wB ∈ bdIntNbs M.X C iCur := by
    dsimp only [wB, iCur]
    rw [← hnext_rM1]
    exact (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1
  have hwB_nb_iCur : wB ∈ unitNbs M.X (C.poly.v iCur) :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_bd).2).2
  have hwB_nb_pCur : wB ∈ unitNbs M.X Fm.pCur := by rwa [hcov.1.hpCur]
  have hwB_X : wB ∈ M.X := (Finset.mem_filter.mp hwB_nb_iCur).1
  have hwB_ne_pP : wB ≠ C.poly.v (C.poly.prev iCur) := (Finset.mem_erase.mp hwB_bd).1
  have hwB_ne_pN : wB ≠ C.poly.v (C.poly.next iCur) :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_bd).2).1
  have hwB_fr := winInvV2_m1_wB_fresh hg hcf ht.le hcov.1 hinv.hinv wB hwB_nb_pCur hwB_ne_pP
  have hwB_np : wB ∉ Fm.proc := hwB_fr.1
  have hpN_fr := winInv_pNext_fresh hg hcf ht.le hb_lt hcovL hinvL.h2.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  obtain ⟨_, _, _, _, hwB_nbs⟩ := deg3_exists_unique_intNb C iCur (deg3Idx_deg C r)
  -- Actually `deg3` vertex `iCur` has `unitNbs M.X (C.poly.v iCur) = {prev, next, wB}`!
  have hnbs_iCur : unitNbs M.X (C.poly.v iCur) =
      {C.poly.v (C.poly.prev iCur), C.poly.v (C.poly.next iCur), wB} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · refine Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩
        rw [dist_comm]; have he1 := C.edge_dist_one (C.poly.prev iCur); rwa [C.poly.next_prev] at he1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one _⟩
        · rw [Finset.mem_singleton] at hx2; subst hx2; exact hwB_nb_iCur
    · rw [deg3Idx_deg C r]
      have h12 : C.poly.v (C.poly.prev iCur) ≠ C.poly.v (C.poly.next iCur) := fun h =>
        C.poly.prev_ne_next iCur (C.poly.v_inj h)
      rw [Finset.card_insert_of_notMem
            (by rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, hwB_ne_pP.symm⟩),
          Finset.card_insert_of_notMem
            (by rw [Finset.mem_singleton]; exact hwB_ne_pN.symm),
          Finset.card_singleton]
  let F1 : Frontier M :=
    { proc := Fm.proc
      hproc_sub := Fm.hproc_sub
      charged := insert wB (insOpt Fm.qLeft Fm.charged)
      hcharged_sub := Finset.insert_subset hwB_X
        (insOpt_subset Fm.hcharged_sub (fun q hq => (Fm.hq_sub q hq).1))
      pCur := Fm.pCur
      hp_mem := Fm.hp_mem
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hwB_np (h ▸ Fm.hp_mem),
          notMem_insOpt Fm.hp_not_ch (fun q hq => (Fm.hq_sub q hq).2.2)⟩
      qCur := none
      sCur := none
      hq_sub := fun _ h => by cases h
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h
      preSet := ∅ }
  have h1pCur_cov : unitNbs M.X F1.pCur ⊆ insert (C.poly.v (C.poly.next iCur)) F1.charged := by
    intro v hv
    change v ∈ unitNbs M.X Fm.pCur at hv
    rw [hcov.1.hpCur, hnbs_iCur] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inr hcov.1.hpPrev_ch)))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hFcov1 : FrontierCov C F1 iCur :=
    { hpCur := hcov.1.hpCur
      hpPrev_ch := Finset.mem_insert_of_mem (mem_insOpt_mr.mpr (Or.inr hcov.1.hpPrev_ch))
      hq_tri := fun _ h => by cases h
      hpre_nb := Finset.empty_subset _
      hcov_inner := fun x hx hne v hv => by
        rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx hne hv) with hk | hnb
        · rcases Finset.mem_insert.mp hk with rfl | hqc
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self Fm.pCur))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hqc))
        · rcases Finset.mem_insert.mp (h1pCur_cov hnb) with heq | hc1
          · exfalso
            have hx_cur : x = C.poly.v iCur :=
              hpN_fr.2.2 x hx (by rw [← heq]; exact (Finset.mem_filter.mp hv).2)
            exact hne (by show x = Fm.pCur; rw [hcov.1.hpCur]; exact hx_cur)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc1) }
  -- Soundness of `DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)` on `F1`:
  have hP1 : SoundPool13 F1 (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)) := by
    obtain ⟨d0, hd0_mem, hsd0⟩ := hpool
    have hprev_r : cycPrev (numIntervals_pos C) r = rM1 := by
      rw [← hnext_rM1, cycPrev_cycNext]
    have hsd0_wB : SoundM1OutV2 wB Fm d0 := by
      dsimp only [wB]; rwa [← hprev_r]
    have hsd1_close : SoundDP13
        { m1BaseFrontier Fm with preSet := insert wB Fm.preSet }
        (closeM1NonTri d0) := hsd0_wB.closeNonTri_sound hwB_np
    have hQ : SoundPool13
        { m1BaseFrontier Fm with preSet := insert wB Fm.preSet }
        (poolCloseM1NonTri P) :=
      soundPool_paretoMap (leB := DP13.leBool)
        (fun _ _ hle hs => SoundDP13.mono_leBool hle hs)
        (SA := fun d => d = d0) (fun _ h => h ▸ hsd1_close) ⟨d0, hd0_mem, rfl⟩
    obtain ⟨d1, hd1_mem, hsd1⟩ := hQ
    -- Wait: `(closeM1NonTri d0)` dominates or is dominated by `d1 ∈ poolCloseM1NonTri P`!
    -- Even better: `d1.chargeXp 1` is sound on `F1` directly from `SoundDP13 { m1BaseFrontier Fm with preSet := insert wB Fm.preSet } d1`!
    have hcx_sound : ∀ d : DP13,
        SoundDP13 { m1BaseFrontier Fm with preSet := insert wB Fm.preSet } d →
        SoundDP13 F1 (d.chargeXp 1) := by
      intro d hsd s hgt
      have hcx : (d.chargeXp 1).get s =
          (let v := d.get s; if v ≤ NEG then NEG else if s.xp then v + W_N else v) := by
        unfold DP13.chargeXp; simp [DP13.get_ofFn]
      rw [hcx] at hgt ⊢
      have hv_gt : NEG < d.get s := by
        by_contra hle; push Not at hle; simp [hle] at hgt
      simp only [not_le.mpr hv_gt, ↓reduceIte] at hgt ⊢
      obtain ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp, _, _, hwPre, hsc⟩ := hsd s hv_gt
      refine ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp,
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => absurd h (Finset.notMem_empty _)), ?_⟩
      dsimp only [Frontier.penScorePre, F1, m1BaseFrontier] at hsc ⊢
      have hnb_le : ((openNbPlane M.X T ∩ (insert wB (insOpt Fm.qLeft Fm.charged) ∪ pre')).card : Int) ≤
          ((openNbPlane M.X T ∩ (insOpt Fm.qLeft Fm.charged ∪ pre')).card : Int) + (if s.xp then 1 else 0) := by
        cases hxp_b : s.xp with
        | true =>
          have hsub_i : openNbPlane M.X T ∩ (insert wB (insOpt Fm.qLeft Fm.charged) ∪ pre') ⊆
              insert wB (openNbPlane M.X T ∩ (insOpt Fm.qLeft Fm.charged ∪ pre')) := by
            intro v hv
            rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
            rcases hv.2 with (rfl | h1) | h2
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h2⟩)
          exact_mod_cast le_trans (Finset.card_le_card hsub_i) (Finset.card_insert_le _ _)
        | false =>
          have hp_not_T : Fm.pCur ∉ T := fun h => by have := hxp.mp h; simp [hxp_b] at this
          have hsub_i : openNbPlane M.X T ∩ (insert wB (insOpt Fm.qLeft Fm.charged) ∪ pre') ⊆
              openNbPlane M.X T ∩ (insOpt Fm.qLeft Fm.charged ∪ pre') := by
            intro v hv
            rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
            rcases hv.2 with (rfl | h1) | h2
            · have hvE : wB ∈ openNbPlane M.X (T.erase Fm.pCur) := by
                simpa only [Finset.erase_eq_of_notMem hp_not_T] using hv.1
              exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ (hwPre wB (Finset.mem_insert_self _ _) hvE)⟩
            · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩
            · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h2⟩
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact_mod_cast Finset.card_le_card hsub_i
      have hWN : W_N ≤ 0 := by decide
      have hm_le := mul_le_mul_of_nonpos_left hnb_le hWN
      cases hxp_b : s.xp <;> simp [hxp_b] at hsc hm_le ⊢ <;> linarith
    exact soundPool_paretoMap (leB := DP13.leBool)
      (fun _ _ hle hs => SoundDP13.mono_leBool hle hs)
      hcx_sound ⟨d1, hd1_mem, hsd1⟩
  have hpP_not_fut : C.poly.v (C.poly.prev iCur) ∉ futureSelSet C i₀ off blocks b :=
    winInv_pPrev_notMem_futureSel hg hcf ht.le
  have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks b,
      ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
    intro v hv x hx hne hdx
    exfalso
    have hv_nb : v ∈ unitNbs M.X Fm.pCur :=
      winInv_proc_no_future_adj hg hcf ht.le hcovL hinvL.h2.hinv.hown
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
        (fun _ h => nomatch h) hv hx (by rw [← hcov.1.hpCur]; exact hne) hdx
    by_cases hvpN : v = C.poly.v (C.poly.next iCur)
    · subst hvpN
      exact hne (by show x = Fm.pCur; rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hdx)
    · exact winInv_w0_notMem_futureSel hg hcf ht hnt_cur (by rw [← hcov.1.hpCur]; exact hv_nb) hvpN hv
  obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
    frontierCov_erase_futureSel C hFcov1 hP1 (futureSelSet C i₀ off blocks b) hpP_not_fut hno_nb1
  let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks b)
  have hpN_fut : C.poly.v (C.poly.next iCur) ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  refine ⟨F2, h2p, h2pc, h2q, h2s, hP2,
    ⟨(by change OwnedBefore C i₀ off blocks b F2.proc; rw [h2p]; exact hinv.hinv.hown),
     hdisj2, hFcov2, h2pre,
     (fun _ h => by rw [h2s] at h; cases h), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _ v hv
    by_cases hvpN : v = C.poly.v (C.poly.next iCur)
    · exact hvpN ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
        winInv_w0_notMem_futureSel hg hcf ht hnt_cur (by rw [← hFcov2.hpCur]; exact hv) hvpN
      have hv_in1 : v ∈ F1.charged :=
        (Finset.mem_insert.mp (h1pCur_cov (by rwa [← h2pc]))).resolve_left hvpN
      exact Finset.mem_sdiff.mpr ⟨hv_in1, hv_nfut⟩
  · intro hb y hyX hy
    have hy_fut : y ∈ futureSelSet C i₀ off blocks b :=
      (mem_futureSelSet_iff ..).mpr ⟨hyX, b, hb, .deep, le_rfl, hy⟩
    refine ⟨Finset.disjoint_right.mp hdisj2 hy_fut, fun x hx => ?_⟩
    have hxFm : x ∈ Fm.proc := by change x ∈ F1.proc; rwa [← h2p]
    exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv (fun _ h => nomatch h) hyX hy).2 x hxFm
  · refine ⟨by rw [h2p]; exact hpN_fr.1, Finset.disjoint_right.mp hdisj2 hpN_fut,
      fun x hx hd => by
        have hxFm : x ∈ Fm.proc := by change x ∈ F1.proc; rwa [← h2p]
        rw [h2pc]; show x = Fm.pCur; rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hxFm hd⟩
  · intro _ ht0T; rw [ht0f] at ht0T; cases ht0T
  · intro _ _ _ hq; rw [h2q] at hq; cases hq

/-- **V2 `A5`/`M1` Plain-Prefix Entry (`a5_from_m1_plainMid_v2`):**
Combines `m1GeomLift_winInv3` (pure geometry) with `a5_from_m1_entry_compl` (DP soundness on `Fm`). -/
theorem a5_from_m1_plainMid_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {pid_in em_in : Nat}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 P))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm))
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) :
    ∃ F1 : Frontier M,
      PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) ∧
      PlainMid C r0 t W (m1BaseFrontier Fm) 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (DPEval.poolStepA5FromM1 P) := by
  classical
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
  have hP_dummy : SoundPoolM1Out (m1GeomLift Fm) [DP14.ofFn (fun _ => NEG)] :=
    ⟨DP14.ofFn (fun _ => NEG), List.mem_singleton_self _, fun s h => by
      rw [DP14.get_ofFn] at h; exact absurd h (lt_irrefl _)⟩
  obtain ⟨_, hbaseL, _, _, _⟩ :=
    a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0 hD hcovL hP_dummy hinvL.h2 hW hdeg1 htri1
  have hbase : PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) := hbaseL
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
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht.le
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have htri : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have htri0 : isTriEdge M.X C (intVert C r 0) := by rw [intVert_zero]; exact htri
  have hm := hinv.hinv.hm1 Fm rfl
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) :=
    hinv.hinv.hch_disj (fun _ h => nomatch h)
  have hqB_fut : qB ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qB, pN]; rw [← hsh_n, ← hsh_b]
         exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hpN_fut : pN ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pN]; rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hpN_fr := winInv_pNext_fresh hg hcf ht.le hb_lt hcovL hinvL.h2.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN_fr := winInv_qNext_fresh hg hcf ht.le hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcovL
    hinvL.h2.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hp2_free : ivP C r 2 ∉ insOpt Fm.qLeft Fm.charged :=
    (hbase.hdeep hb_lt (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl (by omega))).1
  have hq1_free : ivQ C r 1 ∉ insOpt Fm.qLeft Fm.charged :=
    (hbase.hdeep hb_lt (ivQ_mem_X C r htri1) (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)).1
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hFcov1, hcompl1, hWch1, hP1⟩ :=
    a5_from_m1_entry_compl C r htri hcov.1 hpool.toSoundPoolM1Out
      hpN_fr.1
      (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => (hpN_fr.2.1 _ rfl q hq).1)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
      (hg.hT_bound t ht hnm1) (by change 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t); omega) hdeg1 htri1 hp2_free hq1_free
      hqN_fr.1
      (Finset.disjoint_right.mp hch_d hqB_fut)
      (fun q hq => hqN_fr.2.1 _ rfl q hq)
      (fun x hx hd => by
        rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
        · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
        · cases hEq; exact Or.inr hqL)
      W (hW.hp 1 le_rfl (by omega)) (hW.hp 2 (by omega) (by omega))
      (hW.hq 0 (by omega) htri0) (hW.hq 1 (by omega) htri1)
  have hown0 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) Fm.proc := by
    rw [blockOf_succ]
    exact ownedBefore_step_of_mem C hb_lt hinv.hinv.hown (fun _ => ⟨.deep, by
      rw [hsh_b]; dsimp only [iCur]; rw [← intVert_zero]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  have hown1 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F1.proc := by
    rw [h1p, blockOf_succ]
    exact ownedBefore_insert C (by simpa [blockOf_succ] using hown0)
      (Or.inr ⟨b, Nat.lt_succ_self _, hb_lt, .deep, interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)⟩)
  refine ⟨F1, hbase, ⟨hFcov1, h1s, h1pre, ?_, ?_, ?_, hcompl1⟩, hown1, hP1⟩
  · intro k hk _
    have he : k = 0 := by omega
    subst he
    exact h1q
  · intro x hx; rw [h1p] at hx
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inr ⟨1, le_rfl, le_rfl, he⟩
    · exact Or.inl hx
  · intro v hv
    by_cases hVW : v ∈ W
    · rcases hWch1 v hVW hv with hp | hq | hc
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by simpa only [intVert_zero] using hp.trans hcov.1.hpCur⟩)))
      · exact Or.inl (mem_insOpt_mr.mpr (Or.inl hq))
      · exact Or.inl (mem_insOpt_mr.mpr (Or.inr hc))
    · exact Or.inr (Or.inr (Or.inl ⟨F1.hcharged_sub hv, hVW⟩))

/-- **V2 `D = 3` `A5`/`Ant` Step from `M1OutFrontier` (`a5_ant_from_m1_three_v2`).** -/
theorem a5_ant_from_m1_three_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card ≤ 4)
    (htri : ∀ j, 1 ≤ j → j < 3 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fm : M1OutFrontier M} {P : List DP14} {pid_in pid_out em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 P))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm)) :
    ∃ G : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.std G) ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std G)
        (.std (if et0 then
          poolStepPlain13 0 true true false (poolStepPlain13 0 true true false (poolStepA5FromM1 P))
         else
          poolStepPlain13 0 true true false
            (poolStepPlain13 0 true false false
              (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))))) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 0 (t + 1) (.std G) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hW := OuterS3Exec.plainW_junc hg hcf ht hnm1 (juncThirdSep_of_lastNt hg hcf ht hnm1)
  cases het : et0 with
  | true =>
    have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
    obtain ⟨F1, hbase, hmid, hown, hP1⟩ :=
      a5_from_m1_plainMid_v2 hg hcf ht hnm1 ht0' (by omega) hcov hpool hinv hW
        (by simpa [het] using hdeg1) (htri 1 le_rfl (by decide))
    have htr0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
    have he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
        ((fun _ : ℕ => true) j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :=
      fun j hj => ⟨fun _ => if hj0 : j = 0 then hj0 ▸ htr0 else htri j (by omega) (by omega), fun _ => rfl⟩
    obtain ⟨F2, hmid2, hown2, hP2⟩ :=
      plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega) hmid hown hP1 he
        (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 0) (by omega)).2) 0
        (plainK_ext_le hT he (k := 1) (by omega) (by simpa using hdeg2))
    obtain ⟨G, hGcov, hGP, hGinv2⟩ :=
      plainB_stepLast_finish hg hcf ht hnm1 hbase hW
        (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
        (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 1) (by omega)).2)
    exact ⟨G, hGcov, hGP, winInv3V2_of_std_sNone (by decide) (hGinv2.hs_of_ne1 (by decide) G rfl) hGinv2.hinv⟩
  | false =>
    have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
    have hnt0 : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0' hnm1
    obtain ⟨F0, _, _, hq0, hs0, hPF0, hpre0⟩ :=
      preBodyStd_of_winInv3V2_m1_nt hg hcf ht hnm1 ht0' hcov hpool hinv
    have hbase : PlainBase C nodeGeom r0 rule t F0 :=
      { hpCur := hpre0.hcov.hpCur
        hq_none := hq0
        hdeep := hpre0.hdeep
        hpNext := hpre0.hpNext_fr.2.2
        hjunc := fun v hv hfut _ =>
          Finset.disjoint_left.mp hpre0.hdisj hv
            (futureSelSet_anti C _ _ _ (by rw [blockOf_succ]; omega) hfut) }
    let e : ℕ → Bool := fun k => decide (k ≠ 0)
    have he : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
        (e k = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [e, hnt0]
      · simp [e, hk0, htri k (by omega) (by omega)]
    obtain ⟨F1, hmid1, hown1, hP1⟩ :=
      left_defect_step0_std hg ht hnm1 (by omega) hpre0 hPF0 hs0
        false (by rw [hq0]; rfl) hW he 1
        (plainK_ext_le hT he (k := 0) (by omega) (by simpa [e, het] using hdeg1))
    obtain ⟨F2, hmid2, hown2, hP2⟩ :=
      plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega) hmid1 hown1 hP1 he
        (fun h0 _ => False.elim (hnt0 h0)) 0
        (plainK_ext_le hT he (k := 1) (by omega) (by simpa [e] using hdeg2))
    obtain ⟨G, hGcov, hGP, hGinv2⟩ :=
      plainB_stepLast_finish hg hcf ht hnm1 hbase hW
        (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
        (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 1) (by omega)).2)
    have hGP' : SoundPool13 G
        (poolStepPlain13 0 true true false
          (poolStepPlain13 0 true false false
            (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))))) := by
      change SoundPool13 G _ at hGP
      simpa [e] using hGP
    exact ⟨G, hGcov, hGP',
      winInv3V2_of_std_sNone (by decide) (hGinv2.hs_of_ne1 (by decide) G rfl) hGinv2.hinv⟩

/-- **V2 First Plain Step `p_0 → p_1` from `.m1 Fm` (`sub_plain_step0_m1_v2`, `D ≥ 4`):**
Drop-in V2 replacement for `sub_plain_step0_m1`, feeding `a5_ant_v10_plainMid_run` (`A5`, `Ant`,
`E5_*`, `Ent_*`) directly under `WinInv3V2`! -/
theorem sub_plain_step0_m1_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    {Fm : M1OutFrontier M} {P : List DP14} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 P))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm)) :
    ∃ B F1 : Frontier M,
      F1.qCur.isSome = et0 ∧
      PlainBase C nodeGeom r0 rule t B ∧
      PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      SoundPool13 F1 (if et0 then poolStepA5FromM1 P
        else poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hD_rt : 4 ≤ intLen C rt := hD
  have hW : PlainW C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) := by
    apply plainW_of_future hg ht hnm1
    intro y hy k hk hd
    have hk_rt : k + 2 ≤ intLen C rt := hk
    by_cases he : k + 2 = intLen C rt
    · obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
      have hh := dist_prev_next_ne_one C (intVert C rt (k + 2))
      rw [show k + 2 = k + 1 + 1 by omega, prev_intVert_succ, next_intVert] at hh
      have hy_eq : y = C.poly.v (intVert C rt (k + 2 + 1)) := by
        rw [hye, ← he]
      exact False.elim (hh (by simpa only [ivP, hy_eq] using hd))
    · exact False.elim ((deep_cleanWx_sep hcf ht hnm1
        (interval_p_leftDeep hg ht hnm1 (j := k + 1) (by omega)) hy).2.1 hd)
  cases het : et0 with
  | true =>
    have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
    have htr0 : isTriEdge M.X C (intVert C rt 0) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
    obtain ⟨F1, hbase, hmid, ho, hP1⟩ := a5_from_m1_plainMid_v2 hg hcf ht hnm1 ht0'
      (by omega) hcov hpool hinv hW (by simpa [het] using hdeg1) htri1
    have hq1 : F1.qCur.isSome = true := by rw [hmid.hq_some 0 rfl htr0]; rfl
    exact ⟨_, F1, hq1, hbase, hmid, by simpa only [blockOf_succ] using ho, by simpa using hP1⟩
  | false =>
    have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
    have hnt0 : ¬ isTriEdge M.X C (intVert C rt 0) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0' hnm1
    obtain ⟨F0, _, _, hq0, hs0, hPF0, hpre0⟩ :=
      preBodyStd_of_winInv3V2_m1_nt hg hcf ht hnm1 ht0' hcov hpool hinv
    let e : ℕ → Bool := fun k => decide (isTriEdge M.X C (intVert C rt k))
    have he : ∀ k, k < intLen C rt → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) :=
      fun k _ => by simp [e]
    have he0 : e 0 = false := by simp [e, hnt0]
    have he1 : e 1 = true := (he 1 (by omega)).mpr htri1
    obtain ⟨F1, hm, ho, hP1⟩ :=
      left_defect_step0_std hg ht hnm1 (by omega) hpre0 hPF0 hs0
        false (by rw [hq0]; rfl) hW he 1
        (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by omega)
          (by rw [Nat.zero_add, he0, he1]; simpa [het] using hdeg1))
    obtain ⟨B, hb, hmB⟩ := plainBase_of_std_nt_prefix hg ht hnm1 ht0' (by omega) hpre0 hm
    have hq1 : F1.qCur.isSome = false := by
      cases hh : F1.qCur with
      | none => rfl
      | some q =>
        have htr := (hm.hcov.hq_tri q hh).1
        rw [prev_intVert_succ] at htr
        exact False.elim (hnt0 htr)
    exact ⟨B, F1, hq1, hb, hmB, by simpa only [blockOf_succ] using ho, by simpa [he0] using hP1⟩

end Erdos1066.Lower19_72.OuterRuleSound
