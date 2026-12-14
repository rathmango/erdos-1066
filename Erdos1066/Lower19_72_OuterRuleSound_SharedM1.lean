module

public import Erdos1066.Lower19_72_OuterRuleSound_Tables

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-!
# Step 5b (Part 2): `WinInv3V2`, Generic `SharedEntryPayloadV2`, `em = 2` M1 Reservations,
# and Exact M1-Entry Special-Case Steps (`triD1` & `m5e`/`mnte` `D = 3`)

Provides the path-refutation junction invariant `WinInv3V2` across occurring rule windows:
1. **`M1InCovV2`, `JuncCovV2`, `WinInvV2`, `SharedEntryPayloadV2`, `WinInv3V2`:**
   - Resolves `M1` `em_out = 2` exit typing (`(∃ Fmi, F = .m1In Fmi) ↔ (em_in = 2 ∧ ∀ Fm, F ≠ .m1 Fm)`),
   - Carries `SharedEntryPayloadV2` across non-`CleanStrip` `em = 1` junctions (`LFreeAt` and `Mid5LawAL`),
     upgrading back to `OuterWinInv3.WinInv3` whenever `LFreeAt ∧ v10ColState = .st2`,
   - Re-defers `{m1ActualB}` via `OuterPreSwap` before `extractRunToM1In` so `em_out = 2` exits use
     `(cornerUpperL_gen).card ≤ 2`, and tracks `qLeft = some m1ActualA` (or `(t = 1 ∧ la = 0 ∧ pid = 9)`)
     on `em_in = 2` `.m1` entries so `initRunFromM1` uses `(cornerUpperR_gen \ {sOpt}).card ≤ 1`.
2. **Exact M1-Entry `D = 1` / `D = 3` Special Cases:**
   - `winInv3_step_triD1_fromM1_exact` (matching `CertRule.poolStepTriD1JuncExact`, `ext = 0`),
   - `winInv3_step_d3_fromM1_exact` (matching `CertRuleClean01.clean01_edge_d3_m1` on `m5e`/`mnte` `D = 3`).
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
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertRule

private lemma mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma mem_insOpt_of_mem {o : Option Plane} {s : Finset Plane} {x : Plane} (hx : x ∈ s) :
    x ∈ insOpt o s :=
  mem_insOpt.mpr (Or.inr hx)

private lemma rs_mem_deferred_iff {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma rs_uVec_ne_of_angle_diff {α β : ℝ} (hlo : Real.pi / 3 ≤ β - α)
    (hhi : β - α ≤ 5 * Real.pi / 3) : uVec α ≠ uVec β := by
  intro heq
  have hdot_self : dot2 (uVec α) (uVec α) = 1 := by
    rw [dot2_uVec_eq_cos, sub_self, Real.cos_zero]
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

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

private lemma exists_of_foldl_cond_max {α : Type*} (l : List α) (p : α → Bool) (f : α → Int) (acc : Int)
    (hlt : acc < l.foldl (fun a x => if p x then max a (f x) else a) acc) :
    ∃ x ∈ l, p x = true ∧ f x = l.foldl (fun a x => if p x then max a (f x) else a) acc := by
  have hge : ∀ (xs : List α) (a : Int), a ≤ xs.foldl (fun b y => if p y then max b (f y) else b) a := by
    intro xs; induction xs with
    | nil => intro a; exact le_refl _
    | cons hd tl ih =>
      intro a; simp only [List.foldl_cons]
      cases p hd
      · exact ih a
      · exact le_trans (le_max_left a (f hd)) (ih (max a (f hd)))
  induction l generalizing acc with
  | nil => exact absurd hlt (lt_irrefl _)
  | cons hd tl ih =>
    simp only [List.foldl_cons] at hlt ⊢
    cases hph : p hd with
    | false =>
      simp only [hph, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      obtain ⟨x, hx, hpx, hfx⟩ := ih acc hlt
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx, hfx⟩
    | true =>
      simp only [hph, ↓reduceIte] at hlt ⊢
      set M := tl.foldl (fun b y => if p y then max b (f y) else b) (max acc (f hd))
      have hle_M : max acc (f hd) ≤ M := hge tl (max acc (f hd))
      rcases lt_or_eq_of_le hle_M with hlt' | heq'
      · obtain ⟨x, hx, hpx, hfx⟩ := ih (max acc (f hd)) hlt'
        exact ⟨x, List.mem_cons_of_mem _ hx, hpx, hfx⟩
      · refine ⟨hd, List.mem_cons_self .., hph, ?_⟩
        rw [← heq'] at hlt ⊢
        rcases le_total acc (f hd) with h1 | h1
        · exact (max_eq_right h1).symm
        · rw [max_eq_left h1] at hlt; exact absurd hlt (lt_irrefl _)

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

/-! ## Section 1: `M1InCovV2`, `JuncCovV2`, `WinInvV2`, `SharedEntryPayloadV2`, and `WinInv3V2` -/

/-- `M1InCov` allowing `{m1ActualB C rM1}` to be re-deferred via `OuterPreSwap` until the `M1`
step across `rM1` places `pB = deg3Idx C (cycNext rM1)` at `pCur` (where `m1ActualB ∈ unitNbs M.X pB`). -/
structure M1InCovV2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (F : M1InFrontier M) (rM1 : Fin (numIntervals C)) : Prop where
  hpCur : F.pCur = C.poly.v (deg3Idx C rM1)
  hpPrev_ch : C.poly.v (C.poly.prev (deg3Idx C rM1)) ∈ F.charged
  hq_tri : isTriEdge M.X C (C.poly.prev (deg3Idx C rM1)) ∧
    F.qSel = qInt (C.poly.v (C.poly.prev (deg3Idx C rM1))) (C.poly.v (deg3Idx C rM1))
  hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur →
    unitNbs M.X x ⊆ insert F.pCur (insert F.qSel F.charged) ∪
      unitNbs M.X F.pCur ∪ {m1ActualB C rM1}

lemma M1InCov.toV2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {F : M1InFrontier M} {rM1 : Fin (numIntervals C)}
    (h : M1InCov C F (deg3Idx C rM1)) : M1InCovV2 C F rM1 :=
  ⟨h.hpCur, h.hpPrev_ch, h.hq_tri,
    fun x hx hne => (h.hcov_inner x hx hne).trans Finset.subset_union_left⟩

/-- `SoundM1In` strengthened with zero-cost `pre` coverage of `wB` whenever `F.qSel ∉ T`
(produced automatically by `soundDP13_extractRunToFrontier_preSet_prepay` on `{wB}` when `{wB}`
was re-deferred from `F_run.charged`, and vacuously satisfied when `{wB}` was not re-deferred). -/
def SoundM1InV2 {M : MinimalCounterexample19_72} (wB : Plane) (F : M1InFrontier M) (dp : DP13) : Prop :=
  ∀ s : State13, NEG < dp.get s →
    ∃ T pre : Finset Plane,
      T ⊆ F.proc ∧
      pre ⊆ openNbPlane M.X T ∧
      IsIndepPlane T ∧
      (s.ne = true → T.Nonempty) ∧
      (F.pCur ∈ T ↔ s.xp = true) ∧
      (F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre) ∧
      (F.qSel ∈ T ↔ s.cs = true) ∧
      (F.qSel ∈ openNbPlane M.X T → s.cq = true ∨ F.qSel ∈ pre) ∧
      (wB ∉ F.charged → F.qSel ∉ T → wB ∈ openNbPlane M.X T → wB ∈ pre) ∧
      dp.get s ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int)

def SoundPoolM1InV2 {M : MinimalCounterexample19_72} (wB : Plane) (F : M1InFrontier M)
    (P : List DP13) : Prop :=
  ∃ d ∈ P, SoundM1InV2 wB F d

lemma SoundM1InV2.toSoundM1In {M : MinimalCounterexample19_72} {wB : Plane} {F : M1InFrontier M}
    {d : DP13} (hd : SoundM1InV2 wB F d) : SoundM1In F d := by
  intro s hgt
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, _, hsc⟩ := hd s hgt
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, hsc⟩

lemma SoundM1InV2.mono_leBool {M : MinimalCounterexample19_72} {wB : Plane} {F : M1InFrontier M}
    {d₁ d₂ : DP13} (hle : DP13.leBool d₁ d₂ = true) (h2 : SoundM1InV2 wB F d₂) :
    SoundM1InV2 wB F d₁ := by
  intro s hgt
  have hle_s := (DP13.le_of_leBool hle) s
  obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, hsc⟩ := h2 s (lt_of_lt_of_le hgt hle_s)
  exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, le_trans hle_s hsc⟩

/-- `SoundM1Out` strengthened with zero-cost `pre` coverage of `wB` whenever `qLeft ∉ T`
(strictly stronger than `SoundM1Out F dp`; upgrades `closeM1NonTri dp` directly to
`{ m1BaseFrontier F with preSet := insert wB F.preSet }`). -/
def SoundM1OutV2 {M : MinimalCounterexample19_72} (wB : Plane) (F : M1OutFrontier M) (dp : DP14) : Prop :=
  ∀ s : M1State, NEG < dp.get s →
    ∃ T pre : Finset Plane,
      T ⊆ F.proc ∧
      pre ⊆ openNbPlane M.X T ∧
      IsIndepPlane T ∧
      (s.ne = true → T.Nonempty) ∧
      (F.pCur ∈ T ↔ s.xp = true) ∧
      (F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre) ∧
      (∀ q, F.qLeft = some q → (q ∈ T ↔ s.cs = true)) ∧
      (∀ q, F.qLeft = some q → s.cq = true → q ∉ T ∧ (q ∉ openNbPlane M.X T ∨ q ∈ pre)) ∧
      (∀ w ∈ F.preSet, w ∈ openNbPlane M.X (T.erase F.pCur) → w ∈ pre) ∧
      ((∀ q, F.qLeft = some q → q ∉ T) → wB ∈ openNbPlane M.X (T.erase F.pCur) → wB ∈ pre) ∧
      dp.get s ≤ W_S * (T.card : Int) +
        W_N * (((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
          (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0))

def SoundPoolM1OutV2 {M : MinimalCounterexample19_72} (wB : Plane) (F : M1OutFrontier M)
    (P : List DP14) : Prop :=
  ∃ d ∈ P, SoundM1OutV2 wB F d

lemma SoundM1OutV2.toSoundM1Out {M : MinimalCounterexample19_72} {wB : Plane} {F : M1OutFrontier M}
    {d : DP14} (hd : SoundM1OutV2 wB F d) : SoundM1Out F d := by
  intro s hgt
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hsc⟩ := hd s hgt
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsc⟩

lemma SoundPoolM1OutV2.toSoundPoolM1Out {M : MinimalCounterexample19_72} {wB : Plane}
    {F : M1OutFrontier M} {P : List DP14} (hP : SoundPoolM1OutV2 wB F P) : SoundPoolM1Out F P :=
  let ⟨d, hd, hs⟩ := hP; ⟨d, hd, hs.toSoundM1Out⟩

lemma SoundM1Out.toV2 {M : MinimalCounterexample19_72} {wB : Plane} {F : M1OutFrontier M}
    {d : DP14}
    (hwB : ∀ x ∈ F.proc, x ≠ F.pCur → dist x wB = 1 → F.qLeft = some x ∨ wB ∈ F.preSet)
    (hd : SoundM1Out F d) : SoundM1OutV2 wB F d := by
  intro s hgt
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsc⟩ := hd s hgt
  refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hq_not hnb => ?_, hsc⟩
  obtain ⟨_, _, x, hxE, hdx⟩ := Finset.mem_filter.mp hnb
  have hxT := (Finset.mem_erase.mp hxE).2
  have hne := (Finset.mem_erase.mp hxE).1
  rcases hwB x (h1 hxT) hne hdx with hqx | hpre
  · exact absurd hxT (hq_not x hqx)
  · exact h9 wB hpre hnb

lemma SoundM1OutV2.mono {M : MinimalCounterexample19_72} {wB : Plane} {F : M1OutFrontier M}
    {d₁ d₂ : DP14} (hle : DP14.le d₁ d₂) (h2 : SoundM1OutV2 wB F d₂) : SoundM1OutV2 wB F d₁ := by
  intro s hgt
  have hle_s := hle s
  obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, hsc⟩ := h2 s (lt_of_lt_of_le hgt hle_s)
  exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, le_trans hle_s hsc⟩

lemma SoundPoolM1OutV2.of_poolLeBool {M : MinimalCounterexample19_72} {wB : Plane}
    {F : M1OutFrontier M} {A B : List DP14}
    (hle : poolLeBool DP14.leBool A B = true) (hB : SoundPoolM1OutV2 wB F B) :
    SoundPoolM1OutV2 wB F A := by
  obtain ⟨dB, hdB, hsB⟩ := hB
  have hany : A.any (fun a => DP14.leBool a dB) = true := List.all_eq_true.mp hle dB hdB
  obtain ⟨dA, hdA, hle_d⟩ := List.any_eq_true.mp hany
  exact ⟨dA, hdA, SoundM1OutV2.mono (DP14.le_of_leBool hle_d) hsB⟩

lemma soundM1OutV2_preSwap {M : MinimalCounterexample19_72} {wB : Plane} {F : M1OutFrontier M}
    {d : DP14} (S : Finset Plane) (hd : SoundM1OutV2 wB F d) :
    SoundM1OutV2 wB (eraseChargedM1Out F S) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hwBPre, hwB0, hsc⟩ := hd s hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp), hqT,
    fun q hq hcqT => ⟨(hcq q hq hcqT).1, (hcq q hq hcqT).2.imp id (fun hp => hpre_sub hp)⟩,
    fun w hw hnb => hpre_sub (hwBPre w hw hnb),
    fun hqn hnb => hpre_sub (hwB0 hqn hnb), ?_⟩
  simpa [eraseChargedM1Out, pre', openNb_inter_preSwap] using hsc

lemma soundPoolM1OutV2_preSwap {M : MinimalCounterexample19_72} {wB : Plane}
    {F : M1OutFrontier M} {P : List DP14} (S : Finset Plane) (hP : SoundPoolM1OutV2 wB F P) :
    SoundPoolM1OutV2 wB (eraseChargedM1Out F S) P :=
  let ⟨d, hd, hs⟩ := hP; ⟨d, hd, soundM1OutV2_preSwap S hs⟩

/-- Interval-indexed junction pool soundness strengthening `SoundJuncPool` on `.m1In` and `.m1`. -/
def SoundJuncPoolV2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : JuncFrontier M → JuncPool → Prop
  | .std F, .std P => SoundPool13 F P
  | .m1 F, .m1 P => SoundPoolM1OutV2 (m1ActualB C (cycPrev (numIntervals_pos C) r)) F P
  | .m1In F, .std P => SoundPoolM1InV2 (m1ActualB C r) F P
  | _, _ => False

lemma SoundJuncPoolV2.toSoundJuncPool {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {F : JuncFrontier M} {P : JuncPool}
    (h : SoundJuncPoolV2 C r F P) : SoundJuncPool F P := by
  cases F <;> cases P
  · exact h
  · exact False.elim h
  · exact False.elim h
  · exact h.toSoundPoolM1Out
  · obtain ⟨d, hd, hs⟩ := h; exact ⟨d, hd, hs.toSoundM1In⟩
  · exact False.elim h

/-- Closing `SoundM1OutV2 wB F d` via `closeM1NonTri` puts `wB` into `preSet` unconditionally
(combining `s.cs = false` pre-payment from `SoundM1OutV2` with `s.cs = true` `+ W_N` from `closeM1NonTri`). -/
theorem SoundM1OutV2.closeNonTri_sound {M : MinimalCounterexample19_72} {wB : Plane}
    {F : M1OutFrontier M} {d : DP14}
    (hwB_np : wB ∉ F.proc) (hd : SoundM1OutV2 wB F d) :
    SoundDP13 { OuterMntiExec.m1BaseFrontier F with preSet := insert wB F.preSet }
      (closeM1NonTri d) := by
  classical
  intro s' hgt
  rw [closeM1NonTri, DP13.get_ofFn] at hgt ⊢
  let pCond : M1State → Bool := fun s =>
    let t : State13 := if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false
    !decide (d.get s ≤ NEG) && (t == s')
  let fVal : M1State → Int := fun s => d.get s + (if s.cs then W_N else 0)
  have hfold_eq :
      M1State.all.foldl (fun acc s =>
        let v := d.get s
        if v ≤ NEG then acc
        else
          let sc := v + (if s.cs then W_N else 0)
          let t : State13 := if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false
          if t == s' then max acc sc else acc) NEG =
      M1State.all.foldl (fun acc s => if pCond s then max acc (fVal s) else acc) NEG := by
    congr 1; funext acc s
    by_cases hle : d.get s ≤ NEG
    · simp [pCond, hle]
    · simp only [pCond, fVal, hle, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
  rw [hfold_eq] at hgt ⊢
  obtain ⟨s, _, hp_t, hs_eq⟩ := exists_of_foldl_cond_max M1State.all pCond fVal NEG hgt
  rw [← hs_eq] at hgt ⊢
  dsimp only [pCond] at hp_t
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_t
  have hv_gt : NEG < d.get s := lt_of_not_ge hp_t.1
  have hs'_eq : (if !s.ne then .empty else if s.xp then .on false false else .off s.cp false false) = s' :=
    eq_of_beq hp_t.2
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hunp, hwBPre, hwB0, hsc⟩ := hd s hv_gt
  let pre' : Finset Plane :=
    if s.cs then (if wB ∈ openNbPlane M.X T then insert wB pre else pre) else pre
  have hpre'_sub : pre' ⊆ openNbPlane M.X T := by
    cases hcs : s.cs with
    | false => simpa [pre', hcs] using hpre
    | true =>
      simp only [pre', hcs, ↓reduceIte]
      by_cases hwnb : wB ∈ openNbPlane M.X T
      · simp only [hwnb, ↓reduceIte]; exact Finset.insert_subset hwnb hpre
      · simp only [hwnb, ↓reduceIte]; exact hpre
  have hpre_sub_pre' : pre ⊆ pre' := by
    cases hcs : s.cs with
    | false => simp [pre', hcs]
    | true =>
      simp only [pre', hcs, ↓reduceIte]
      by_cases hwnb : wB ∈ openNbPlane M.X T <;> simp [hwnb, Finset.subset_insert]
  have hs'_bits : s'.ne = s.ne ∧ s'.xp = s.xp ∧ s'.cp = s.cp := by
    rw [← hs'_eq]; cases s <;> simp [State13.ne, State13.xp, State13.cp, M1State.ne, M1State.xp, M1State.cp]
  have hnb_w : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)).card : Int) + (if s.cs then 1 else 0) := by
    let Wset : Finset Plane := if s.cs then {wB} else ∅
    have hsub_w : openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre') ⊆
        (openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)) ∪ Wset := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ hvCh⟩)
      · cases hcs : s.cs with
        | false =>
          simp only [pre', hcs, Bool.false_eq_true, ↓reduceIte] at hvPre'
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
        | true =>
          simp only [pre', hcs, ↓reduceIte] at hvPre'
          by_cases hwnb : wB ∈ openNbPlane M.X T
          · simp only [hwnb, ↓reduceIte, Finset.mem_insert] at hvPre'
            rcases hvPre' with rfl | hvPre
            · exact Finset.mem_union_right _ (by simp [Wset, hcs])
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre⟩)
          · simp only [hwnb, ↓reduceIte] at hvPre'
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
    have hc1 := Finset.card_le_card hsub_w
    have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)) Wset
    have hWc : (Wset.card : Int) = if s.cs then 1 else 0 := by dsimp only [Wset]; cases s.cs <;> simp
    have hci : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)).card : Int) + (Wset.card : Int) := by
      exact_mod_cast le_trans hc1 hc2
    linarith
  have hnb_q := F.card_insOpt_le hqT hunp
  refine ⟨T, pre', hsub, hpre'_sub, hind, fun h => hne (hs'_bits.1 ▸ h),
    by rw [hs'_bits.2.1]; exact hxp,
    fun h => (hcp h).imp (by rw [hs'_bits.2.2]; exact id) (fun hp => hpre_sub_pre' hp),
    (fun _ h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
  · intro w hw hnb
    rcases Finset.mem_insert.mp hw with rfl | hwOld
    · cases hcs : s.cs with
      | false =>
        exact hpre_sub_pre' (hwB0 (fun q hq hqmem => by
          have := (hqT q hq).mp hqmem; simp [hcs] at this) hnb)
      | true =>
        obtain ⟨hwX, _, x, hxE, hdx⟩ := Finset.mem_filter.mp hnb
        have hwnbT : w ∈ openNbPlane M.X T :=
          Finset.mem_filter.mpr ⟨hwX, fun hT => hwB_np (hsub hT), x, (Finset.mem_erase.mp hxE).2, hdx⟩
        simp [pre', hcs, hwnbT]
    · exact hpre_sub_pre' (hwBPre w hwOld hnb)
  · dsimp only [fVal, Frontier.penScorePre, OuterMntiExec.m1BaseFrontier]
    have hWN : W_N ≤ 0 := by decide
    have hnb_le : ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
        (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) + (if s.cs then 1 else 0) := by
      linarith
    rw [bool_if_mul s.cs W_N]
    linarith [mul_le_mul_of_nonpos_left hnb_le hWN]

/-- Combined `closeM1NonTri + chargeXp 1` from `SoundM1OutV2 wB F d` (used for `Ant` / non-tri entry). -/
theorem SoundM1OutV2.closeNonTri_chargeXp {M : MinimalCounterexample19_72} {wB : Plane}
    {F : M1OutFrontier M} {d : DP14}
    (hwB_X : wB ∈ M.X) (hwB_np : wB ∉ F.proc) (hd : SoundM1OutV2 wB F d) :
    SoundDP13
      { proc := F.proc
        hproc_sub := F.hproc_sub
        charged := insert wB (insOpt F.qLeft F.charged)
        hcharged_sub := Finset.insert_subset hwB_X
          (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
        pCur := F.pCur
        hp_mem := F.hp_mem
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hwB_np (h ▸ F.hp_mem),
            notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)⟩
        qCur := none
        sCur := none
        hq_sub := fun _ h => by cases h
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h
        preSet := F.preSet }
      ((closeM1NonTri d).chargeXp 1) := by
  classical
  have hcl := hd.closeNonTri_sound hwB_np
  intro s hgt
  have hcx : ((closeM1NonTri d).chargeXp 1).get s =
      (let v := (closeM1NonTri d).get s; if v ≤ NEG then NEG else if s.xp then v + W_N else v) := by
    simp [DP13.chargeXp, DP13.get_ofFn]
  rw [hcx] at hgt ⊢
  have hv_gt : NEG < (closeM1NonTri d).get s := by
    by_contra hle; push Not at hle; simp [hle] at hgt
  simp only [not_le.mpr hv_gt, ↓reduceIte] at hgt ⊢
  obtain ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp, _, _, hwPre, hsc⟩ := hcl s hv_gt
  refine ⟨T, pre', hsub, hpre', hind, hne, hxp, hcp,
    (fun _ h => by cases h), (fun _ h => by cases h),
    fun w hw hnb => hwPre w (Finset.mem_insert_of_mem hw) hnb, ?_⟩
  dsimp only [Frontier.penScorePre, OuterMntiExec.m1BaseFrontier] at hsc ⊢
  have hnb_le : ((openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')).card : Int) + (if s.xp then 1 else 0) := by
    cases hxp_b : s.xp with
    | true =>
      have hsub_i : openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre') ⊆
          insert wB (openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre')) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
        rcases hv.2 with (rfl | h1) | h2
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h2⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub_i) (Finset.card_insert_le _ _)
    | false =>
      have hp_not_T : F.pCur ∉ T := fun h => by have := hxp.mp h; simp [hxp_b] at this
      have hsub_i : openNbPlane M.X T ∩ (insert wB (insOpt F.qLeft F.charged) ∪ pre') ⊆
          openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre') := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
        rcases hv.2 with (rfl | h1) | h2
        · have hvE : v ∈ openNbPlane M.X (T.erase F.pCur) := by
            simpa only [Finset.erase_eq_of_notMem hp_not_T] using hv.1
          exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ (hwPre v (Finset.mem_insert_self _ _) hvE)⟩
        · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ h1⟩
        · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ h2⟩
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact_mod_cast Finset.card_le_card hsub_i
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hnb_le hWN
  cases hxp_b : s.xp <;> simp [hxp_b] at hsc hm ⊢ <;> linarith

/-- Black-box `stepM1 d true true` lift from `SoundM1InV2 wB F d` to `SoundM1OutV2 wB F' (stepM1 d true true)`. -/
theorem SoundM1OutV2.stepFromM1In_wB {M : MinimalCounterexample19_72} {wB : Plane}
    {F : M1InFrontier M} {d : DP13}
    (hwB_X : wB ∈ M.X) (hwB_np : wB ∉ F.proc) (hwB_ne_q : wB ≠ F.qSel)
    (pB : Plane) (hpB_X : pB ∈ M.X) (hpB_not_proc : pB ∉ F.proc) (hpB_not_ch : pB ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pCur)
    (hwB_nb_pB : wB ∈ unitNbs M.X pB)
    (Sw : Finset Plane) (hSw_eq : Sw = unitNbs M.X pB ∩ F.charged)
    (hSw_ch : ∀ w ∈ Sw, w ∉ insert pB F.proc ∧ w ∈ F.charged)
    (hpB_ext : unitNbs M.X pB ∩ (F.charged \ Sw) = ∅)
    (hq_dist_pB : dist pB F.qSel ≠ 1)
    (hd : SoundM1InV2 wB F d) :
    let F' : M1OutFrontier M :=
      { proc := insert pB F.proc
        hproc_sub := Finset.insert_subset hpB_X F.hproc_sub
        charged := insert F.pCur (F.charged \ Sw)
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.sdiff_subset.trans F.hcharged_sub)
        pCur := pB
        hp_mem := Finset.mem_insert_self pB F.proc
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpB_not_proc (h ▸ F.hp_mem), fun h => hpB_not_ch (Finset.mem_sdiff.mp h).1⟩
        qLeft := some F.qSel
        hq_sub := fun q hq => by
          cases hq
          refine ⟨F.hproc_sub F.hq_mem, ?_, fun h => hpB_not_proc (h ▸ F.hq_mem)⟩
          rw [Finset.mem_insert]; push Not; exact ⟨F.hqp_ne, fun h => F.hq_not_ch (Finset.mem_sdiff.mp h).1⟩
        preSet := Sw }
    SoundM1OutV2 wB F' (stepM1 d true true) := by
  classical
  intro F'
  have hbase : SoundM1Out F' (stepM1 d true true) :=
    SoundM1Out.stepFromM1In_wB pB hpB_X hpB_not_proc hpB_not_ch hpB_only_pA
      Sw hSw_ch hpB_ext hq_dist_pB hd.toSoundM1In
  by_cases hwB_ch : wB ∈ F.charged
  · have hwB_Sw : wB ∈ Sw := hSw_eq ▸ Finset.mem_inter.mpr ⟨hwB_nb_pB, hwB_ch⟩
    exact SoundM1Out.toV2 (fun _ _ _ _ => Or.inr hwB_Sw) hbase
  · have hwB_ne_pB : wB ≠ pB := fun h => by
      have hd1 := (Finset.mem_filter.mp hwB_nb_pB).2; rw [h, dist_self] at hd1; norm_num at hd1
    have hwB_ne_pA : wB ≠ F.pCur := fun h => hwB_np (h ▸ F.hp_mem)
    let F_add : M1InFrontier M :=
      { proc := F.proc
        hproc_sub := F.hproc_sub
        charged := insert wB F.charged
        hcharged_sub := Finset.insert_subset hwB_X F.hcharged_sub
        pCur := F.pCur
        qSel := F.qSel
        hp_mem := F.hp_mem
        hq_mem := F.hq_mem
        hp_not_ch := by rw [Finset.mem_insert]; push Not; exact ⟨hwB_ne_pA.symm, F.hp_not_ch⟩
        hq_not_ch := by rw [Finset.mem_insert]; push Not; exact ⟨hwB_ne_q.symm, F.hq_not_ch⟩
        hqp_ne := F.hqp_ne }
    let d0 : DP13 := DP13.ofFn (fun s => if s.cs then NEG else d.get s)
    have hd0 : SoundM1In F_add d0 := by
      intro s hgt0
      rw [DP13.get_ofFn] at hgt0 ⊢
      cases hcs : s.cs with
      | true => simp [hcs] at hgt0
      | false =>
        simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hgt0 ⊢
        obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, hwB_pre, hsc⟩ := hd s hgt0
        have hq_not_T : F.qSel ∉ T := fun h => by have := h7.mp h; simp [hcs] at this
        have hch_eq : openNbPlane M.X T ∩ (insert wB F.charged ∪ pre) =
            openNbPlane M.X T ∩ (F.charged ∪ pre) := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨hv, (rfl | hc) | hp⟩
            · exact ⟨hv, Or.inr (hwB_pre hwB_ch hq_not_T hv)⟩
            · exact ⟨hv, Or.inl hc⟩
            · exact ⟨hv, Or.inr hp⟩
          · rintro ⟨hv, hc | hp⟩
            · exact ⟨hv, Or.inl (Or.inr hc)⟩
            · exact ⟨hv, Or.inr hp⟩
        refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
        dsimp only [F_add]; rwa [hch_eq]
    have hSw_add : ∀ w ∈ insert wB Sw, w ∉ insert pB F_add.proc ∧ w ∈ F_add.charged := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨by rw [Finset.mem_insert]; push Not; exact ⟨hwB_ne_pB, hwB_np⟩,
          Finset.mem_insert_self _ _⟩
      · exact ⟨(hSw_ch w hwS).1, Finset.mem_insert_of_mem (hSw_ch w hwS).2⟩
    have hpB_ext_add : unitNbs M.X pB ∩ (F_add.charged \ insert wB Sw) = ∅ := by
      have hsdiff : insert wB F.charged \ insert wB Sw = F.charged \ Sw := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hc, hn⟩; exact False.elim (hn (Or.inl rfl)); exact ⟨hc, fun h => hn (Or.inr h)⟩
        · rintro ⟨hc, hn⟩; exact ⟨Or.inr hc, fun h => h.elim (fun he => hwB_ch (he ▸ hc)) hn⟩
      change unitNbs M.X pB ∩ (insert wB F.charged \ insert wB Sw) = ∅
      rwa [hsdiff]
    have hstep0 := SoundM1Out.stepFromM1In_wB (F := F_add) (d := d0) pB hpB_X hpB_not_proc
      (by rw [Finset.mem_insert]; push Not; exact ⟨hwB_ne_pB.symm, hpB_not_ch⟩)
      hpB_only_pA (insert wB Sw) hSw_add hpB_ext_add hq_dist_pB hd0
    -- For `s'.cs = false`, `(stepM1 d true true).get s' = (stepM1 d0 true true).get s'`!
    have hget_cs0 : ∀ s' : M1State, s'.cs = false →
        (stepM1 d true true).get s' = (stepM1 d0 true true).get s' := by
      intro s' hs'
      simp only [stepM1, DP14.get_ofFn]
      refine congrArg (fun fn => List.foldl fn NEG DP13.stateBoolPairs) ?_
      funext acc sb
      rcases sb with ⟨s, xp_b⟩
      simp only [↓reduceIte]
      cases hscs : s.cs with
      | false =>
        have hget : d0.get s = d.get s := by simp [d0, DP13.get_ofFn, hscs]
        rw [hget]
      | true =>
        have hsne : s.ne = true := by cases s <;> simp_all [State13.cs, State13.ne]
        have h1 : (if (stepM1Edge s (d.get s) true true xp_b).1 == s' then
            (stepM1Edge s (d.get s) true true xp_b).2 else NEG) = NEG := by
          unfold stepM1Edge
          by_cases hg : (d.get s ≤ NEG || (s.xp && xp_b)) = true
          · simp [hg]
          · simp only [hg, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff, beq_iff_eq]
            intro he; rw [← he] at hs'
            simp only [hsne, hscs, Bool.true_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hs'
            split_ifs at hs' <;> cases hs'
        have h2 : (if (stepM1Edge s (d0.get s) true true xp_b).1 == s' then
            (stepM1Edge s (d0.get s) true true xp_b).2 else NEG) = NEG := by
          have hg0 : d0.get s = NEG := by simp [d0, DP13.get_ofFn, hscs]
          rw [hg0]; unfold stepM1Edge
          simp
        exact congrArg (max acc) (h1.trans h2.symm)
    intro s' hgt'
    by_cases hcs' : s'.cs = true
    · obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsc⟩ := hbase s' hgt'
      refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hqn => ?_, hsc⟩
      exact False.elim (hqn F.qSel rfl ((h7 F.qSel rfl).mpr hcs'))
    · have hcs0 : s'.cs = false := Bool.eq_false_iff.mpr hcs'
      rw [hget_cs0 s' hcs0] at hgt'
      obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsc⟩ := hstep0 s' hgt'
      have hsdiff : insert wB F.charged \ insert wB Sw = F.charged \ Sw := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hc, hn⟩; exact False.elim (hn (Or.inl rfl)); exact ⟨hc, fun h => hn (Or.inr h)⟩
        · rintro ⟨hc, hn⟩; exact ⟨Or.inr hc, fun h => h.elim (fun he => hwB_ch (he ▸ hc)) hn⟩
      refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8,
        fun w hw hnb => h9 w (Finset.mem_insert_of_mem hw) hnb,
        fun _ hnb => h9 wB (Finset.mem_insert_self _ _) hnb, ?_⟩
      rw [hget_cs0 s' hcs0]
      have hch_f : F'.charged = insert F_add.pCur (F_add.charged \ insert wB Sw) := by
        dsimp only [F', F_add]; rw [hsdiff]
      rw [hch_f]
      exact hsc

/-- Interval-indexed junction coverage agreeing definitionally with `JuncCov` on `.std` and `.m1`,
and using `M1InCovV2` on `.m1In`. -/
@[reducible] def JuncCovV2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (tL : Bool) : JuncFrontier M → Prop
  | .std Fs => JuncCov C (deg3Idx C r) tL (.std Fs)
  | .m1 Fm => JuncCov C (deg3Idx C r) tL (.m1 Fm)
  | .m1In Fmi => M1InCovV2 C Fmi r ∧ tL = true

lemma JuncCov.toV2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {tL : Bool} {F : JuncFrontier M}
    (h : JuncCov C (deg3Idx C r) tL F) : JuncCovV2 C r tL F := by
  cases F with
  | std _ => exact h
  | m1 _ => exact h
  | m1In _ => exact ⟨M1InCov.toV2 h.1, h.2⟩

/-- Window invariant agreeing with `WinInv` everywhere except allowing `w = m1ActualB` in `hm1`'s
`preSet` clause (paired with `SoundM1OutV2` in `SoundJuncPoolV2`). -/
structure WinInvV2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (rule : RuleSpec) (t : Nat) (F : JuncFrontier M) : Prop where
  hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
           (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) (juncProc F)
  hch_disj : (∀ Fmi, F ≠ .m1In Fmi) → Disjoint (juncCharged F)
           (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
             (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t))
  hstd : ∀ Fs, F = .std Fs →
    (∀ q, Fs.qCur = some q →
      0 < blockOf rule.la t ∧
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        LeftEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl) .q0 q) ∧
    (Fs.qCur = none →
      blockOf rule.la t = 0 ∨
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).tL = false) ∧
    (∀ u, Fs.sCur = some u →
      u ∉ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
            (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) ∧
    Fs.preSet ⊆ unitNbs M.X Fs.pCur \
      (Fs.charged ∪ Fs.deferred ∪
       futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
         (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) ∧
    (t = 0 → ¬ isTriEdge M.X C (deg3Idx C r0) →
      unitNbs M.X Fs.pCur ⊆ insert (C.poly.v (C.poly.next (deg3Idx C r0))) (Fs.charged ∪ Fs.deferred)) ∧
    (0 < blockOf rule.la t → ∀ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isM1 = false)
  hm1 : ∀ Fm, F = .m1 Fm →
    0 < t ∧ intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1 ∧
    ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) ∧
    (∀ w ∈ Fm.preSet, w ∉ Fm.proc) ∧
    (∀ q, Fm.qLeft = some q →
      1 < blockOf rule.la t ∧
      ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        LeftEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl) .q0 q) ∧
    (Fm.qLeft = none →
      blockOf rule.la t ≤ 1 ∨
      ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).tL = false) ∧
    (∀ w ∈ unitNbs M.X Fm.pCur,
      w ≠ C.poly.v (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) →
      ∀ x ∈ Fm.proc, x ≠ Fm.pCur → dist x w = 1 →
        w = m1ActualB C (cycShift (numIntervals_pos C) r0 (t - 1)) ∨
        w ∈ Fm.preSet)
  hm1In : ∀ Fmi, F = .m1In Fmi →
    (∃ ht : t < rule.nodes.length, (nodeGeom (rule.nodes[t]'ht)).isM1 = true) ∧
    C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∉ Fmi.charged ∧
    0 < blockOf rule.la t ∧
    (∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl) .q0 Fmi.qSel)

lemma WinInv.toV2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} {F : JuncFrontier M} (h : WinInv C nodeGeom r0 rule t F) :
    WinInvV2 C nodeGeom r0 rule t F :=
  { hown := h.hown
    hch_disj := h.hch_disj
    hstd := h.hstd
    hm1 := fun Fm hF =>
      let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.hm1 Fm hF
      ⟨h1, h2, h3, h4, h5, h6, fun w hw hne x hx hxp hd => Or.inr (h7 w hw hne x hx hxp hd)⟩
    hm1In := h.hm1In }

lemma WinInvV2.toWinInv_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} {Fs : Frontier M} (h : WinInvV2 C nodeGeom r0 rule t (.std Fs)) :
    WinInv C nodeGeom r0 rule t (.std Fs) :=
  { hown := h.hown
    hch_disj := h.hch_disj
    hstd := h.hstd
    hm1 := fun _ hF => nomatch hF
    hm1In := fun _ hF => nomatch hF }

/-- Strip-independent `em = 1` shared-flank payload depending ONLY on `CleanAt C r 0`,
working identically on `CleanStrip`, `LFreeAt` non-clean strips, and `Mid5LawAL` (`m5i` `L4 = 1`). -/
def SharedEntryPayloadV2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (F : Frontier M) : Prop :=
  ∀ u, F.sCur = some u →
    intConc C r 0 = 0 ∧ u ∈ apexUpper C r 0 ∧
    u = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3)

lemma sharedEntryPayloadV2_of_none {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {F : Frontier M} (hs : F.sCur = none) :
    SharedEntryPayloadV2 C r F := by
  intro u hu; rw [hs] at hu; cases hu

/-- Path-refutation junction invariant across `t = 0 .. rule.nodes.length`. -/
structure WinInv3V2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (rule : RuleSpec) (pid em_in t : Nat) (F : JuncFrontier M) : Prop where
  hinv : WinInvV2 C nodeGeom r0 rule t F
  hs_of_ne1 : em_in ≠ 1 → ∀ Fs, F = .std Fs → Fs.sCur = none
  hs_first : t = 0 → ∀ Fs, F = .std Fs → Fs.sCur = none
  hm1In_iff : (∃ Fmi, F = .m1In Fmi) ↔ (em_in = 2 ∧ ∀ Fm, F ≠ .m1 Fm)
  hs_shared : t < rule.nodes.length →
    match F with
    | .std Fs => SharedEntryPayloadV2 C (cycShift (numIntervals_pos C) r0 t) Fs
    | .m1 _ => True
    | .m1In _ => True
  hm1_qLeft_em2 : ∀ Fm, F = .m1 Fm → em_in = 2 → 0 < t →
    (t = 1 ∧ rule.la = 0 ∧ pid = 9) ∨
    Fm.qLeft = some (m1ActualA C (cycShift (numIntervals_pos C) r0 (t - 1)))

lemma winInv3V2_of_std_sNone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {pid em t : Nat} {Fs : Frontier M}
    (hem2 : em ≠ 2) (hs : Fs.sCur = none)
    (hinv : WinInv C nodeGeom r0 rule t (.std Fs)) :
    WinInv3V2 C nodeGeom r0 rule pid em t (.std Fs) :=
  { hinv := WinInv.toV2 hinv
    hs_of_ne1 := fun _ _ hEq => by cases hEq; exact hs
    hs_first := fun _ _ hEq => by cases hEq; exact hs
    hm1In_iff := Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun h => absurd h.1 hem2)
    hs_shared := fun _ => sharedEntryPayloadV2_of_none hs
    hm1_qLeft_em2 := fun _ h => nomatch h }

lemma winInv3V2_of_winInv3_std_ne1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {pid em t : Nat} {Fs : Frontier M}
    (hem1 : em ≠ 1) (h : WinInv3 C nodeGeom r0 rule em t (.std Fs)) :
    WinInv3V2 C nodeGeom r0 rule pid em t (.std Fs) :=
  have hem2 : em ≠ 2 := fun he2 => by
    obtain ⟨_, hEq⟩ := h.h2.hm1In_iff.mp he2; cases hEq
  winInv3V2_of_std_sNone hem2 (h.h2.hs_of_ne1 hem1 Fs rfl) h.h2.hinv

/-! ## Section 2: `WinInvV2` Freshness, Pure-Geometry Lift (`Fm_full`), Init & Close -/

/-- Pure-geometry `OwnedBefore` freshness of interior neighbors of `deg3Idx C (cycShift r0 t)`
after an `M1` interval at `t - 1`. -/
lemma ownedBefore_m1_nb_notMem_proc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length) (ht_pos : 0 < t)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1)
    (hnt_prev : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    {proc : Finset Plane}
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) proc)
    {w : Plane}
    (hw : w ∈ unitNbs M.X (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
    (hw_ne_pP : w ≠ C.poly.v (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) :
    w ∉ proc := by
  classical
  set iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
  set blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  set i₀ := winBaseIdx C r0 rule.la
  set off := winOffExt C r0 rule.la rule.nodes.length
  set b := blockOf rule.la t
  have hb_pos : 0 < b := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hbm_lt : b - 1 < blocks.length := by
    rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hbm_eq : blockOf rule.la (t - 1) = b - 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
  have hsh_bm : shiftVert C i₀ (off (b - 1)) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
    have := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
    rwa [hbm_eq] at this
  have hstep_bm : off b = off (b - 1) + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
    rwa [hbm_eq, show b - 1 + 1 = b by omega, hl1] at this
  have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
    have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
    rw [cycShift_add, show t - 1 + 1 = t by omega] at h1
    change C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) = iCur at h1
    rw [← h1, C.poly.prev_next]
  have hnext_prev : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) = iCur := by
    rw [← hprev_eq, C.poly.next_prev]
  have hy_pB : RightEndpoint C i₀ (off (b - 1)) (off (b - 1 + 1)) (blocks[b - 1]'hbm_lt) .p1 (C.poly.v iCur) := by
    rw [show b - 1 + 1 = b by omega, ← hsh_b, hstep_bm]
    exact RightEndpoint.p1 (by omega)
  intro hw_proc
  have hdw : dist (C.poly.v iCur) w = 1 := (Finset.mem_filter.mp hw).2
  have hw_ne_pB : w ≠ C.poly.v iCur := fun h => by rw [h, dist_self] at hdw; norm_num at hdw
  rcases hown w hw_proc with hcur | ⟨i0, hi0, _, kL0, hx0⟩
  · exact hw_ne_pB (hcur.trans (congrArg C.poly.v hsh_b))
  · by_cases hi0_eq : i0 = b - 1
    · subst hi0_eq
      have hx0' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm_lt) kL0 w := by
        rwa [show b - 1 + 1 = b by omega] at hx0
      cases hk0 : kL0 with
      | p1 =>
        rw [hk0] at hx0'
        have hwe := leftEndpoint_p1_eq hx0'
        rw [show off b - 1 = off (b - 1) by omega, hsh_bm, ← hprev_eq] at hwe
        exact hw_ne_pP hwe
      | q0 =>
        rw [hk0] at hx0'
        obtain ⟨_, htr⟩ := leftEndpoint_q0_eq hx0'
        have htr_in := ruleWindowGeom_tri_of_tL hg hbm_lt htr
        dsimp only at htr_in
        rw [show b - 1 + 1 = b by omega, hsh_b, hprev_eq] at htr_in
        exact hnt_prev htr_in
      | deep =>
        rw [hk0] at hx0'
        cases hx0' <;> omega
    · have hi0_lt : i0 < b - 1 := by omega
      obtain ⟨i, hi, kL, _, hibm, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0_lt (le_of_lt hbm_lt) hx0
      by_cases hadj : i + 1 = b - 1 ∧ kL = .p1
      · obtain ⟨hadj', rfl⟩ := hadj
        have hwe := leftEndpoint_p1_eq hxL
        have hpos_i : off i + 1 ≤ off (b - 1) := by
          have := ruleWindowGeom_block_len_pos hg hi; rwa [hadj'] at this
        have hprev2 : shiftVert C i₀ (off (i + 1) - 1) =
            C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) := by
          rw [hadj']
          have h1 := shiftVert_next C i₀ (off (b - 1) - 1)
          rw [show off (b - 1) - 1 + 1 = off (b - 1) by omega, hsh_bm] at h1; rw [← h1, C.poly.prev_next]
        rw [hprev2] at hwe; rw [hwe] at hdw
        rw [← hnext_prev] at hdw
        exact dist_prev_next_ne_one C _ (by rwa [dist_comm])
      · by_cases hadj_q0 : i + 1 = b - 1 ∧ kL = .q0
        · obtain ⟨hadj', rfl⟩ := hadj_q0
          obtain ⟨hwe, _⟩ := leftEndpoint_q0_eq hxL
          have hpos_i : off i + 1 ≤ off (b - 1) := by
            have := ruleWindowGeom_block_len_pos hg hi; rwa [hadj'] at this
          have hprev2 : shiftVert C i₀ (off (b - 1) - 1) =
              C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) := by
            have h1 := shiftVert_next C i₀ (off (b - 1) - 1)
            rw [show off (b - 1) - 1 + 1 = off (b - 1) by omega, hsh_bm] at h1; rw [← h1, C.poly.prev_next]
          rw [hadj', hprev2, hsh_bm] at hwe
          have hd1 : dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)))) w = 1 := by
            rw [hwe]
            have := (qInt_dists (C.edge_dist_one (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)))))).2
            rwa [C.poly.next_prev] at this
          exact hnt_prev ((isTriEdge_iff_exists_common_nb C _).mpr
            ⟨w, (Finset.mem_filter.mp hw).1, hd1, by rw [hnext_prev]; exact hdw⟩)
        · have hnm : NonModeledPair blocks i (b - 1) kL .p1 := by
            unfold NonModeledPair
            have hgetL : blocks.getD i defaultBlockSpec = blocks[i]'hi := list_getD_eq_getElem' ..
            have hgetR : blocks.getD (b - 1) defaultBlockSpec = blocks[b - 1]'hbm_lt := list_getD_eq_getElem' ..
            by_cases h1 : b - 1 = i + 1
            · have hkLd : kL = .deep := by
                cases kL with
                | deep => rfl
                | p1 => exact absurd ⟨h1.symm, rfl⟩ hadj
                | q0 => exact absurd ⟨h1.symm, rfl⟩ hadj_q0
              have hmLf : (blocks[i]'hi).isM1 = false := by
                by_contra hm1
                have := leftEndpoint_of_m1_eq_p1 hg hi (Bool.eq_true_of_not_eq_false hm1) hxL
                rw [hkLd] at this; cases this
              simp only [h1, ↓reduceIte]
              rw [show blocks.getD (i + 1) defaultBlockSpec = blocks[b - 1]'hbm_lt by rw [← h1]; exact hgetR, hgetL]
              cases hmR : (blocks[b - 1]'hbm_lt).isM1 with
              | true => simp [hmLf, hkLd]
              | false =>
                simp only [hmLf, Bool.not_false, and_self, ↓reduceIte]
                split_ifs <;> simp [hkLd]
            · simp only [h1, ↓reduceIte]
              split_ifs with h3
              · intro h; cases h.2
              · exact ⟨fun hq => hmax (by omega) hq, fun hq => by cases hq⟩
          have hgt := (hcf hibm hbm_lt hxL hy_pB hnm).1
          rw [dist_comm] at hgt; linarith

/-- `winInv_m1_wB_fresh` under `WinInvV2`. -/
theorem winInvV2_m1_wB_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length)
    {Fm : M1OutFrontier M}
    (hcov : M1OutCov C Fm (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (hinv : WinInvV2 C nodeGeom r0 rule t (.m1 Fm)) :
    let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
    ∀ w ∈ unitNbs M.X Fm.pCur,
      w ≠ C.poly.v (C.poly.prev iCur) →
      w ∉ Fm.proc ∧
      (∀ x ∈ Fm.proc, dist x w = 1 →
        x = Fm.pCur ∨ w = m1ActualB C (cycShift (numIntervals_pos C) r0 (t - 1)) ∨ w ∈ Fm.preSet) := by
  obtain ⟨ht_pos, hl1, hnt_prev, _, _, _, hpre_inv⟩ := hinv.hm1 Fm rfl
  dsimp only
  intro w hw hw_ne_pP
  refine ⟨ownedBefore_m1_nb_notMem_proc hg hcf ht ht_pos hl1 hnt_prev hinv.hown
    (by rwa [← hcov.hpCur]) hw_ne_pP, fun x hx hdx => ?_⟩
  by_cases hxp : x = Fm.pCur
  · exact Or.inl hxp
  · exact Or.inr (hpre_inv w hw hw_ne_pP x hx hxp hdx)

/-- Pure-geometry lift of `Fm : M1OutFrontier M` under `WinInvV2` to an `M1OutFrontier M` with
identical `(proc, charged, pCur, qLeft)` satisfying genuine `WinInv3 ... 0 t`, allowing all
pure-geometry separation theorems (`winInv_deep_dist_gt_one`, `subEntrySep_of_m1Out`,
`m1_qLeft_junc_sep`) to be invoked in 1 line! -/
noncomputable def m1GeomLift {M : MinimalCounterexample19_72} (Fm : M1OutFrontier M) :
    M1OutFrontier M := by
  classical
  exact { Fm with preSet := M.X \ Fm.proc }

lemma m1GeomLift_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length)
    {Fm : M1OutFrontier M}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInvV2 C nodeGeom r0 rule t (.m1 Fm)) :
    JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 (m1GeomLift Fm)) ∧
    WinInv3 C nodeGeom r0 rule 0 t (.m1 (m1GeomLift Fm)) := by
  classical
  have hwB := winInvV2_m1_wB_fresh hg hcf ht hcov.1 hinv
  have hcovL : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 (m1GeomLift Fm)) :=
    ⟨⟨hcov.1.hpCur, hcov.1.hpPrev_ch, hcov.1.hcov_inner⟩, rfl⟩
  obtain ⟨h1, h2, h3, _, h5, h6, _⟩ := hinv.hm1 Fm rfl
  have hwin : WinInv C nodeGeom r0 rule t (.m1 (m1GeomLift Fm)) :=
    { hown := hinv.hown
      hch_disj := fun _ => hinv.hch_disj (fun _ h => nomatch h)
      hstd := fun _ h => nomatch h
      hm1 := fun Fm' hEq => by
        cases hEq
        refine ⟨h1, h2, h3, fun w hw => (Finset.mem_sdiff.mp hw).2, h5, h6, ?_⟩
        intro w hw hne_pP _ _ _ _
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, (hwB w hw hne_pP).1⟩
      hm1In := fun _ h => nomatch h }
  have hwin2 : WinInv2 C nodeGeom r0 rule 0 t (.m1 (m1GeomLift Fm)) :=
    { hinv := hwin
      hs_of_ne1 := fun _ _ h => nomatch h
      hm1In_iff := Iff.intro (fun h => by omega) (fun ⟨_, h⟩ => nomatch h)
      hs_first := fun _ _ h => nomatch h }
  exact ⟨hcovL, ⟨hwin2, fun _ => trivial⟩⟩

theorem winInv3V2_init {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {nodeT0 : Nat → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (pid0 : Nat) :
    let n0 := rule.nodes.getD 0 0
    let init := initStartPool rule.la (nodeT0 n0)
    ∃ F0 : JuncFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 0) init.2 F0 ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 0) F0 (.std init.1) ∧
      WinInv3V2 C nodeGeom r0 rule pid0 0 0 F0 := by
  obtain ⟨F0, hc, hp, hi⟩ := winInv2_init hg hcf hnodeT0 hla_deg
  cases F0 with
  | std Fs => exact ⟨.std Fs, hc, hp, winInv3V2_of_std_sNone (by decide) (hi.hs_first rfl Fs rfl) hi.hinv⟩
  | m1 _ => exact False.elim hp
  | m1In Fmi =>
    have := hi.hm1In_iff.mpr ⟨Fmi, rfl⟩; omega

theorem winInv3V2_close {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length))))).card ≤ 4)
    {Fk : JuncFrontier M} {P_end : JuncPool} {tL_end : Bool} {pid_end : Nat}
    (hclose : closeJuncPoolNonNeg P_end tL_end rule.ra = true)
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 rule.nodes.length) tL_end Fk)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 rule.nodes.length) Fk P_end)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_end 0 rule.nodes.length Fk) :
    False := by
  classical
  cases Fk with
  | m1In Fmi =>
    have := (hinv.hm1In_iff.mp ⟨Fmi, rfl⟩).1; omega
  | std Fs =>
    exact winInv_close hg hcf hra_deg hclose hcov hP.toSoundJuncPool hinv.hinv.toWinInv_std
  | m1 Fm =>
    have htLf : tL_end = false := hcov.2
    subst htLf
    by_cases hra1 : rule.ra = 1
    · let k := rule.nodes.length
      let rEnd := cycShift (numIntervals_pos C) r0 k
      obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf le_rfl hcov hinv.hinv
      obtain ⟨ht_pos, hl1, _, _, _, _, _⟩ := hinv.hinv.hm1 Fm rfl
      have hb_lt : blockOf rule.la k < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
        rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [k, blockOf, h1, hra1]
      have hpN_fr := winInv_pNext_fresh hg hcf le_rfl hb_lt hcovL hinvL.h2.hinv.hown
        (fun _ h => nomatch h)
        (fun Fm' hF => by
          cases hF; let hm := hinvL.h2.hinv.hm1 _ rfl; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
        (fun _ h => nomatch h)
      have hqN_fr := winInv_qNext_fresh hg hcf le_rfl hb_lt
        (Or.inr (by
          rw [ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 rfl hb_lt]; rfl))
        hcovL hinvL.h2.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun Fm' hF => by
          cases hF; let hm := hinvL.h2.hinv.hm1 _ rfl
          exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
        (fun _ h => nomatch h)
      have hrP_eq : cycPrev (numIntervals_pos C) rEnd = cycShift (numIntervals_pos C) r0 (k - 1) := by
        dsimp only [rEnd]
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [← cycShift_add, ← cycNext_eq_cycShift_one, cycPrev_cycNext]
      have hra_tri : isTriEdge M.X C (deg3Idx C rEnd) := hg.hra_tri hra1
      rw [hra1] at hclose
      refine outer_closeJunc_tri4_no2hop C rEnd hcov hP.toSoundJuncPool hra_tri (hra_deg hra1)
        (fun _ h => nomatch h) ?_ (fun _ h => nomatch h) hclose
      intro Fm' hEq; cases hEq
      have hpCur_eq : Fm.pCur = C.poly.v (deg3Idx C rEnd) := hcov.1.hpCur
      refine ⟨by rwa [hrP_eq], hpN_fr.1,
        fun x hx hd => by rw [hpCur_eq]; exact hpN_fr.2.2 x hx hd,
        hqN_fr.1,
        fun x hx hd => by
          rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm2, hEq2, hqL⟩
          · exact Or.inl (by rw [hpCur_eq]; exact hcur)
          · cases hEq2; exact Or.inr hqL⟩
    · have hra0 : rule.ra = 0 := by have := hg.hra_le; omega
      let k := rule.nodes.length
      let rEnd := cycShift (numIntervals_pos C) r0 k
      cases P_end with
      | std _ => exact False.elim hP
      | m1 P14 =>
        obtain ⟨ht_pos, hl1, _, _, _, _, hpre_inv⟩ := hinv.hinv.hm1 Fm rfl
        have hrP_eq : cycPrev (numIntervals_pos C) rEnd = cycShift (numIntervals_pos C) r0 (k - 1) := by
          dsimp only [rEnd]
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [← cycShift_add, ← cycNext_eq_cycShift_one, cycPrev_cycNext]
        have hrNext_eq : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (k - 1)) = rEnd := by
          rw [← hrP_eq, cycNext_cycPrev]
        have hprev_eq : C.poly.prev (deg3Idx C rEnd) = deg3Idx C (cycPrev (numIntervals_pos C) rEnd) := by
          have h1 := intLen_eq_one_next_eq C (cycPrev (numIntervals_pos C) rEnd) (by rwa [hrP_eq])
          rw [← cycNext_eq_cycShift_one, cycNext_cycPrev] at h1; rw [← h1, C.poly.prev_next]
        set wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (k - 1))
        have hwB_bd : wB ∈ bdIntNbs M.X C (deg3Idx C rEnd) := by
          rw [← hrNext_eq]; exact (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1
        have hwB_nb : wB ∈ unitNbs M.X Fm.pCur := by
          rw [hcov.1.hpCur]; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_bd).2).2
        have hwB_ne_pP : wB ≠ C.poly.v (C.poly.prev (deg3Idx C rEnd)) :=
          (Finset.mem_erase.mp hwB_bd).1
        have hwB_np : wB ∉ Fm.proc := (winInvV2_m1_wB_fresh hg hcf le_rfl hcov.1 hinv.hinv wB hwB_nb hwB_ne_pP).1
        obtain ⟨d, hd_mem, hsd⟩ := hP
        have hsd' : SoundM1OutV2 wB Fm d := by rwa [hrP_eq] at hsd
        have hcl_raw := hsd'.closeNonTri_sound hwB_np
        -- Restrict `preSet` to `unitNbs M.X Fm.pCur` so `outer_closeRight13_none_preSet` applies directly!
        let F_std : Frontier M :=
          { OuterMntiExec.m1BaseFrontier Fm with
            preSet := (insert wB Fm.preSet) ∩ unitNbs M.X Fm.pCur }
        have hcl_std : SoundDP13 F_std (closeM1NonTri d) := by
          intro s hgt
          obtain ⟨T, pre', h1, h2, h3, h4, h5, h6, h7, h8, h9, hsc⟩ := hcl_raw s hgt
          exact ⟨T, pre', h1, h2, h3, h4, h5, h6, h7, h8,
            fun w hw hnb => h9 w (Finset.mem_inter.mp hw).1 hnb, hsc⟩
        rw [hra0] at hclose
        have hall13 : poolCloseRightAnchor13NonNeg [closeM1NonTri d] false 0 = true := by
          have h0 : decide (0 ≤ closeRightAnchor14 d 0) = true :=
            List.all_eq_true.mp hclose d hd_mem
          simp [poolCloseRightAnchor13NonNeg, closeRightAnchor14] at h0 ⊢
          exact h0
        refine outer_closeRight13_none_preSet C rEnd (F := F_std) (P := [closeM1NonTri d]) (tL_last := false)
          hcov.1.hpCur rfl (mem_insOpt_of_mem hcov.1.hpPrev_ch)
          (fun _ h => by cases h) Finset.inter_subset_right ?_ ⟨closeM1NonTri d, List.mem_singleton_self _, hcl_std⟩ hall13
        intro x hx hne v hv
        rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx hne hv) with hL | hR
        · rcases Finset.mem_insert.mp hL with rfl | hch
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by unfold Frontier.deferred; simp [F_std, OuterMntiExec.m1BaseFrontier]))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hch)
        · by_cases hvP : v = C.poly.v (C.poly.prev (deg3Idx C rEnd))
          · subst hvP
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_insOpt_of_mem hcov.1.hpPrev_ch))
          · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hR⟩)
            rcases hpre_inv v hR hvP x hx hne (Finset.mem_filter.mp hv).2 with rfl | hpre
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hpre

/-! ## Section 3: Generic `SharedEntryPayloadV2` Producer & Consumer Upgrades -/

/-- Upgrade `WinInv3V2 ... (.std Fs)` directly to genuine `OuterWinInv3.WinInv3` whenever
`em_in ≠ 1`, OR `t = 0`, OR `LFreeAt C rt ∧ v10ColState C rt 1 = .st2` (NO `CleanStrip C rt` needed!). -/
theorem winInv3_of_winInv3V2_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {pid em_in t : Nat} (ht : t < rule.nodes.length) {Fs : Frontier M}
    (hinv : WinInv3V2 C nodeGeom r0 rule pid em_in t (.std Fs))
    (hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2) :
    WinInv3 C nodeGeom r0 rule em_in t (.std Fs) := by
  classical
  have hem2 : em_in ≠ 2 := fun h2 => by
    obtain ⟨_, hEq⟩ := hinv.hm1In_iff.mpr ⟨h2, fun _ h => nomatch h⟩; cases hEq
  have h2 : WinInv2 C nodeGeom r0 rule em_in t (.std Fs) :=
    { hinv := hinv.hinv.toWinInv_std
      hs_of_ne1 := hinv.hs_of_ne1
      hm1In_iff := ⟨fun h => absurd h hem2, fun ⟨_, h⟩ => nomatch h⟩
      hs_first := hinv.hs_first }
  refine ⟨h2, fun _ => ?_⟩
  by_cases hem1 : em_in = 1
  · by_cases ht0 : t = 0
    · exact sharedEntryPayload_of_none (hinv.hs_first ht0 Fs rfl)
    · obtain ⟨hLF, hst2⟩ := hlfree hem1 (Nat.pos_of_ne_zero ht0)
      set r := cycShift (numIntervals_pos C) r0 t
      have hsh_std : SharedEntryPayloadV2 C r Fs := by simpa only [r] using hinv.hs_shared ht
      intro u hu
      obtain ⟨hz0, hu_up, hu_rep⟩ := hsh_std u hu
      have hcard2 : (apexUpper C r 0).card = 2 := by
        simpa [v10Upper] using (v10ColState_st2_iff 1).mp hst2
      have hSpanNE : Nonempty (SpanUpperAngles C r 0) :=
        spanUpperAngles_nonempty hLF.1 hLF.2.1 ⟨u, hu_up⟩
      set A : SpanUpperAngles C r 0 := Classical.choice hSpanNE
      have hL_v10 : v10LeftPoint C r 1 = A.l := by
        unfold v10LeftPoint v10ChosenSpan; rw [dite_eq_left hSpanNE]; rfl
      have hA_gap : Real.pi / 3 ≤ A.aL - A.aR := by
        have hg := A.gap; rw [hcard2] at hg; norm_num at hg; linarith
      have hA_lo : -Real.pi / 3 ≤ A.aR := by
        have := A.hR_lo; linarith [intConc_le_two_pi_div_three C r 1]
      have hA_hi : A.aL ≤ 2 * Real.pi / 3 := by
        have := A.hL_hi; rw [hz0] at this; linarith
      have hA_ne : A.l ≠ A.s := by
        intro he
        have hrep := A.hs_rep.symm.trans (he.symm.trans A.hl_rep)
        exact rs_uVec_ne_of_angle_diff (by linarith) (by linarith [Real.pi_pos])
          (add_left_cancel hrep)
      have hpair : apexUpper C r 0 = {A.l, A.s} := by
        have hsub : ({A.l, A.s} : Finset Plane) ⊆ apexUpper C r 0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact A.hl; exact A.hs
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hA_ne, hcard2])).symm
      have hu_eq_l : u = A.l := by
        have hm : u ∈ ({A.l, A.s} : Finset Plane) := hpair ▸ hu_up
        rcases Finset.mem_insert.mp hm with rfl | hs
        · rfl
        · exfalso
          rw [Finset.mem_singleton] at hs
          have hrep := A.hs_rep.symm.trans (hs.symm.trans hu_rep)
          exact rs_uVec_ne_of_angle_diff (by linarith) (by linarith [Real.pi_pos])
            (add_left_cancel hrep)
      have hnot_q2 : dist (ivQ C r 2) u ≠ 1 := by
        intro hadj
        have hq : ivQ C r 1 = ivP C r 2 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3) :=
          qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) 1)
        have hmid : u + ivP C r 2 - ivQ C r 1 = ivQ C r 1 := by
          change u = ivQ C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3) at hu_rep
          rw [hu_rep, hq]; abel
        have huq : dist u (ivQ C r 1) = 1 := by
          rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_up).1).2
        have hne : u ≠ ivP C r 2 := fun heq =>
          (Finset.mem_sdiff.mp hu_up).2 (by simp [heq, ivP])
        have hchoices := unit_common_nb_eq_or_rhombus
          huq (ivQ_dists C r 1).2 (by simpa only [dist_comm] using hadj)
          (ivQ_dists C r 2).1 hne
        have heq : ivQ C r 2 = ivQ C r 1 := by
          rcases hchoices with h | h
          · exact h
          · exact h.trans hmid
        exact (cleanAt_apex_chord hLF.2.1).1 heq.symm
      exact ⟨hst2, hu_eq_l.trans hL_v10.symm, hnot_q2⟩
  · exact sharedEntryPayload_of_none (hinv.hs_of_ne1 hem1 Fs rfl)

/-- Direct `SubStripCtx` `off = 0` consumer alignment from `SharedEntryPayloadV2` when
`ctx.subColState 0 = .st2` and `u ∈ ctx.U 0` (covers `m5i` `L4 = 1, deg(u5) = 6`!). -/
lemma subLeftSlot_of_sharedEntryV2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {sz : ℕ}
    (ctx : SubStripCtx C r 0 sz) (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    (pinR : Bool) {F : Frontier M} (hsh : SharedEntryPayloadV2 C r F)
    (hst2 : ctx.subColState 0 = .st2)
    (hu_mem : ∀ u, F.sCur = some u → u ∈ ctx.U ⟨0, by omega⟩)
    (_htri2 : isTriEdge M.X C (intVert C r 2))
    (hq12_ne : ivQ C r 1 ≠ ivQ C r 2) :
    ∀ u, F.sCur = some u →
      subLeftSlot ctx false pinR 0 = some u ∧ dist (ivQ C r 2) u ≠ 1 := by
  classical
  intro u hu
  obtain ⟨hz0, hu_up, hu_rep⟩ := hsh u hu
  have hc_sub : (ctx.U ⟨0, by omega⟩).card = 2 :=
    (ctx.sub_colState_st2_iff hsmall (by omega : 0 < sz)).mp hst2
  obtain ⟨hLm, hRm, hLR_ne, hpair⟩ := sub_card_two_eq_pair ctx (by omega : 0 < sz) hc_sub
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨0, by omega⟩ (Finset.card_pos.mp (by omega))
  have hL_eq : ctx.subLeftPoint 0 = A.l := by simp [SubStripCtx.subLeftPoint, show 0 < sz by omega, hA]
  have hR_eq : ctx.subRightPoint 0 = A.s := by simp [SubStripCtx.subRightPoint, show 0 < sz by omega, hA]
  have hA_gap : Real.pi / 3 ≤ A.aL - A.aR := by
    have hg := A.gap; rw [hc_sub] at hg; norm_num at hg; linarith
  have hτ0 : ctx.τ ⟨0, by omega⟩ = 0 :=
    le_antisymm ((ctx.hτ_le ⟨0, by omega⟩).trans hz0.le) (ctx.hτ_nn ⟨0, by omega⟩)
  have hA_hi : A.aL ≤ 2 * Real.pi / 3 := by
    have := A.hL_hi; rw [hτ0] at this; linarith
  have hA_lo : 0 ≤ A.aR := A.hR0
  have hu_in : u ∈ ({ctx.subLeftPoint 0, ctx.subRightPoint 0} : Finset Plane) :=
    hpair ▸ hu_mem u hu
  have hu_eq_L : u = ctx.subLeftPoint 0 := by
    rcases Finset.mem_insert.mp hu_in with h | h
    · exact h
    · exfalso
      rw [Finset.mem_singleton, hR_eq] at h
      have hrepA : A.s = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + A.aR) := by
        change A.s = ivQ C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + A.aR)
        simpa only [Nat.zero_add] using A.hs_rep
      have hrep := hrepA.symm.trans (h.symm.trans hu_rep)
      exact rs_uVec_ne_of_angle_diff (by linarith) (by linarith [Real.pi_pos])
        (add_left_cancel hrep)
  have heff : subEffCol ctx false pinR 0 = .st2 := by unfold subEffCol; simp [hst2]
  have hslot : subLeftSlot ctx false pinR 0 = some u := by
    simp [subLeftSlot, heff, V10ColState.hasL, show 0 < sz by omega, hu_eq_L]
  have hnot_q2 : dist (ivQ C r 2) u ≠ 1 := by
    intro hadj
    have hq : ivQ C r 1 = ivP C r 2 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) 1)
    have hmid : u + ivP C r 2 - ivQ C r 1 = ivQ C r 1 := by
      change u = ivQ C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3) at hu_rep
      rw [hu_rep, hq]; abel
    have huq : dist u (ivQ C r 1) = 1 := by
      rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_up).1).2
    have hne : u ≠ ivP C r 2 := fun heq =>
      (Finset.mem_sdiff.mp hu_up).2 (by simp [heq, ivP])
    have hchoices := unit_common_nb_eq_or_rhombus
      huq (ivQ_dists C r 1).2 (by simpa only [dist_comm] using hadj)
      (ivQ_dists C r 2).1 hne
    have heq : ivQ C r 2 = ivQ C r 1 := by
      rcases hchoices with h | h
      · exact h
      · exact h.trans hmid
    exact hq12_ne heq.symm
  exact ⟨hslot, hnot_q2⟩

private noncomputable def rs_frame (p : Plane) (θ : ℝ) (v : Plane) : Plane :=
  rotBack (uVec θ) (v - p)

private lemma rs_frame_dist (p : Plane) (θ : ℝ) (v w : Plane) :
    dist (rs_frame p θ v) (rs_frame p θ w) = dist v w := by
  rw [rs_frame, rs_frame, rotBack_dist]
  · exact dist_sub_right v w p
  · change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rs_frame_self (p : Plane) (θ : ℝ) : rs_frame p θ p = 0 := by
  ext i
  fin_cases i <;> simp [rs_frame, rotBack, uVec]

private lemma rs_frame_add_vec (p v : Plane) (θ a : ℝ) :
    rs_frame p θ (v + uVec (θ + a)) = rs_frame p θ v + uVec a := by
  ext i
  fin_cases i <;> simp [rs_frame, rotBack, uVec, Real.cos_add, Real.sin_add]
  · linear_combination Real.cos a * Real.sin_sq_add_cos_sq θ
  · linear_combination Real.sin a * Real.sin_sq_add_cos_sq θ

private lemma rs_frame_sub_vec (p v : Plane) (θ : ℝ) :
    rs_frame p θ (v - uVec θ) = rs_frame p θ v - uVec 0 := by
  ext i
  fin_cases i <;> simp [rs_frame, rotBack, uVec]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rs_cos_near_zero {t : ℝ} (ht : |t| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos t := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) ht
  simpa only [Real.cos_abs, Real.cos_pi_div_three] using h

private lemma rs_left_center_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * Real.pi / 3) :
    Real.cos (2 * Real.pi / 3 + t) ≤ -(1 / 2 : ℝ) ∧
    Real.sin (2 * Real.pi / 3 + t) ≤ Real.sqrt 3 / 2 := by
  have hcos := rs_cos_near_zero (t := t - Real.pi / 3) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 3 - t)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi / 2)
    (by linarith : Real.pi / 3 - t ≤ Real.pi / 3)
  constructor
  · rw [show 2 * Real.pi / 3 + t = (t - Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
    linarith
  · rw [show 2 * Real.pi / 3 + t = Real.pi - (Real.pi / 3 - t) by ring, Real.sin_pi_sub]
    simpa only [Real.sin_pi_div_three] using hsin

private lemma rs_right_center_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * Real.pi / 3) :
    -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi / 3 - t) ∧
    1 ≤ (1 + Real.cos (2 * Real.pi / 3 - t)) / 2 +
      Real.sqrt 3 / 2 * Real.sin (2 * Real.pi / 3 - t) := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith : 0 ≤ 2 * Real.pi / 3 - t)
    (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi)
    (by linarith : 2 * Real.pi / 3 - t ≤ 2 * Real.pi / 3)
  have he : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  refine ⟨by simpa only [he] using hcos, ?_⟩
  have hc := rs_cos_near_zero (t := Real.pi / 3 - t) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hid : Real.cos (Real.pi / 3 - t) =
      Real.cos (2 * Real.pi / 3 - t) / 2 + Real.sqrt 3 / 2 * Real.sin (2 * Real.pi / 3 - t) := by
    rw [show Real.pi / 3 - t = (2 * Real.pi / 3 - t) - Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  linarith

private lemma rs_two_disks_rigidity {a b x y z w s : ℝ}
    (hs : s ^ 2 = 3) (hs0 : 0 < s)
    (ha : a ≤ -1) (hb : b ≤ 0) (hz : 1 / 2 ≤ z) (hzw : 1 ≤ z / 2 + s / 2 * w)
    (hL : (x - a) ^ 2 + (y - b) ^ 2 = 1)
    (hR : (x - z) ^ 2 + (y - w) ^ 2 = 1)
    (hu : 1 ≤ x ^ 2 + y ^ 2) :
    a = -1 ∧ b = 0 ∧ z = 1 / 2 ∧ w = s / 2 ∧ x = -(1 / 2) ∧ y = s / 2 := by
  have hxa : x ≤ a + 1 := by nlinarith [sq_nonneg (y - b)]
  have hxz : z - 1 ≤ x := by nlinarith [sq_nonneg (y - w)]
  have hd : (x / 2 + s / 2 * y - (z / 2 + s / 2 * w)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (s * (x - z) - (y - w)),
      sq_nonneg (x - z), sq_nonneg (y - w)]
  have hproj : 0 ≤ x / 2 + s / 2 * y := by nlinarith
  have hy : 0 ≤ y := by nlinarith
  have hprod : 0 ≤ (x - a - (x + 1)) * (x - a + (x + 1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hyprod : 0 ≤ (-b) * (2 * y - b) := mul_nonneg (by linarith) (by linarith)
  have hx : x = -(1 / 2 : ℝ) := by nlinarith only [hu, hL, hprod, hyprod, hxz, hz]
  have hu1 : x ^ 2 + y ^ 2 = 1 := by nlinarith only [hu, hL, hprod, hyprod, hx]
  have hy' : y = s / 2 := by nlinarith only [hu1, hx, hs, hs0, hy]
  have hz' : z = 1 / 2 := by nlinarith only [hR, hx, hz, sq_nonneg (y - w)]
  have hw' : w = s / 2 := by rw [hx, hz', hy'] at hR; nlinarith only [hR, sq_nonneg (s / 2 - w)]
  have ha' : a = -1 := by rw [hx, hy'] at hL; nlinarith only [hL, ha, hb, hs, hs0, mul_nonneg (neg_nonneg.mpr hb) hs0.le]
  have hb' : b = 0 := by rw [hx, hy', ha'] at hL; nlinarith only [hL, hb, hs, hs0]
  exact ⟨ha', hb', hz', hw', hx, hy'⟩

private lemma rs_shared_frame_rigidity {p qL qR q0 u : Plane} {θ tL tR : ℝ}
    (hL0 : 0 ≤ tL) (hL1 : tL ≤ 2 * Real.pi / 3)
    (hR0 : 0 ≤ tR) (hR1 : tR ≤ 2 * Real.pi / 3)
    (hq0 : q0 = p + uVec (θ + 2 * Real.pi / 3))
    (hqL : qL = p - uVec θ + uVec (θ + (2 * Real.pi / 3 + tL)))
    (hqR : qR = p + uVec (θ + Real.pi / 3) + uVec (θ + (2 * Real.pi / 3 - tR)))
    (huL : dist u qL = 1) (huR : dist u qR = 1) (hu0 : 1 ≤ dist u q0) :
    dist qL q0 = 1 ∧ dist qR q0 = 1 ∧
      u = qL + uVec (θ + Real.pi / 3) ∧ u = qR + uVec (θ + Real.pi) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc120 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs120 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hp : rs_frame q0 θ p = -uVec (2 * Real.pi / 3) := by
    have hh := rs_frame_add_vec q0 p θ (2 * Real.pi / 3)
    rw [← hq0, rs_frame_self] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hlf : rs_frame q0 θ qL = -uVec (2 * Real.pi / 3) - uVec 0 + uVec (2 * Real.pi / 3 + tL) := by
    rw [hqL, rs_frame_add_vec, rs_frame_sub_vec, hp]
  have hrf : rs_frame q0 θ qR = -uVec (2 * Real.pi / 3) + uVec (Real.pi / 3) + uVec (2 * Real.pi / 3 - tR) := by
    rw [hqR, rs_frame_add_vec, rs_frame_add_vec, hp]
  have hLsq := congrArg (fun x : ℝ => x ^ 2) huL
  have hRsq := congrArg (fun x : ℝ => x ^ 2) huR
  have husq : 1 ≤ dist u q0 ^ 2 := by nlinarith only [hu0]
  rw [← rs_frame_dist q0 θ, plane_dist_sq] at hLsq hRsq
  rw [← rs_frame_dist q0 θ, rs_frame_self, plane_dist_sq] at husq
  simp only [PiLp.zero_apply, sub_zero] at husq
  norm_num only [one_pow] at hLsq hRsq
  obtain ⟨hlx, hly⟩ := rs_left_center_bounds hL0 hL1
  obtain ⟨hrx, hry⟩ := rs_right_center_bounds hR0 hR1
  have hl0 : (rs_frame q0 θ qL) 0 ≤ -1 := by
    rw [hlf]; change -Real.cos (2 * Real.pi / 3) - Real.cos 0 + Real.cos (2 * Real.pi / 3 + tL) ≤ -1
    rw [hc120, Real.cos_zero]; linarith
  have hl1 : (rs_frame q0 θ qL) 1 ≤ 0 := by
    rw [hlf]; change -Real.sin (2 * Real.pi / 3) - Real.sin 0 + Real.sin (2 * Real.pi / 3 + tL) ≤ 0
    rw [hs120, Real.sin_zero]; linarith
  have hr0 : 1 / 2 ≤ (rs_frame q0 θ qR) 0 := by
    rw [hrf]; change 1 / 2 ≤ -Real.cos (2 * Real.pi / 3) + Real.cos (Real.pi / 3) + Real.cos (2 * Real.pi / 3 - tR)
    rw [hc120, Real.cos_pi_div_three]; linarith
  have hr1 : 1 ≤ (rs_frame q0 θ qR) 0 / 2 + Real.sqrt 3 / 2 * (rs_frame q0 θ qR) 1 := by
    rw [hrf]
    change 1 ≤ (-Real.cos (2 * Real.pi / 3) + Real.cos (Real.pi / 3) + Real.cos (2 * Real.pi / 3 - tR)) / 2 +
      Real.sqrt 3 / 2 * (-Real.sin (2 * Real.pi / 3) + Real.sin (Real.pi / 3) + Real.sin (2 * Real.pi / 3 - tR))
    rw [hc120, hs120, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith only [hry]
  obtain ⟨ha, hb, hz, hw, hx, hy⟩ := rs_two_disks_rigidity hs hs0 hl0 hl1 hr0 hr1 hLsq hRsq husq
  have hqLsq : dist qL q0 ^ 2 = 1 := by
    rw [← rs_frame_dist q0 θ, rs_frame_self, plane_dist_sq]
    simp only [PiLp.zero_apply, sub_zero, ha, hb]; norm_num
  have hqRsq : dist qR q0 ^ 2 = 1 := by
    rw [← rs_frame_dist q0 θ, rs_frame_self, plane_dist_sq]
    simp only [PiLp.zero_apply, sub_zero, hz, hw]; nlinarith only [hs]
  have hinj : Function.Injective (rs_frame q0 θ) := by
    intro v w he; apply dist_eq_zero.mp; rw [← rs_frame_dist q0 θ, he, dist_self]
  refine ⟨by nlinarith only [hqLsq, dist_nonneg (x := qL) (y := q0)],
    by nlinarith only [hqRsq, dist_nonneg (x := qR) (y := q0)], ?_, ?_⟩
  · apply hinj; rw [rs_frame_add_vec]; ext i; fin_cases i
    · change (rs_frame q0 θ u) 0 = (rs_frame q0 θ qL) 0 + Real.cos (Real.pi / 3)
      rw [hx, ha, Real.cos_pi_div_three]; norm_num
    · change (rs_frame q0 θ u) 1 = (rs_frame q0 θ qL) 1 + Real.sin (Real.pi / 3)
      rw [hy, hb, Real.sin_pi_div_three]; ring
  · apply hinj; rw [rs_frame_add_vec]; ext i; fin_cases i
    · change (rs_frame q0 θ u) 0 = (rs_frame q0 θ qR) 0 + Real.cos Real.pi
      rw [hx, hz, Real.cos_pi]; norm_num
    · change (rs_frame q0 θ u) 1 = (rs_frame q0 θ qR) 1 + Real.sin Real.pi
      rw [hy, hw, Real.sin_pi]; ring

private lemma rs_shared_flank_geometry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    {u : Plane} (huL : u ∈ apexUpper C r n)
    (huR : u ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0) :
    intConc C r (n + 1) = 0 ∧ intConc C (cycNext (numIntervals_pos C) r) 0 = 0 ∧
    u = intApex C r (n + 1) + uVec (walkAngle C (deg3Idx C r) (n + 1) + Real.pi / 3) ∧
    u = intApex C (cycNext (numIntervals_pos C) r) 1 +
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) 1 + 2 * Real.pi / 3) := by
  let θ := walkAngle C (deg3Idx C r) (n + 2)
  let p := C.poly.v (intVert C r (n + 3))
  have hLA' : CleanAt C r (n + 3) := by
    have hh := (cleanAt_add_intLen C r 0).mpr hLA
    simpa only [hlen, Nat.add_zero] using hh
  obtain ⟨hqq, hqq', hqX, _, hturn, _⟩ := triJunction_frame (k := n + 2) hlen hJ
  have hq0 : intApex C r (n + 2) = p + uVec (θ + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) (n + 2))
  have hwa : walkAngle C (deg3Idx C r) (n + 1) = θ + intConc C r (n + 1) := by
    have hh := intConc_eq_walkAngle_sub C r (n + 1)
    dsimp only [θ]; linarith only [hh]
  have hwb : walkAngle C (deg3Idx C r) (n + 4) = θ + Real.pi / 3 - intConc C r (n + 3) := by
    have hh := intConc_eq_walkAngle_sub C r (n + 3)
    dsimp only [θ]; linarith only [hh, hturn]
  have hpL : C.poly.v (intVert C r (n + 2)) = p - uVec θ := by
    have hh := edge_uVec_eq C (deg3Idx C r) (n + 2)
    change p - C.poly.v (intVert C r (n + 2)) = uVec θ at hh
    rw [← hh]; abel
  have hpR : C.poly.v (intVert C r (n + 4)) = p + uVec (θ + Real.pi / 3) := by
    have hh := edge_uVec_eq C (deg3Idx C r) (n + 3)
    rw [hturn] at hh
    change C.poly.v (intVert C r (n + 4)) - p = uVec (θ + Real.pi / 3) at hh
    rw [← hh]; abel
  have hqL : intApex C r (n + 1) = p - uVec θ +
      uVec (θ + (2 * Real.pi / 3 + intConc C r (n + 1))) := by
    have hh : intApex C r (n + 1) = C.poly.v (intVert C r (n + 2)) +
        uVec (walkAngle C (deg3Idx C r) (n + 1) + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) (n + 1))
    rw [hh, hpL, hwa]; congr 2; ring
  have hqR : intApex C r (n + 4) = p + uVec (θ + Real.pi / 3) +
      uVec (θ + (2 * Real.pi / 3 - intConc C r (n + 3))) := by
    have hh : intApex C r (n + 4) = C.poly.v (intVert C r (n + 4)) +
        uVec (walkAngle C (deg3Idx C r) (n + 4) + Real.pi / 3) :=
      qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (n + 4))
    rw [hh, hpR, hwb]; congr 2; ring
  have hqR' : intApex C r (n + 4) = intApex C (cycNext (numIntervals_pos C) r) 1 := by
    have hh := intApex_add_intLen C r 1
    simpa only [hlen, Nat.add_assoc] using hh
  have hq0' := hqq.trans hqq'
  have hdL : dist u (intApex C r (n + 1)) = 1 := by
    rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huL).1).2
  have hdR : dist u (intApex C r (n + 4)) = 1 := by
    rw [hqR', dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2
  have hne : u ≠ intApex C r (n + 2) := by
    intro he; apply (Finset.mem_sdiff.mp huR).2; simp [he, hq0']
  have hd0 : 1 ≤ dist u (intApex C r (n + 2)) := M.hX (apexUpper_mem_X huR) hqX hne
  obtain ⟨hdqL, hdqR, huLrep, huRrep⟩ := rs_shared_frame_rigidity
    (cleanAt_conc_nonneg hRB) (intConc_le_two_pi_div_three C r (n + 1))
    (cleanAt_conc_nonneg hLA') (intConc_le_two_pi_div_three C r (n + 3)) hq0 hqL hqR hdL hdR hd0
  have hzL : intConc C r (n + 1) = 0 := (cleanAt_apex_chord hRB).2.2.mp hdqL
  have hzR : intConc C (cycNext (numIntervals_pos C) r) 0 = 0 := by
    apply (cleanAt_apex_chord hLA).2.2.mp
    simpa only [hqR', hq0', dist_comm] using hdqR
  have hzR' : intConc C r (n + 3) = 0 := by
    have hh := intConc_add_intLen C r 0
    simpa only [hlen, Nat.add_zero, hzR] using hh
  refine ⟨hzL, hzR, ?_, ?_⟩
  · simpa only [hwa, hzL, add_zero] using huLrep
  · have hv := uVec_walkAngle_add_intLen C r 1 (2 * Real.pi / 3)
    rw [hlen] at hv
    have hw : walkAngle C (deg3Idx C r) (n + 3 + 1) = θ + Real.pi / 3 := by
      simpa only [hzR', sub_zero] using hwb
    rw [hw, show θ + Real.pi / 3 + 2 * Real.pi / 3 = θ + Real.pi by ring] at hv
    simpa only [hqR', hv] using huRrep

/-- Producer: from `CleanStrip C r` (`RFreeAt`), any `em_out = 1` exit across `TriJunction C r`
with `CleanAt C (cycNext r) 0` and an overlap witness `w ∈ apexUpper C r (D - 3) ∩ apexUpper C r' 0`
yields `SharedEntryPayloadV2 C r' F1` (requiring NO `CleanStrip C r'` on `r'`!). -/
theorem sharedEntryPayloadV2_of_clean_exit {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) (h3 : 3 ≤ intLen C r)
    {F1 : Frontier M}
    (hs_right : ∀ u, F1.sCur = some u → u = v10RightPoint C r (intLen C r - 2))
    (hJ : TriJunction C r)
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    {w : Plane} (hw : w ∈ apexUpper C r (intLen C r - 3) ∩
      apexUpper C (cycNext (numIntervals_pos C) r) 0) :
    SharedEntryPayloadV2 C (cycNext (numIntervals_pos C) r) F1 := by
  classical
  intro u hu
  set n := intLen C r - 3
  have hlen : intLen C r = n + 3 := by omega
  have hRA : CleanAt C r n := cleanAt_of_cleanStrip hS (by omega)
  have hRB : CleanAt C r (n + 1) := cleanAt_of_cleanStrip hS (by omega)
  obtain ⟨hzL, hzR, hwL, hwR⟩ :=
    rs_shared_flank_geometry hlen hJ hRB hLA (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
  have hpos : (v10Upper C r (n + 1)).Nonempty :=
    ⟨w, by simpa only [v10Upper, show n + 1 - 1 = n by omega] using (Finset.mem_inter.mp hw).1⟩
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ n + 1) (by omega) hpos
  have hn : n + 1 - 1 = n := by omega
  have hb := A.bounds hS (by omega) (by simpa only [hn] using (Finset.mem_inter.mp hw).1)
    (a := Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩ (by simpa only [hn] using hwL)
  have he : A.aR = Real.pi / 3 := by
    have hh : Real.pi / 3 ≤ A.aR := by simpa only [hn, hzL, sub_zero] using A.hR_lo
    linarith only [hb.1, hh]
  have hw_eq : w = v10RightPoint C r (n + 1) := by
    simp only [v10RightPoint, hA, Option.map_some, Option.getD_some]
    rw [A.hs_rep, he]
    simpa only [hn] using hwL
  have hu_eq : u = w := by
    have hr := hs_right u hu
    rw [show intLen C r - 2 = n + 1 by omega] at hr
    exact hr.trans hw_eq.symm
  subst hu_eq
  exact ⟨hzR, (Finset.mem_inter.mp hw).2, hwR⟩

/-- Producer: from ANY `SubStripCtx C r off sz` (`off + sz + 2 = intLen C r`, `sz ≥ 1`) with
`(ctx.U (sz - 1)).card = 2`, `CleanAt C r (intLen C r - 2)`, `TriJunction C r`,
`CleanAt C (cycNext r) 0`, and `w ∈ ctx.U (sz - 1) ∩ apexUpper C (cycNext r) 0`
(covering `EndA`, `M5i` including `Mid5LawAR`, `Mnti`, and `S3`!),
any `F1.sCur = some u` with `subRightSlot ctx pinL false (sz - 1) = some u` satisfies
`SharedEntryPayloadV2 C (cycNext r) F1`! -/
theorem sharedEntryPayloadV2_of_sub_exit {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {off sz : ℕ}
    (ctx : SubStripCtx C r off sz) (hsz : 1 ≤ sz)
    (hE_eq : off + sz + 2 = intLen C r)
    (hcard2 : (ctx.U ⟨sz - 1, by omega⟩).card = 2)
    (hRB : CleanAt C r (intLen C r - 2))
    (hJ : TriJunction C r)
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    {w : Plane} (hw_sub : w ∈ ctx.U ⟨sz - 1, by omega⟩)
    (hw_next : w ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0)
    {F1 : Frontier M} {pinL : Bool}
    (hs_right : ∀ u, F1.sCur = some u → subRightSlot ctx pinL false (sz - 1) = some u) :
    SharedEntryPayloadV2 C (cycNext (numIntervals_pos C) r) F1 := by
  classical
  intro u hu
  set n := intLen C r - 3
  have hlen : intLen C r = n + 3 := by omega
  have hoff_n : off + (sz - 1) = n := by omega
  have hwL_up : w ∈ apexUpper C r n := by
    have h1 := ctx.hU_sub ⟨sz - 1, by omega⟩ hw_sub
    simpa only [v10Upper, hoff_n, Nat.add_sub_cancel] using h1
  obtain ⟨hzL, hzR, hwL, hwR⟩ :=
    rs_shared_flank_geometry hlen hJ (by simpa only [show intLen C r - 2 = n + 1 by omega] using hRB)
      hLA hwL_up hw_next
  obtain ⟨_, _, _, hpair⟩ := sub_card_two_eq_pair ctx (by omega : sz - 1 < sz) hcard2
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨sz - 1, by omega⟩ (Finset.card_pos.mp (by omega))
  have hL_eq : ctx.subLeftPoint (sz - 1) = A.l := by
    simp [SubStripCtx.subLeftPoint, show sz - 1 < sz by omega, hA]
  have hR_eq : ctx.subRightPoint (sz - 1) = A.s := by
    simp [SubStripCtx.subRightPoint, show sz - 1 < sz by omega, hA]
  have hA_gap : Real.pi / 3 ≤ A.aL - A.aR := by
    have hg := A.gap; rw [hcard2] at hg; norm_num at hg; linarith
  have hτ_last : ctx.τ ⟨sz, by omega⟩ = 0 := by
    have hle := ctx.hτ_le ⟨sz, by omega⟩
    have idx_eq : off + sz = n + 1 := by omega
    dsimp only at hle
    exact le_antisymm (hle.trans (idx_eq ▸ hzL).le) (ctx.hτ_nn ⟨sz, by omega⟩)
  have hA_lo : Real.pi / 3 ≤ A.aR := by
    have hlo := A.hR_lo
    have hfin : (⟨sz - 1 + 1, by omega⟩ : Fin (sz + 1)) = ⟨sz, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin, hτ_last] at hlo
    linarith
  have hw_in : w ∈ ({ctx.subLeftPoint (sz - 1), ctx.subRightPoint (sz - 1)} : Finset Plane) :=
    hpair ▸ hw_sub
  have hw_eq_R : w = ctx.subRightPoint (sz - 1) := by
    rcases Finset.mem_insert.mp hw_in with h | h
    · exfalso
      rw [hL_eq] at h
      have hrepA : A.l = intApex C r (n + 1) + uVec (walkAngle C (deg3Idx C r) (n + 1) + A.aL) := by
        change A.l = ivQ C r (n + 1) + uVec (walkAngle C (deg3Idx C r) (n + 1) + A.aL)
        simpa only [hoff_n] using A.hl_rep
      have hrep := hwL.symm.trans (h.trans hrepA)
      have hA_hi := A.hLpi
      exact rs_uVec_ne_of_angle_diff (by linarith) (by linarith [Real.pi_pos])
        (add_left_cancel hrep)
    · exact Finset.mem_singleton.mp h
  have hu_slot := hs_right u hu
  unfold subRightSlot at hu_slot
  split_ifs at hu_slot with hhas
  have hu_eq_R : u = ctx.subRightPoint (sz - 1) := (Option.some.inj hu_slot).symm
  have hu_eq_w : u = w := hu_eq_R.trans hw_eq_R.symm
  subst hu_eq_w
  exact ⟨hzR, hw_next, hwR⟩

/-! ## Section 4: Two-Rhombus `m1ActualB` / `m1ActualA` Separation Lemmas -/

private lemma uVec_ne_of_angle_diff {α β : ℝ} (hlo : Real.pi / 3 ≤ β - α)
    (hhi : β - α ≤ 5 * Real.pi / 3) : uVec α ≠ uVec β := by
  intro heq
  have hdot_self : dot2 (uVec α) (uVec α) = 1 := by
    rw [dot2_uVec_eq_cos, sub_self, Real.cos_zero]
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

/-- When `dist (ivQ C rL (n + 2)) (m1ActualB C rM1) = 1`, `m1ActualB C rM1` cannot lie in
`apexUpper C rL n` (`dist (ivQ C rL (n + 1)) (m1ActualB C rM1) ≠ 1`), so `sM ≠ some (m1ActualB C rM1)`. -/
theorem m1ActualB_not_prev_apexUpper {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {rL rM1 : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = rM1)
    (hm1 : IsM1Edge C rM1)
    (hdm : m1Delta C rM1 ≤ Real.pi / 3)
    (hlen : intLen C rL = n + 3)
    (hB : CleanAt C rL (n + 1))
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C rM1)))
    (hdq : dist (ivQ C rL (n + 2)) (m1ActualB C rM1) = 1) :
    m1ActualB C rM1 ∉ apexUpper C rL n := by
  intro hmem
  obtain ⟨e3, e4, e2, w3, _⟩ := m1_left_frame_gen hr hm1 htri hlen
  obtain ⟨_, hbX, hpAwB, hpBqA, _, _, hba_lo, _, _, hba_hi, _⟩ := m1_actual_geometry hm1
  have hqA_eq : m1ActualA C rM1 = ivQ C rL (n + 2) := by
    rw [m1_actualA_eq_apex htri]; unfold m1ApexL ivQ; rw [e2, ← e3]
  set pL := ivP C rL (n + 2)
  set pA := ivP C rL (n + 3)
  set pB := ivP C rL (n + 4)
  set qL := ivQ C rL (n + 1)
  set q := ivQ C rL (n + 2)
  set wB := m1ActualB C rM1
  have hpA_eq : C.poly.v (deg3Idx C rM1) = pA := by unfold pA ivP; rw [e3]
  have hpB_eq : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) = pB := by
    unfold pB ivP; rw [e4]
  have hdpBwB : dist pB wB = 1 := by
    have := (Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := rM1)).2).2
    rwa [hpB_eq] at this
  have hdpApB : dist pA pB = 1 := by
    have := C.edge_dist_one (intVert C rL (n + 3))
    rwa [intVert_next] at this
  have hdqpA : dist q pA = 1 := by rw [dist_comm]; exact (ivQ_dists C rL (n + 2)).2
  have hq_ne_pB : q ≠ pB := fun he => by
    have hbd := (bdFlank_spec M.hX C _ (deg3Idx_deg C rM1).ge).1
    have hneN := (Finset.mem_erase.mp (Finset.mem_erase.mp hbd).2).1
    rw [m1_next_index hm1, hpB_eq] at hneN
    exact hneN (hqA_eq.trans he)
  have hwB_ne_pA : wB ≠ pA := fun he => by
    have hbd := (bdFlank_spec M.hX C _ (deg3Idx_deg C (cycNext (numIntervals_pos C) rM1)).ge).2.2.1
    have hneP := (Finset.mem_erase.mp hbd).1
    have hprevB : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) rM1)) = deg3Idx C rM1 := by
      rw [← m1_next_index hm1, C.poly.prev_next]
    exact hneP (by change wB = _; rw [hprevB, hpA_eq]; exact he)
  -- Rhombus 1: `(pA, q, wB, pB)` gives `wB - q = pB - pA`.
  have hrh1 : wB = q + pB - pA :=
    (unit_common_nb_eq_or_rhombus hdqpA (by rw [dist_comm]; exact hdpApB) hdq hdpBwB hq_ne_pB).resolve_left hwB_ne_pA
  -- Rhombus 2: `(pL, qL, wB, q)` gives `wB - q = qL - pL`.
  have hdqLwB : dist qL wB = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
  have hwB_ne_pL : wB ≠ pL := fun he =>
    (Finset.mem_sdiff.mp hmem).2 (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hqL_ne_q : qL ≠ q := (cleanAt_apex_chord hB).1
  have hrh2 : wB = qL + q - pL :=
    (unit_common_nb_eq_or_rhombus (by rw [dist_comm]; exact (ivQ_dists C rL (n + 1)).2)
      (by rw [dist_comm]; exact (ivQ_dists C rL (n + 2)).1)
      hdqLwB hdq hqL_ne_q).resolve_left hwB_ne_pL
  have hvec_eq : pB - pA = qL - pL := by
    have h1 : wB - q = pB - pA := by rw [hrh1]; abel
    have h2 : wB - q = qL - pL := by rw [hrh2]; abel
    exact h1.symm.trans h2
  have he3_vec : pB - pA = uVec (walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1AlphaOut C rM1) := by
    show C.poly.v (intVert C rL (n + 4)) - C.poly.v (intVert C rL (n + 3)) = _
    rw [← w3]; exact edge_uVec_eq C (deg3Idx C rL) (n + 3)
  have hqL_vec : qL - pL = uVec (walkAngle C (deg3Idx C rL) (n + 1) + 2 * Real.pi / 3) := by
    have hqL_rep : qL = pL + uVec (walkAngle C (deg3Idx C rL) (n + 1) + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C rL) (n + 1))
    rw [hqL_rep]; abel
  rw [he3_vec, hqL_vec] at hvec_eq
  have hc : intConc C rL (n + 1) =
      walkAngle C (deg3Idx C rL) (n + 1) - walkAngle C (deg3Idx C rL) (n + 2) :=
    intConc_eq_walkAngle_sub C rL (n + 1)
  have hτ0 := cleanAt_conc_nonneg hB
  have hτ1 := intConc_le_two_pi_div_three C rL (n + 1)
  exact uVec_ne_of_angle_diff (by linarith) (by linarith) hvec_eq

/-- Mirror right-side rhombus separation: when `dist (ivQ C rR 0) (m1ActualA C rM1) = 1`,
`dist (ivQ C rR 1) (m1ActualA C rM1) ≠ 1` (needed only for the `(t = 1, la = 0, pid = 9)` swap). -/
theorem m1ActualA_not_next_ivQ1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {rM1 : Fin (numIntervals C)}
    (hm1 : IsM1Edge C rM1)
    (hdm : m1Delta C rM1 ≤ Real.pi / 3)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
    (hclean : CleanAt C (cycNext (numIntervals_pos C) rM1) 0)
    (hdq : dist (ivQ C (cycNext (numIntervals_pos C) rM1) 0) (m1ActualA C rM1) = 1) :
    dist (ivQ C (cycNext (numIntervals_pos C) rM1) 1) (m1ActualA C rM1) ≠ 1 := by
  intro hdq1
  set rR := cycNext (numIntervals_pos C) rM1
  obtain ⟨e1, _, he0_vec, _⟩ := m1_right_frame_gen hm1 htri
  obtain ⟨haX, _, hpAwB, hpBqA, _, _, _, hbb_lo, _, _, hbb_hi⟩ := m1_actual_geometry hm1
  have hqB_eq : m1ActualB C rM1 = ivQ C rR 0 := by
    rw [m1_actualB_eq_apex htri]; unfold m1ApexR ivQ
    change qInt (C.poly.v (deg3Idx C rR)) (C.poly.v (C.poly.next (deg3Idx C rR))) =
      qInt (C.poly.v (intVert C rR 0)) (C.poly.v (intVert C rR (0 + 1)))
    rw [← intVert_next, intVert_zero]
  set pA := C.poly.v (deg3Idx C rM1)
  set pB := ivP C rR 0
  set pR := ivP C rR 1
  set q := ivQ C rR 0
  set qR := ivQ C rR 1
  set wA := m1ActualA C rM1
  have hpB_eq : C.poly.v (deg3Idx C rR) = pB := by unfold pB ivP; rw [intVert_zero]
  have hpB_e1 : C.poly.v (intVert C rM1 1) = pB := by rw [e1]; exact hpB_eq
  have hdpAwA : dist pA wA = 1 :=
    (Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := rM1)).1).2
  have hdpBpA : dist pB pA = 1 := by
    rw [← hpB_e1, dist_comm]
    have h0 := C.edge_dist_one (intVert C rM1 0)
    rw [intVert_next] at h0
    simpa only [intVert_zero] using h0
  have hdqpB : dist q pB = 1 := by rw [dist_comm]; exact (ivQ_dists C rR 0).1
  have hq_ne_pA : q ≠ pA := fun he => by
    have hbd := (bdFlank_spec M.hX C _ (deg3Idx_deg C rR).ge).2.2.1
    have hneP := (Finset.mem_erase.mp hbd).1
    have hprevB : C.poly.prev (deg3Idx C rR) = deg3Idx C rM1 := by
      dsimp only [rR]; rw [← m1_next_index hm1, C.poly.prev_next]
    exact hneP (by change m1ActualB C rM1 = _; rw [hqB_eq, hprevB]; exact he)
  have hwA_ne_pB : wA ≠ pB := fun he => by
    have hbd := (bdFlank_spec M.hX C _ (deg3Idx_deg C rM1).ge).1
    have hneN := (Finset.mem_erase.mp (Finset.mem_erase.mp hbd).2).1
    rw [m1_next_index hm1, hpB_eq] at hneN
    exact hneN he
  -- Rhombus 1: `(pB, q, wA, pA)` gives `wA - q = pA - pB`.
  have hrh1 : wA = q + pA - pB :=
    (unit_common_nb_eq_or_rhombus hdqpB (by rw [dist_comm]; exact hdpBpA) hdq hdpAwA hq_ne_pA).resolve_left hwA_ne_pB
  -- Rhombus 2: `(pR, q, wA, qR)` gives `wA - q = qR - pR`.
  have hq_ne_qR : q ≠ qR := (cleanAt_apex_chord hclean).1
  have hwA_ne_pR : wA ≠ pR := fun he => by
    -- If `wA = pR`, then `(pA, pB, pR)` has `dist pA pR = 1`, so `pR ∈ unitNbs pB ∩ unitNbs pA`,
    -- making `rM1` a tri-edge!
    apply hm1.2
    rw [isTriEdge_iff_exists_common_nb]
    refine ⟨pR, C.mem_X _, he ▸ hdpAwA, ?_⟩
    rw [m1_next_index hm1]
    have h0 := C.edge_dist_one (intVert C rR 0)
    rw [intVert_next] at h0
    simpa only [intVert_zero] using h0
  have hrh2 : wA = q + qR - pR :=
    (unit_common_nb_eq_or_rhombus (by rw [dist_comm]; exact (ivQ_dists C rR 0).2)
      (by rw [dist_comm]; exact (ivQ_dists C rR 1).1)
      hdq hdq1 hq_ne_qR).resolve_left hwA_ne_pR
  have hvec_eq : pB - pA = pR - qR := by
    have h1 : wA - q = pA - pB := by rw [hrh1]; abel
    have h2 : wA - q = qR - pR := by rw [hrh2]; abel
    have h3 := h1.symm.trans h2
    calc pB - pA = -(pA - pB) := by abel
      _ = -(qR - pR) := by rw [h3]
      _ = pR - qR := by abel
  -- Walk-angle frame shift from `rM1` index `1` (`= deg3Idx C rR`) to `rR` index `0`:
  have hpB_sub_pA : pB - pA = uVec (walkAngle C (deg3Idx C rR) 0 - 2 * Real.pi / 3 + m1BetaIn C rM1) := by
    have heR : pR - pB = uVec (walkAngle C (deg3Idx C rR) 0) := by
      show C.poly.v (intVert C rR 1) - C.poly.v (intVert C rR 0) = _
      exact edge_uVec_eq C (deg3Idx C rR) 0
    have heM : pR - pB = uVec (walkAngle C (deg3Idx C rM1) 1) := by
      have h1 := edge_uVec_eq C (deg3Idx C rM1) 1
      have hs1 : shiftVert C (deg3Idx C rM1) 1 = deg3Idx C rR := e1
      have hs2 : shiftVert C (deg3Idx C rM1) 2 = intVert C rR 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← shiftVert_next, hs1]
        rfl
      simpa only [hs1, hs2, hpB_eq] using h1
    have hw_rot : uVec (walkAngle C (deg3Idx C rM1) 1 - 2 * Real.pi / 3 + m1BetaIn C rM1) =
        uVec (walkAngle C (deg3Idx C rR) 0 - 2 * Real.pi / 3 + m1BetaIn C rM1) := by
      have hu_eq : uVec (walkAngle C (deg3Idx C rM1) 1) = uVec (walkAngle C (deg3Idx C rR) 0) :=
        heM.symm.trans heR
      have hc1 := congrArg (fun v : Plane => v 0) hu_eq
      have hs1 := congrArg (fun v : Plane => v 1) hu_eq
      simp only [uVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc1 hs1
      set δ := -2 * Real.pi / 3 + m1BetaIn C rM1
      ext i; fin_cases i <;>
        simp [uVec,
          show walkAngle C (deg3Idx C rM1) 1 - 2 * Real.pi / 3 + m1BetaIn C rM1 =
            walkAngle C (deg3Idx C rM1) 1 + δ by ring,
          show walkAngle C (deg3Idx C rR) 0 - 2 * Real.pi / 3 + m1BetaIn C rM1 =
            walkAngle C (deg3Idx C rR) 0 + δ by ring,
          Real.cos_add, Real.sin_add, hc1, hs1]
    rw [← hpB_e1]; exact he0_vec.trans hw_rot
  have hpR_sub_qR : pR - qR = uVec (walkAngle C (deg3Idx C rR) 1 - 2 * Real.pi / 3) := by
    have hqR_rep : qR = pR + uVec (walkAngle C (deg3Idx C rR) 1 + Real.pi / 3) :=
      qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C rR) 1)
    have hneg : -uVec (walkAngle C (deg3Idx C rR) 1 + Real.pi / 3) =
        uVec (walkAngle C (deg3Idx C rR) 1 - 2 * Real.pi / 3) := by
      ext i; fin_cases i <;>
        simp [uVec,
          show walkAngle C (deg3Idx C rR) 1 - 2 * Real.pi / 3 =
            (walkAngle C (deg3Idx C rR) 1 + Real.pi / 3) - Real.pi by ring,
          Real.cos_sub_pi, Real.sin_sub_pi]
    calc pR - qR = -uVec (walkAngle C (deg3Idx C rR) 1 + Real.pi / 3) := by rw [hqR_rep]; abel
      _ = uVec (walkAngle C (deg3Idx C rR) 1 - 2 * Real.pi / 3) := hneg
  rw [hpB_sub_pA, hpR_sub_qR] at hvec_eq
  have hc : intConc C rR 0 = walkAngle C (deg3Idx C rR) 0 - walkAngle C (deg3Idx C rR) 1 :=
    intConc_eq_walkAngle_sub C rR 0
  have hτ0 := cleanAt_conc_nonneg hclean
  have hτ1 := intConc_le_two_pi_div_three C rR 0
  exact uVec_ne_of_angle_diff (by linarith) (by linarith) hvec_eq.symm

/-- Rhombus separation against `ivP C rR 1`: when `dist (ivQ C rR 0) (m1ActualA C rM1) = 1`,
`dist (ivP C rR 1) (m1ActualA C rM1) ≠ 1` (needed for the `(t = 1, la = 0, pid = 9)` swap). -/
theorem m1ActualA_not_next_ivP1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {rM1 : Fin (numIntervals C)}
    (hm1 : IsM1Edge C rM1)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
    (hdq : dist (ivQ C (cycNext (numIntervals_pos C) rM1) 0) (m1ActualA C rM1) = 1) :
    dist (ivP C (cycNext (numIntervals_pos C) rM1) 1) (m1ActualA C rM1) ≠ 1 := by
  intro hdp1
  set rR := cycNext (numIntervals_pos C) rM1
  obtain ⟨e1, _, _, _⟩ := m1_right_frame_gen hm1 htri
  have hqB_eq : m1ActualB C rM1 = ivQ C rR 0 := by
    rw [m1_actualB_eq_apex htri]; unfold m1ApexR ivQ
    change qInt (C.poly.v (deg3Idx C rR)) (C.poly.v (C.poly.next (deg3Idx C rR))) =
      qInt (C.poly.v (intVert C rR 0)) (C.poly.v (intVert C rR (0 + 1)))
    rw [← intVert_next, intVert_zero]
  set pA := C.poly.v (deg3Idx C rM1)
  set pB := ivP C rR 0
  set pR := ivP C rR 1
  set q := ivQ C rR 0
  set wA := m1ActualA C rM1
  have hpB_eq : C.poly.v (deg3Idx C rR) = pB := by unfold pB ivP; rw [intVert_zero]
  have hpB_e1 : C.poly.v (intVert C rM1 1) = pB := by rw [e1]; exact hpB_eq
  have hdpAwA : dist pA wA = 1 :=
    (Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := rM1)).1).2
  have hdpBpA : dist pB pA = 1 := by
    rw [← hpB_e1, dist_comm]
    have h0 := C.edge_dist_one (intVert C rM1 0)
    rw [intVert_next] at h0
    simpa only [intVert_zero] using h0
  have hdqpB : dist q pB = 1 := by rw [dist_comm]; exact (ivQ_dists C rR 0).1
  have hprevB : C.poly.prev (deg3Idx C rR) = deg3Idx C rM1 := by
    dsimp only [rR]; rw [← m1_next_index hm1, C.poly.prev_next]
  have hq_ne_pA : q ≠ pA := fun he => by
    have hbd := (bdFlank_spec M.hX C _ (deg3Idx_deg C rR).ge).2.2.1
    have hneP := (Finset.mem_erase.mp hbd).1
    exact hneP (by change m1ActualB C rM1 = _; rw [hqB_eq, hprevB]; exact he)
  have hwA_ne_pB : wA ≠ pB := fun he => by
    have hbd := (bdFlank_spec M.hX C _ (deg3Idx_deg C rM1).ge).1
    have hneN := (Finset.mem_erase.mp (Finset.mem_erase.mp hbd).2).1
    rw [m1_next_index hm1, hpB_eq] at hneN
    exact hneN he
  have hrh1 : wA = q + pA - pB :=
    (unit_common_nb_eq_or_rhombus hdqpB (by rw [dist_comm]; exact hdpBpA) hdq hdpAwA hq_ne_pA).resolve_left hwA_ne_pB
  have hdpRpB : dist pR pB = 1 := by
    rw [dist_comm]
    have h0 := C.edge_dist_one (intVert C rR 0)
    rwa [intVert_next] at h0
  have hq_ne_pR : q ≠ pR := fun he => by
    have hd1 : dist pR q = 1 := (ivQ_dists C rR 0).2
    rw [he, dist_self] at hd1; norm_num at hd1
  have hrh2 : wA = q + pR - pB :=
    (unit_common_nb_eq_or_rhombus hdqpB hdpRpB hdq hdp1 hq_ne_pR).resolve_left hwA_ne_pB
  have hpA_eq_pR : pA = pR := by
    have h1 : wA - q + pB = pA := by rw [hrh1]; abel
    have h2 : wA - q + pB = pR := by rw [hrh2]; abel
    exact h1.symm.trans h2
  have hpR_next : pR = C.poly.v (C.poly.next (deg3Idx C rR)) := by
    unfold pR ivP
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← intVert_next, intVert_zero]
  dsimp only [pA] at hpA_eq_pR
  rw [← hprevB, hpR_next] at hpA_eq_pR
  exact C.poly.prev_ne_next (deg3Idx C rR) (C.poly.v_inj hpA_eq_pR)

/-! ## Section 5: `winInv3V2_step_M1` (All 3 Inputs `.std`, `.m1`, `.m1In` + `em_out = 2` Tracking) -/

theorem winInv3V2_step_M1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = true)
    {F : JuncFrontier M} {pid_in pid_out em_in em_out : Nat} {is_first : Bool}
    (hfirst : is_first = (t == 0))
    (hem2_info : em_out = 2 → (poolGet pid_in).2 = true ∨ (t = 0 ∧ rule.la = 0 ∧ pid_out = 9))
    (hpo_tL : (poolGet pid_out).2 = false)
    (hle : juncPoolLeBool (poolGet pid_out).1
      (.m1 (poolStepM1Junc (poolGet pid_in).2 is_first em_in (poolGet pid_in).1)) = true)
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) (poolGet pid_in).2 F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F (poolGet pid_in).1)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F) :
    ∃ F' : M1OutFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 (.m1 F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1 F') (poolGet pid_out).1 ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.m1 F') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  let pNext := C.poly.v iNext
  have hl1 : intLen C r = 1 := (hg.hmatch t ht).2.2.2.2.1 hm1
  have hnt : ¬ isTriEdge M.X C iCur := (hg.hm1_nt t ht hm1).2.2
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : blockOf rule.la (t + 1) = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep_b : off (b + 1) = off b + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
    rwa [hl1] at this
  have hnext_r : cycNext (numIntervals_pos C) r = cycShift (numIntervals_pos C) r0 (t + 1) := by
    dsimp only [r]; rw [cycNext_eq_cycShift_one, cycShift_add]
  have hprev_r1 : cycPrev (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t + 1)) = r := by
    rw [← hnext_r, cycPrev_cycNext]
  have hnext_eq : C.poly.next iCur = iNext := by
    have h1 := intLen_eq_one_next_eq C r hl1; rwa [cycShift_add] at h1
  have hpN_eq : C.poly.v (C.poly.next iCur) = pNext := congrArg C.poly.v hnext_eq
  have hiB_eq : deg3Idx C (cycNext (numIntervals_pos C) r) = iNext := congrArg (deg3Idx C) hnext_r
  have hpB_eq : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) = pNext := congrArg C.poly.v hiB_eq
  have hprev_next : C.poly.prev iNext = iCur := by rw [← hnext_eq, C.poly.prev_next]
  have hsh_b1 : shiftVert C i₀ (off (b + 1)) = iNext := by
    rw [hstep_b, ← shiftVert_next, hsh_b, hnext_eq]
  have hwB_bd : m1ActualB C r ∈ bdIntNbs M.X C iNext := by
    rw [← hiB_eq]; exact (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1
  have hwB_nb_pNext : m1ActualB C r ∈ unitNbs M.X pNext :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_bd).2).2
  have hwB_ne_pPrev : m1ActualB C r ≠ C.poly.v (C.poly.prev iNext) :=
    (Finset.mem_erase.mp hwB_bd).1
  have hmono : ∀ {Fm' : M1OutFrontier M},
      SoundPoolM1OutV2 (m1ActualB C r) Fm'
        (poolStepM1Junc (poolGet pid_in).2 is_first em_in (poolGet pid_in).1) →
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1 Fm') (poolGet pid_out).1 := by
    intro Fm' hs
    cases hpo : (poolGet pid_out).1 with
    | std _ => rw [hpo] at hle; cases hle
    | m1 A =>
      rw [hpo] at hle
      change SoundPoolM1OutV2 (m1ActualB C (cycPrev (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t + 1)))) Fm' A
      rw [hprev_r1]
      exact SoundPoolM1OutV2.of_poolLeBool hle hs
  have hupgrade_win : ∀ {F2 : M1OutFrontier M} {P_m1 : List DP14},
      JuncCov C iNext false (.m1 F2) →
      WinInv C nodeGeom r0 rule (t + 1) (.m1 F2) →
      SoundPoolM1Out F2 P_m1 →
      SoundPoolM1OutV2 (m1ActualB C r) F2 P_m1 := by
    intro F2 P_m1 hc2 hi2 ⟨d, hd, hsd⟩
    have h7 := (hi2.hm1 F2 rfl).2.2.2.2.2.2
    refine ⟨d, hd, SoundM1Out.toV2 (fun x hx hne hdx => Or.inr ?_) hsd⟩
    have hpre := h7 (m1ActualB C r) (by rw [hc2.1.hpCur]; exact hwB_nb_pNext) hwB_ne_pPrev x hx hne hdx
    simpa using hpre
  have hwrap : ∀ (F2 : M1OutFrontier M),
      JuncCov C iNext false (.m1 F2) →
      SoundPoolM1OutV2 (m1ActualB C r) F2
        (poolStepM1Junc (poolGet pid_in).2 is_first em_in (poolGet pid_in).1) →
      WinInvV2 C nodeGeom r0 rule (t + 1) (.m1 F2) →
      (em_out = 2 → (t = 0 ∧ rule.la = 0 ∧ pid_out = 9) ∨ F2.qLeft = some (m1ActualA C r)) →
      ∃ F' : M1OutFrontier M,
        JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 (.m1 F') ∧
        SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1 F') (poolGet pid_out).1 ∧
        WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.m1 F') := by
    intro F2 hc2 hp2 hi2 hq2
    refine ⟨F2, by rw [hpo_tL]; exact hc2, hmono hp2,
      { hinv := hi2
        hs_of_ne1 := fun _ _ h => nomatch h
        hs_first := fun _ _ h => nomatch h
        hm1In_iff := Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun h => absurd rfl (h.2 F2))
        hs_shared := fun _ => trivial
        hm1_qLeft_em2 := fun Fm' hEq hem2 _ => by
          cases hEq
          rcases hq2 hem2 with ⟨rfl, hla0, hpid9⟩ | hqL
          · exact Or.inl ⟨rfl, hla0, hpid9⟩
          · exact Or.inr (by simpa using hqL) }⟩
  cases F with
  | std Fs =>
    have hem_iff : em_in = 2 ↔ ∃ Fmi, (JuncFrontier.std Fs : JuncFrontier M) = .m1In Fmi :=
      ⟨fun h2 => hinv.hm1In_iff.mpr ⟨h2, fun _ h => nomatch h⟩, fun ⟨_, h⟩ => nomatch h⟩
    obtain ⟨F2, hc2, hp2, hi2⟩ :=
      winInv_step_M1 hg hcf ht hm1 hfirst hem_iff hcov hP.toSoundJuncPool hinv.hinv.toWinInv_std
    refine hwrap F2 hc2 (hupgrade_win hc2 hi2 hp2) (WinInv.toV2 hi2) fun hem2 => ?_
    rcases hem2_info hem2 with htL_in | hfirst9
    · right
      obtain ⟨q0, hq0⟩ : ∃ q0, Fs.qCur = some q0 :=
        Option.isSome_iff_exists.mp (hcov.2.trans htL_in)
      obtain ⟨htri_prev, _⟩ := hcov.1.hq_tri q0 hq0
      obtain ⟨hb_pos, hbl0, hep0⟩ := (hinv.hinv.hstd Fs rfl).1 q0 hq0
      obtain ⟨_, htr_or_anc⟩ := leftEndpoint_q0_eq hep0
      obtain ⟨_, _, _, _, h2qL, h2qLn, _⟩ := hi2.hm1 F2 rfl
      cases hqF2 : F2.qLeft with
      | none =>
        exfalso
        have hb1_raw : blockOf rule.la (t + 1) = blockOf rule.la t + 1 := hb1_eq
        rcases h2qLn hqF2 with hle1 | ⟨hbl2, hna, hntL⟩
        · omega
        · have hidx : blockOf rule.la (t + 1) - 2 = b - 1 := by dsimp only [b]; omega
          have hblk_eq : blocks[blockOf rule.la (t + 1) - 2]'hbl2 = blocks[b - 1]'hbl0 := by
            congr 1
          rw [hblk_eq] at hna hntL
          rcases htr_or_anc with h1 | h1 <;> simp_all
      | some q =>
        have hb1_raw : blockOf rule.la (t + 1) = blockOf rule.la t + 1 := hb1_eq
        obtain ⟨_, hbl2, hep2⟩ := h2qL q hqF2
        obtain ⟨hq_eq, _⟩ := leftEndpoint_q0_eq hep2
        have he1 : blockOf rule.la (t + 1) - 2 = b - 1 := by dsimp only [b]; omega
        have he2 : blockOf rule.la (t + 1) - 1 = b := by dsimp only [b]; omega
        have hpos_m : off (b - 1) + 1 ≤ off b := by
          have h := ruleWindowGeom_block_len_pos hg hbl0
          dsimp only [off, b] at *
          rwa [show blockOf rule.la t - 1 + 1 = blockOf rule.la t by omega] at h
        have hprev_sh : shiftVert C i₀ (off b - 1) = C.poly.prev iCur := by
          have h1 := shiftVert_next C i₀ (off b - 1)
          rw [show off b - 1 + 1 = off b by omega, hsh_b] at h1
          rw [← h1, C.poly.prev_next]
        rw [he2, hsh_b, hprev_sh] at hq_eq
        rw [m1_actualA_eq_apex htri_prev]
        exact congrArg some hq_eq
    · exact Or.inl hfirst9
  | m1 Fm =>
    cases hpi : (poolGet pid_in).1 with
    | std _ => rw [hpi] at hP; exact False.elim hP
    | m1 P14 =>
      rw [hpi] at hP
      obtain ⟨ht_pos, hl1_prev, hnt_prev, _, _, _, _⟩ := hinv.hinv.hm1 Fm rfl
      have htL_f : (poolGet pid_in).2 = false := hcov.2
      have hcov_f : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm) :=
        ⟨hcov.1, rfl⟩
      have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) :=
        hinv.hinv.hch_disj (fun _ h => nomatch h)
      obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov_f hinv.hinv
      have hpN_fut : pNext ∈ futureSelSet C i₀ off blocks b :=
        (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
          by dsimp only [pNext]; rw [← hsh_b1, hstep_b]; exact RightEndpoint.p1 (by omega)⟩
      have hpN_fr := winInv_pNext_fresh hg hcf ht.le hb_lt hcovL hinvL.h2.hinv.hown
        (fun _ h => nomatch h)
        (fun Fm' hF => by
          cases hF; let hm := hinvL.h2.hinv.hm1 _ rfl; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
        (fun _ h => nomatch h)
      have hwA_fr := winInvV2_m1_wB_fresh hg hcf ht.le hcov.1 hinv.hinv
      have hrP_eq : cycPrev (numIntervals_pos C) r = cycShift (numIntervals_pos C) r0 (t - 1) := by
        dsimp only [r]
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [← cycShift_add, ← cycNext_eq_cycShift_one, cycPrev_cycNext]
      have hrNext_prev : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t - 1)) = r := by
        rw [← hrP_eq, cycNext_cycPrev]
      set wA := m1ActualB C (cycShift (numIntervals_pos C) r0 (t - 1))
      have hwA_bd : wA ∈ bdIntNbs M.X C iCur := by
        dsimp only [iCur]; rw [← hrNext_prev]
        exact (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1
      have hwA_ne_pP : wA ≠ C.poly.v (C.poly.prev iCur) := (Finset.mem_erase.mp hwA_bd).1
      have hwA_ne_pN : wA ≠ C.poly.v (C.poly.next iCur) :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hwA_bd).2).1
      have hwA_nb : wA ∈ unitNbs M.X (C.poly.v iCur) :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hwA_bd).2).2
      have hwA_X : wA ∈ M.X := (Finset.mem_filter.mp hwA_nb).1
      have hwA_np : wA ∉ Fm.proc := (hwA_fr wA (by rw [hcov.1.hpCur]; exact hwA_nb) hwA_ne_pP).1
      have hcard_bd : (bdIntNbs M.X C iCur).card = 1 := by
        rw [bdIntNbs_card C iCur, deg3Idx_deg C r]
      obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hcard_bd
      have hbd_eq : bdIntNbs M.X C iCur = {wA} := by
        have : wA = w0 := Finset.mem_singleton.mp (hw0_eq ▸ hwA_bd)
        rwa [← this] at hw0_eq
      have hnbs_iCur : unitNbs M.X (C.poly.v iCur) =
          {C.poly.v (C.poly.prev iCur), C.poly.v (C.poly.next iCur), wA} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hv
          by_cases h1 : v = C.poly.v (C.poly.prev iCur)
          · exact Or.inl h1
          · by_cases h2 : v = C.poly.v (C.poly.next iCur)
            · exact Or.inr (Or.inl h2)
            · have hmem : v ∈ bdIntNbs M.X C iCur :=
                Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hv⟩⟩
              exact Or.inr (Or.inr (Finset.mem_singleton.mp (hbd_eq ▸ hmem)))
        · rintro (rfl | rfl | rfl)
          · refine Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩
            rw [dist_comm]; have := C.edge_dist_one (C.poly.prev iCur); rwa [C.poly.next_prev] at this
          · exact Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one _⟩
          · exact hwA_nb
      have hP_wA : SoundPoolM1OutV2 wA Fm P14 := by
        change SoundPoolM1OutV2 (m1ActualB C (cycPrev (numIntervals_pos C) r)) Fm P14 at hP
        rwa [hrP_eq] at hP
      let Fmid : Frontier M :=
        { proc := Fm.proc
          hproc_sub := Fm.hproc_sub
          charged := insert wA (insOpt Fm.qLeft Fm.charged)
          hcharged_sub := Finset.insert_subset hwA_X
            (insOpt_subset Fm.hcharged_sub (fun q hq => (Fm.hq_sub q hq).1))
          pCur := Fm.pCur
          hp_mem := Fm.hp_mem
          hp_not_ch := by
            rw [Finset.mem_insert]; push Not
            exact ⟨fun h => hwA_np (h ▸ Fm.hp_mem),
              notMem_insOpt Fm.hp_not_ch (fun q hq => (Fm.hq_sub q hq).2.2)⟩
          qCur := none
          sCur := none
          hq_sub := fun _ h => by cases h
          hs_sub := fun _ h => by cases h
          hqs_ne := fun _ _ _ h => by cases h }
      have hpPrev_ins : C.poly.v (C.poly.prev iCur) ∈ insOpt Fm.qLeft Fm.charged :=
        mem_insOpt_of_mem hcov.1.hpPrev_ch
      have hcovMid : FrontierCov C Fmid iCur := by
        refine ⟨hcov.1.hpCur, Finset.mem_insert_of_mem hpPrev_ins,
          (fun _ h => by cases h), Finset.empty_subset _, ?_⟩
        intro x hx hne v hv
        refine Finset.mem_union_left _ ?_
        rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx hne hv) with hL | hR
        · rcases Finset.mem_insert.mp hL with rfl | hch
          · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [Fmid])
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hch)
        · rw [hcov.1.hpCur, hnbs_iCur] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hpPrev_ins)
          · have hEq : x = Fm.pCur := by
              rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx (Finset.mem_filter.mp hv).2
            exact absurd hEq hne
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hPmid : SoundPool13 Fmid (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P14) := by
        refine soundPool_paretoMap (leB := DP13.leBool)
          (SA := SoundM1OutV2 wA Fm) (SB := SoundDP13 Fmid)
          (fun _ _ hle hs => SoundDP13.mono_leBool hle hs)
          (fun d hd => ?_) hP_wA
        have h1 := hd.closeNonTri_chargeXp hwA_X hwA_np
        intro s hgt
        obtain ⟨T, pre', a1, a2, a3, a4, a5, a6, a7, a8, _, asc⟩ := h1 s hgt
        exact ⟨T, pre', a1, a2, a3, a4, a5, a6, a7, a8, (fun _ h => by cases h), asc⟩
      have hpB_nch_mid : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ Fmid.charged := by
        change C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ insert wA (insOpt Fm.qLeft Fm.charged)
        rw [hpB_eq, Finset.mem_insert]; push Not
        exact ⟨fun h => hwA_ne_pN (h.symm.trans hpN_eq.symm),
          notMem_insOpt (Finset.disjoint_right.mp hch_d hpN_fut)
            (fun q hq => by rw [← hpN_eq]; exact (hpN_fr.2.1 _ rfl q hq).1)⟩
      have hpA_cov_mid : unitNbs M.X Fmid.pCur ⊆
          insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (Fmid.charged ∪ Fmid.deferred) := by
        intro v hv
        rw [show Fmid.pCur = C.poly.v iCur from hcov.1.hpCur, hnbs_iCur] at hv
        rw [hpB_eq, ← hpN_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem hpPrev_ins))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      let Sw : Finset Plane := unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩ Fmid.charged
      have hSw_ch : ∀ w ∈ Sw,
          w ∉ insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) Fmid.proc ∧ w ∈ Fmid.charged := by
        intro w hw
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
        refine ⟨?_, hch⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
          fun hmem => ?_⟩
        have hEq : w = Fmid.pCur := by
          change w = Fm.pCur; rw [hcov.1.hpCur]
          exact hpN_fr.2.2 w hmem (by rw [hpN_eq, ← hpB_eq, dist_comm]; exact (Finset.mem_filter.mp hnb).2)
        exact Fmid.hp_not_ch (hEq ▸ hch)
      have hpB_ext : unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩ (Fmid.charged \ Sw) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
      obtain ⟨F1, h1p, h1ch, h1pc, h1qL, h1pre, hmcov1, hP1⟩ :=
        outer_stepM1_fromFrontier_wB_cov C r hl1 hnt hcovMid hPmid false rfl
          (by rw [hpB_eq, ← hpN_eq]; exact hpN_fr.1)
          hpB_nch_mid
          (fun x hx hd => by change x = Fm.pCur; rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx (by rwa [hpN_eq, ← hpB_eq]))
          Sw Finset.inter_subset_left hSw_ch hpB_ext (fun _ h => by cases h) hpA_cov_mid
      have hown1 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F1.proc := by
        rw [hb1_eq, h1p, hpB_eq]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_old
        · left; exact congrArg C.poly.v hsh_b1.symm
        · rcases hinv.hinv.hown x hx_old with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
          · right; refine ⟨b, by omega, hb_lt, .p1, ?_⟩
            change LeftEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .p1 (C.poly.v (shiftVert C i₀ (off b)))
            rw [← show off (b + 1) - 1 = off b by omega]; exact LeftEndpoint.p1 (by omega)
          · right; exact ⟨i0, by omega, hbl0, kL0, hx0⟩
      have h1qLn : F1.qLeft = none →
          blockOf rule.la (t + 1) ≤ 1 ∨
          ∃ hbl : blockOf rule.la (t + 1) - 2 < blocks.length,
            (blocks[blockOf rule.la (t + 1) - 2]'hbl).isAnc = false ∧
            (blocks[blockOf rule.la (t + 1) - 2]'hbl).tL = false := by
        intro _; right
        have hbm_lt : blockOf rule.la (t + 1) - 2 < blocks.length := by omega
        have hbm_eq : blockOf rule.la (t - 1) = blockOf rule.la (t + 1) - 2 := by
          by_cases h1 : rule.la = 1 <;> simp [blockOf, h1]; omega
        have hget_m := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes (t := t - 1) (by omega)
        simp only [hbm_eq] at hget_m
        refine ⟨hbm_lt, by rw [hget_m]; exact (hg.hmatch (t - 1) (by omega)).1, ?_⟩
        by_contra htLT
        have htr_in := ruleWindowGeom_tri_of_tL hg hbm_lt (Or.inl (Bool.eq_true_of_not_eq_false htLT))
        dsimp only at htr_in
        have hidx : blockOf rule.la (t + 1) - 2 + 1 = b := by
          by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
        rw [hidx, hsh_b] at htr_in
        have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
          have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1_prev
          rw [cycShift_add, show t - 1 + 1 = t by omega] at h1
          change C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) = iCur at h1
          rw [← h1, C.poly.prev_next]
        rw [hprev_eq] at htr_in; exact hnt_prev htr_in
      have hmcov1' : M1OutCov C F1 iNext := by rwa [← hiB_eq]
      have hcov1_j : JuncCov C iNext false (.m1 F1) := ⟨hmcov1', rfl⟩
      have hpP1_not_fut : C.poly.v (C.poly.prev iNext) ∉ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)) :=
        winInv_pPrev_notMem_futureSel hg hcf (by omega)
      have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)),
          ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v = F1.pCur ∨ F1.qLeft = some v ∨ v ∈ unitNbs M.X F1.pCur := by
        intro v hv x hx hne hdx
        exact Or.inr (Or.inr (winInv_proc_no_future_adj hg hcf (by omega) hcov1_j hown1
          (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun Fm' hF => by cases hF; exact ⟨Nat.succ_pos t, by simpa using hl1, by simpa using hnt,
            (fun _ hq => by rw [h1qL] at hq; cases hq), h1qLn⟩)
          (fun _ h => nomatch h) hv hx (by rwa [← hmcov1'.hpCur]) hdx))
      obtain ⟨h2p, h2pc, h2qL, h2pre, hdisj2, hmcov2, hP2⟩ :=
        m1OutCov_erase_futureSel C hmcov1' hP1 (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1))) hpP1_not_fut hno_nb1
      let F2 := eraseChargedM1Out F1 (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)))
      have hP2' : SoundPoolM1Out F2 (poolStepM1Junc (poolGet pid_in).2 is_first em_in (poolGet pid_in).1) := by
        rw [hpi]; exact hP2
      have hwin2 : WinInv C nodeGeom r0 rule (t + 1) (.m1 F2) :=
        { hown := by change OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F2.proc; rwa [h2p]
          hch_disj := fun _ => hdisj2
          hstd := fun _ h => nomatch h
          hm1 := fun Fm' hEq => by
            cases hEq
            refine ⟨Nat.succ_pos t, by simpa using hl1, by simpa using hnt,
              fun w hw => by rw [h2p, h1p]; exact (hSw_ch w (h1pre ▸ h2pre ▸ hw)).1,
              (fun _ hq => by rw [h2qL, h1qL] at hq; cases hq),
              fun hqn => h1qLn (h2qL.symm.trans hqn),
              fun w hw hne_pP x hx hne hdx => ?_⟩
            rw [h2pre, h1pre]
            rw [h2p, h1p] at hx
            have hx_old : x ∈ Fm.proc := (Finset.mem_insert.mp hx).resolve_left (by rwa [← h1pc, ← h2pc])
            have hw_not_pCur : w ≠ Fm.pCur := by
              rw [hcov.1.hpCur]; change w ≠ C.poly.v iCur; rwa [← hprev_next]
            have hw_not_nb_pCur : w ∉ unitNbs M.X Fm.pCur := fun hnb => by
              have hd1 : dist (C.poly.v iCur) w = 1 := by rw [← hcov.1.hpCur]; exact (Finset.mem_filter.mp hnb).2
              exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
                ⟨w, (Finset.mem_filter.mp hw).1, hd1,
                  by
                    have hdw2 := (Finset.mem_filter.mp hw).2
                    rw [h2pc, h1pc, hpB_eq] at hdw2
                    rwa [hnext_eq]⟩)
            have hx_ne_pCur : x ≠ Fm.pCur := fun h => hw_not_nb_pCur
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [← h]⟩)
            rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx_old hx_ne_pCur
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hdx⟩)) with hL | hR
            · rcases Finset.mem_insert.mp hL with rfl | hins
              · exact absurd rfl hw_not_pCur
              · refine Finset.mem_inter.mpr ⟨by rwa [← h1pc, ← h2pc], ?_⟩
                exact Finset.mem_insert_of_mem hins
            · exact absurd hR hw_not_nb_pCur
          hm1In := fun _ h => nomatch h }
      refine hwrap F2 ⟨hmcov2, rfl⟩ (hupgrade_win ⟨hmcov2, rfl⟩ hwin2 hP2') (WinInv.toV2 hwin2) fun hem2 => ?_
      exfalso
      rcases hem2_info hem2 with htL_t | ⟨rfl, _, _⟩
      · rw [htL_f] at htL_t; cases htL_t
      · omega
  | m1In Fmi =>
    cases hpi : (poolGet pid_in).1 with
    | m1 _ => rw [hpi] at hP; exact False.elim hP
    | std P13 =>
      rw [hpi] at hP
      have hem2_eq : em_in = 2 := (hinv.hm1In_iff.mp ⟨Fmi, rfl⟩).1
      have htL_true : (poolGet pid_in).2 = true := hcov.2
      obtain ⟨_, hpN_not_ch, hb_pos, hbl, hep⟩ := hinv.hinv.hm1In Fmi rfl
      let Fmi_full : M1InFrontier M :=
        { Fmi with
          charged := M.X \ {Fmi.pCur, Fmi.qSel}
          hcharged_sub := Finset.sdiff_subset
          hp_not_ch := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
          hq_not_ch := fun h => (Finset.mem_sdiff.mp h).2 (by simp) }
      have hFmi_full_cov : M1InCov C Fmi_full iCur :=
        { hpCur := hcov.1.hpCur
          hpPrev_ch := Finset.mem_sdiff.mpr ⟨C.mem_X _, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have hd := C.edge_dist_one (C.poly.prev iCur)
              rw [C.poly.next_prev, ← hcov.1.hpCur, ← h, dist_self] at hd; norm_num at hd
            · have hd := (qInt_dists (by have := C.edge_dist_one (C.poly.prev iCur); rwa [C.poly.next_prev] at this)).1
              rw [← hcov.1.hq_tri.2, ← h, dist_self] at hd; norm_num at hd⟩
          hq_tri := hcov.1.hq_tri
          hcov_inner := fun _ _ _ v hv => by
            have hvX := (Finset.mem_filter.mp hv).1
            by_cases h1 : v = Fmi.pCur
            · exact Finset.mem_union_left _ (by simp [Fmi_full, h1])
            · by_cases h2 : v = Fmi.qSel
              · exact Finset.mem_union_left _ (by simp [Fmi_full, h2])
              · refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
                exact Finset.mem_sdiff.mpr ⟨hvX, by simp [h1, h2]⟩ }
      have hcov_full_j : JuncCov C iCur true (.m1In Fmi_full) := ⟨hFmi_full_cov, rfl⟩
      have hpN_fr := winInv_pNext_fresh hg hcf ht.le hb_lt hcov_full_j hinv.hinv.hown
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun _ hF => by cases hF; exact ⟨ht, hm1⟩)
      let Sw : Finset Plane := unitNbs M.X pNext ∩ Fmi.charged
      have hSw_ch : ∀ w ∈ Sw, w ∉ insert pNext Fmi.proc ∧ w ∈ Fmi.charged := fun w hw => by
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
        refine ⟨?_, hch⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
          fun hmem => Fmi.hp_not_ch ?_⟩
        have hEq := hpN_fr.2.2 w hmem (by rw [hpN_eq, dist_comm]; exact (Finset.mem_filter.mp hnb).2)
        rwa [hcov.1.hpCur, ← hEq]
      have hpB_ext : unitNbs M.X pNext ∩ (Fmi.charged \ Sw) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
      have hq_dist_pB : dist pNext Fmi.qSel ≠ 1 := by
        intro hd1
        have hdpL : dist (C.poly.v (C.poly.prev iCur)) (C.poly.v iCur) = 1 := by
          have := C.edge_dist_one (C.poly.prev iCur); rwa [C.poly.next_prev] at this
        have hq_dA : dist (C.poly.v iCur) Fmi.qSel = 1 := by rw [hcov.1.hq_tri.2]; exact (qInt_dists hdpL).2
        exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
          ⟨Fmi.qSel, Fmi.hproc_sub Fmi.hq_mem, hq_dA, by rwa [hnext_eq]⟩)
      have hnbs_pA : unitNbs M.X Fmi.pCur = {C.poly.v (C.poly.prev iCur), pNext, Fmi.qSel} := by
        dsimp only [pNext]; rw [hcov.1.hpCur, hcov.1.hq_tri.2, ← hnext_eq]
        exact (deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) hcov.1.hq_tri.1).2.2.2.2
      let F1 : M1OutFrontier M :=
        { proc := insert pNext Fmi.proc
          hproc_sub := Finset.insert_subset (C.mem_X iNext) Fmi.hproc_sub
          charged := insert Fmi.pCur (Fmi.charged \ Sw)
          hcharged_sub := Finset.insert_subset (Fmi.hproc_sub Fmi.hp_mem) (Finset.sdiff_subset.trans Fmi.hcharged_sub)
          pCur := pNext
          hp_mem := Finset.mem_insert_self pNext Fmi.proc
          hp_not_ch := by
            rw [Finset.mem_insert]; push Not
            exact ⟨fun h => hpN_fr.1 (by rw [hpN_eq]; change pNext ∈ Fmi.proc; rw [h]; exact Fmi.hp_mem),
              fun h => hpN_not_ch (by rw [hpN_eq]; exact (Finset.mem_sdiff.mp h).1)⟩
          qLeft := some Fmi.qSel
          hq_sub := fun q hq => by
            cases hq
            refine ⟨Fmi.hproc_sub Fmi.hq_mem, ?_,
              fun h => hpN_fr.1 (by rw [hpN_eq]; change pNext ∈ Fmi.proc; rw [← h]; exact Fmi.hq_mem)⟩
            rw [Finset.mem_insert]; push Not
            exact ⟨Fmi.hqp_ne, fun h => Fmi.hq_not_ch (Finset.mem_sdiff.mp h).1⟩
          preSet := Sw }
      have hmcov1 : M1OutCov C F1 iNext := by
        refine ⟨rfl, ?_, ?_⟩
        · rw [hprev_next, ← hcov.1.hpCur]; exact Finset.mem_insert_self _ _
        · intro x hx hne v hv
          have hx_old : x ∈ Fmi.proc := (Finset.mem_insert.mp hx).resolve_left hne
          by_cases hvw : v ∈ Sw
          · exact Finset.mem_union_right _ (Finset.inter_subset_left hvw)
          · by_cases hxp : x = Fmi.pCur
            · subst hxp
              rw [hnbs_pA] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                  (mem_insOpt.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcov.1.hpPrev_ch, hvw⟩)))))
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt.mpr (Or.inl rfl)))
            · rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx_old hxp hv) with hLR | hwB_eq
              · rcases Finset.mem_union.mp hLR with hL | hR
                · simp only [Finset.mem_insert] at hL
                  rcases hL with rfl | rfl | hc
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                      (mem_insOpt.mpr (Or.inr (Finset.mem_insert_self _ _))))
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt.mpr (Or.inl rfl)))
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                      (mem_insOpt.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hc, hvw⟩)))))
                · rw [hnbs_pA] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
                  rcases hR with rfl | rfl | rfl
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                      (mem_insOpt.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcov.1.hpPrev_ch, hvw⟩)))))
                  · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt.mpr (Or.inl rfl)))
              · rw [Finset.mem_singleton] at hwB_eq; subst hwB_eq
                exact Finset.mem_union_right _ hwB_nb_pNext
      have hown1 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F1.proc := by
        rw [hb1_eq]; intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_old
        · left; exact congrArg C.poly.v hsh_b1.symm
        · rcases hinv.hinv.hown x hx_old with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
          · right; refine ⟨b, by omega, hb_lt, .p1, ?_⟩
            change LeftEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .p1 (C.poly.v (shiftVert C i₀ (off b)))
            rw [← show off (b + 1) - 1 = off b by omega]; exact LeftEndpoint.p1 (by omega)
          · right; exact ⟨i0, by omega, hbl0, kL0, hx0⟩
      have hwB_not_F1proc : m1ActualB C r ∉ F1.proc :=
        ownedBefore_m1_nb_notMem_proc hg hcf (t := t + 1) (by omega) (Nat.succ_pos t)
          (by simpa using hl1) (by simpa using hnt) hown1 hwB_nb_pNext hwB_ne_pPrev
      have hwB_not_Fmiproc : m1ActualB C r ∉ Fmi.proc := fun h =>
        hwB_not_F1proc (Finset.mem_insert_of_mem h)
      have hwB_X : m1ActualB C r ∈ M.X := (Finset.mem_filter.mp hwB_nb_pNext).1
      have hwB_ne_q : m1ActualB C r ≠ Fmi.qSel := fun h => hwB_not_Fmiproc (h ▸ Fmi.hq_mem)
      have hP1_v2 : SoundPoolM1OutV2 (m1ActualB C r) F1 (poolStepM1 true true P13) :=
        soundPool_paretoMap (leB := DP14.leBool)
          (SA := SoundM1InV2 (m1ActualB C r) Fmi)
          (SB := SoundM1OutV2 (m1ActualB C r) F1)
          (fun _ _ hle hs => SoundM1OutV2.mono (DP14.le_of_leBool hle) hs)
          (fun d hd => SoundM1OutV2.stepFromM1In_wB hwB_X hwB_not_Fmiproc hwB_ne_q
            pNext (C.mem_X iNext)
            (by rw [← hpN_eq]; exact hpN_fr.1)
            (by rw [← hpN_eq]; exact hpN_not_ch)
            (fun x hx hd1 => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx (by rwa [hpN_eq]))
            hwB_nb_pNext Sw rfl hSw_ch hpB_ext hq_dist_pB hd) hP
      have hP1'_v2 : SoundPoolM1OutV2 (m1ActualB C r) F1
          (poolStepM1Junc (poolGet pid_in).2 is_first em_in (.std P13)) := by
        unfold poolStepM1Junc; simp [htL_true, hem2_eq]; exact hP1_v2
      have h1qL_ep : ∀ q, F1.qLeft = some q →
          1 < blockOf rule.la (t + 1) ∧
          ∃ hbl2 : blockOf rule.la (t + 1) - 2 < blocks.length,
            LeftEndpoint C i₀ (off (blockOf rule.la (t + 1) - 2)) (off (blockOf rule.la (t + 1) - 1))
              (blocks[blockOf rule.la (t + 1) - 2]'hbl2) .q0 q := by
        intro q hq; simp only [F1, Option.some.injEq] at hq; subst hq
        refine ⟨by omega, by omega, ?_⟩
        have e1 : blockOf rule.la (t + 1) - 2 = b - 1 := by omega
        have e2 : blockOf rule.la (t + 1) - 1 = b := by omega
        simpa [e1, e2, b, blocks, i₀, off] using hep
      have hcov1_j : JuncCov C iNext false (.m1 F1) := ⟨hmcov1, rfl⟩
      have hpP1_not_fut : C.poly.v (C.poly.prev iNext) ∉ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)) :=
        winInv_pPrev_notMem_futureSel hg hcf (by omega)
      have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)),
          ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v = F1.pCur ∨ F1.qLeft = some v ∨ v ∈ unitNbs M.X F1.pCur := by
        intro v hv x hx hne hdx
        exact Or.inr (Or.inr (winInv_proc_no_future_adj hg hcf (by omega) hcov1_j hown1
          (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun Fm' hF => by cases hF; exact ⟨Nat.succ_pos t, by simpa using hl1, by simpa using hnt,
            h1qL_ep, (fun hqn => by cases hqn)⟩)
          (fun _ h => nomatch h) hv hx (by change x ≠ pNext; exact hne) hdx))
      let futSet := futureSelSet C i₀ off blocks (blockOf rule.la (t + 1))
      obtain ⟨h2p, h2pc, h2qL, h2pre, hdisj2, hmcov2, _⟩ :=
        m1OutCov_erase_futureSel C hmcov1 hP1'_v2.toSoundPoolM1Out futSet hpP1_not_fut hno_nb1
      let F2 := eraseChargedM1Out F1 futSet
      have hP2_v2 : SoundPoolM1OutV2 (m1ActualB C r) F2
          (poolStepM1Junc (poolGet pid_in).2 is_first em_in (poolGet pid_in).1) := by
        rw [hpi]; exact soundPoolM1OutV2_preSwap futSet hP1'_v2
      have hwin2_v2 : WinInvV2 C nodeGeom r0 rule (t + 1) (.m1 F2) :=
        { hown := by change OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F2.proc; rwa [h2p]
          hch_disj := fun _ => hdisj2
          hstd := fun _ h => nomatch h
          hm1 := fun Fm' hEq => by
            cases hEq
            refine ⟨Nat.succ_pos t, by simpa using hl1, by simpa using hnt,
              fun w hw => by rw [h2p]; exact (hSw_ch w hw).1,
              fun q hq => h1qL_ep q (h2qL.symm.trans hq),
              (fun hqn => by rw [h2qL] at hqn; cases hqn),
              fun w hw hne_pP x hx hne hdx => ?_⟩
            rw [h2p] at hx
            have hx_old : x ∈ Fmi.proc := (Finset.mem_insert.mp hx).resolve_left hne
            have hw_not_pCur : w ≠ Fmi.pCur := by
              rw [hcov.1.hpCur]; change w ≠ C.poly.v iCur; rwa [← hprev_next]
            have hw_not_nb_pCur : w ∉ unitNbs M.X Fmi.pCur := fun hnb => by
              have hd1 : dist (C.poly.v iCur) w = 1 := by rw [← hcov.1.hpCur]; exact (Finset.mem_filter.mp hnb).2
              exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
                ⟨w, (Finset.mem_filter.mp hw).1, hd1, by rw [hnext_eq]; exact (Finset.mem_filter.mp hw).2⟩)
            have hx_ne_pCur : x ≠ Fmi.pCur := fun h => hw_not_nb_pCur
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [← h]⟩)
            have hw_ne_qSel : w ≠ Fmi.qSel := fun h =>
              hq_dist_pB (by rw [← h]; exact (Finset.mem_filter.mp hw).2)
            rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx_old hx_ne_pCur
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hdx⟩)) with hLR | hwB_eq
            · rcases Finset.mem_union.mp hLR with hL | hR
              · simp only [Finset.mem_insert] at hL
                rcases hL with rfl | rfl | hc
                · exact absurd rfl hw_not_pCur
                · exact absurd rfl hw_ne_qSel
                · exact Or.inr (Finset.mem_inter.mpr ⟨hw, hc⟩)
              · exact absurd hR hw_not_nb_pCur
            · exact Or.inl (by simpa using Finset.mem_singleton.mp hwB_eq)
          hm1In := fun _ h => nomatch h }
      refine hwrap F2 ⟨hmcov2, rfl⟩ hP2_v2 hwin2_v2 fun _ => Or.inr ?_
      rw [h2qL]
      change some Fmi.qSel = some (m1ActualA C r)
      rw [m1_actualA_eq_apex hcov.1.hq_tri.1, hcov.1.hq_tri.2]; rfl

/-! ## Section 6: Exact M1-Entry Special Cases (`triD1` & `m5e`/`mnte` `D = 3`) -/

/-- Exact M1-entry `triD1` step matching `CertRule.poolStepTriD1JuncExact` (`ext_next = 0`,
`poolStepPlain13 0 true false false (poolCloseM1NonTri P14)`), avoiding the extra `chargeXp 1`
used in `OuterWindowTrans.poolStepTriD1`. -/
theorem winInv3_step_triD1_fromM1_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1)
    (htri : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {Fm : M1OutFrontier M} {P14 : List DP14} {pid_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P14)
    (hinv : WinInvV2 C nodeGeom r0 rule t (.m1 Fm)) :
    ∃ F' : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.std F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F')
        (.std (DPEval.poolStepPlain13 0 true false false (poolCloseM1NonTri P14))) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 0 (t + 1) (.std F') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  let pNext := C.poly.v iNext
  let qNext := qInt (C.poly.v iCur) pNext
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv
  obtain ⟨ht_pos, hl1_prev, hnt_prev, _, hqL_ep, hqLn_ep, _⟩ := hinv.hm1 Fm rfl
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : blockOf rule.la (t + 1) = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep_b : off (b + 1) = off b + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
    rwa [hl1] at this
  have hnext_eq : C.poly.next iCur = iNext := by
    have h1 := intLen_eq_one_next_eq C r hl1; rwa [cycShift_add] at h1
  have hpN_eq : C.poly.v (C.poly.next iCur) = pNext := congrArg C.poly.v hnext_eq
  have hqN_eq : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) = qNext := by
    dsimp only [qNext]; rw [hpN_eq]
  have hsh_b1 : shiftVert C i₀ (off (b + 1)) = iNext := by
    rw [hstep_b, ← shiftVert_next, hsh_b, hnext_eq]
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hpN_fut : pNext ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pNext]; rw [← hsh_b1, hstep_b]; exact RightEndpoint.p1 (by omega)⟩
  have hqN_fut : qNext ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨by rw [← hqN_eq]; exact htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qNext, pNext]; rw [← hsh_b1, hstep_b, ← hsh_b]
         exact RightEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) :=
    hinv.hch_disj (fun _ h => nomatch h)
  have hpN_fr := winInv_pNext_fresh hg hcf ht.le hb_lt hcovL hinvL.h2.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨ht_pos, hl1_prev, hnt_prev, hqL_ep⟩)
    (fun _ h => nomatch h)
  have hqN_fr := winInv_qNext_fresh hg hcf ht.le hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcovL
    hinvL.h2.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨ht_pos, hl1_prev, hnt_prev, hqL_ep, hqLn_ep⟩)
    (fun _ h => nomatch h)
  have hpN_not_ch : pNext ∉ insOpt Fm.qLeft Fm.charged :=
    notMem_insOpt (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => by rw [← hpN_eq]; exact (hpN_fr.2.1 _ rfl q hq).1)
  have hqN_not_ch : qNext ∉ insOpt Fm.qLeft Fm.charged :=
    notMem_insOpt (Finset.disjoint_right.mp hch_d hqN_fut)
      (fun q hq => by rw [← hqN_eq]; exact hqN_fr.2.1 _ rfl q hq)
  have hqN_only : ∀ x ∈ Fm.proc, dist x qNext = 1 → x = Fm.pCur ∨ Fm.qLeft = some x := by
    intro x hx hd
    rw [← hqN_eq] at hd
    rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
    · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
    · cases hEq; exact Or.inr hqL
  have hP_paid : SoundPool13 (closeM1PaidFrontier Fm qNext) (poolCloseM1NonTri P14) :=
    closeM1_paid_pool qNext (by rw [← hqN_eq]; exact hqN_fr.1) hqN_only hP
  -- Notice `qLeft` is never in `unitNbs pNext`, so `Sw = unitNbs pNext ∩ Fm.charged`!
  let Sw : Finset Plane := unitNbs M.X pNext ∩ insOpt Fm.qLeft Fm.charged
  have hSw_sub_ch : Sw ⊆ Fm.charged := by
    intro v hv
    obtain ⟨hnb, hins⟩ := Finset.mem_inter.mp hv
    rcases mem_insOpt.mp hins with hq | hc
    · exfalso
      have hd1 := (Finset.mem_filter.mp hnb).2
      rw [← hpN_eq, dist_comm] at hd1
      exact (hpN_fr.2.1 _ rfl v hq).2 hd1
    · exact hc
  have hSw_disj_fut : Disjoint Sw (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1))) :=
    Disjoint.mono hSw_sub_ch (futureSelSet_anti C i₀ off blocks (by omega)) hch_d
  have hpN_ext : (unitNbs M.X pNext ∩ ((closeM1PaidFrontier Fm qNext).charged \ Sw)).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
  have htri_out := deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htri
  have hqN_ne_pN : qNext ≠ pNext := by rw [← hqN_eq, ← hpN_eq]; exact htri_out.2.2.1
  have hnbs_pB : unitNbs M.X Fm.pCur = {C.poly.v (C.poly.prev iCur), pNext, qNext} := by
    rw [hcov.1.hpCur, ← hpN_eq, ← hqN_eq]; exact htri_out.2.2.2.2
  have hpPrev_not_Sw : C.poly.v (C.poly.prev iCur) ∉ Sw := fun h =>
    dist_prev_next_ne_one C iCur
      (by rw [hnext_eq, dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
  let F1 : Frontier M :=
    { proc := insert pNext Fm.proc
      hproc_sub := Finset.insert_subset (C.mem_X iNext) Fm.hproc_sub
      charged := insert Fm.pCur (insOpt Fm.qLeft Fm.charged \ Sw)
      hcharged_sub := Finset.insert_subset (Fm.hproc_sub Fm.hp_mem)
        (Finset.sdiff_subset.trans (insOpt_subset Fm.hcharged_sub (fun u hu => (Fm.hq_sub u hu).1)))
      pCur := pNext
      hp_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpN_fr.1 (by rw [hpN_eq]; change pNext ∈ Fm.proc; rw [h]; exact Fm.hp_mem),
          fun h => hpN_not_ch (Finset.mem_sdiff.mp h).1⟩
      qCur := some qNext
      sCur := none
      hq_sub := fun u hu => by
        cases hu
        refine ⟨by rw [← hqN_eq]; exact htri,
          by rw [Finset.mem_insert]; push Not; exact ⟨hqN_ne_pN, by rw [← hqN_eq]; exact hqN_fr.1⟩, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hqN_fr.1 (by rw [hqN_eq]; change qNext ∈ Fm.proc; rw [h]; exact Fm.hp_mem),
          fun h => hqN_not_ch (Finset.mem_sdiff.mp h).1⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h
      preSet := Sw }
  have hP1 : SoundPool13 F1 (DPEval.poolStepPlain13 0 true false false (poolCloseM1NonTri P14)) := by
    refine SoundPool13.paretoMap_from13 (F₁ := closeM1PaidFrontier Fm qNext)
      (P := poolCloseM1NonTri P14) (f := fun d => d.stepPlain 0 true false false) ?_ hP_paid
    intro d hd
    have hs := stepPlain_paid_apex (F := closeM1PaidFrontier Fm qNext) rfl pNext (C.mem_X iNext)
      (by rw [← hpN_eq]; exact hpN_fr.1)
      hpN_not_ch
      (fun x hx hd1 => by change x = Fm.pCur; rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx (by rwa [hpN_eq]))
      Sw Finset.inter_subset_right 0 hpN_ext
      (some qNext) true false false rfl rfl (fun h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun u hu => by
        cases hu
        refine ⟨by rw [← hqN_eq]; exact htri, ?_, ?_,
          fun _ => ⟨hqN_not_ch, (fun _ h => by cases h), fun _ _ _ => Or.inr (Finset.mem_singleton_self _)⟩⟩
        · simp only [closeM1PaidFrontier, OuterMntiExec.m1BaseFrontier, Finset.mem_insert, not_or]
          exact ⟨hqN_ne_pN, by rw [← hqN_eq]; exact hqN_fr.1⟩
        · exact fun h => hqN_fr.1 (by rw [hqN_eq]; change qNext ∈ Fm.proc; rw [h]; exact Fm.hp_mem)) hd
    simpa [closeM1PaidFrontier, OuterMntiExec.m1BaseFrontier, F1] using hs
  have hown1 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F1.proc := by
    rw [hb1_eq]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_old
    · left; exact congrArg C.poly.v hsh_b1.symm
    · rcases hinv.hown x hx_old with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
      · right; refine ⟨b, by omega, hb_lt, .p1, ?_⟩
        change LeftEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .p1 (C.poly.v (shiftVert C i₀ (off b)))
        rw [← show off (b + 1) - 1 = off b by omega]; exact LeftEndpoint.p1 (by omega)
      · right; exact ⟨i0, by omega, hbl0, kL0, hx0⟩
  have hFcov1 : FrontierCov C F1 iNext := by
    refine ⟨rfl, ?_, ?_, Finset.inter_subset_left, ?_⟩
    · rw [← hnext_eq, C.poly.prev_next, ← hcov.1.hpCur]; exact Finset.mem_insert_self _ _
    · intro q hq; cases hq; rw [← hnext_eq, C.poly.prev_next]; exact ⟨htri, hqN_eq.symm⟩
    · intro x hx hne v hv
      have hx_old : x ∈ Fm.proc := (Finset.mem_insert.mp hx).resolve_left hne
      by_cases hxp : x = Fm.pCur
      · subst hxp
        refine Finset.mem_union_left _ ?_
        rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨mem_insOpt_of_mem hcov.1.hpPrev_ch, hpPrev_not_Sw⟩))
        · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [F1])
        · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [F1])
      · rcases Finset.mem_union.mp (hcov.1.hcov_inner x hx_old hxp hv) with hL | hR
        · rcases Finset.mem_insert.mp hL with rfl | hins
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · by_cases hvSw : v ∈ Sw
            · exact Finset.mem_union_right _ hvSw
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hins, hvSw⟩)))
        · refine Finset.mem_union_left _ ?_
          rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨mem_insOpt_of_mem hcov.1.hpPrev_ch, hpPrev_not_Sw⟩))
          · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [F1])
          · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [F1])
  have hpre_sub1 : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro v hv
    obtain ⟨hnb, hins⟩ := Finset.mem_inter.mp hv
    have hvc : v ∈ Fm.charged := hSw_sub_ch hv
    refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
    rw [Finset.mem_union]; push Not
    refine ⟨?_, ?_⟩
    · simp only [F1, Finset.mem_insert, Finset.mem_sdiff, not_or]
      exact ⟨fun h => Fm.hp_not_ch (h ▸ hvc), fun h => h.2 hv⟩
    · unfold Frontier.deferred; simp only [F1, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hch_d hvc (h ▸ hqN_fut),
        fun h => Finset.disjoint_left.mp hch_d hvc (h ▸ hpN_fut)⟩
  obtain ⟨F', hs', hc', hp', hi'⟩ :=
    winInv_finish_nonM1_std_sCur hg hcf ht hnm1 htL.symm hown1 hFcov1 rfl
      (fun _ h => by cases h) hpre_sub1 hSw_disj_fut hP1
  exact ⟨F', hc', hp', winInv3V2_of_std_sNone (by decide) hs' hi'⟩

/-- Unified `WinInv3V2` `triD1` step (`cid = 0`) matching `CertRule.poolStepTriD1JuncExact`
across all junction inputs. -/
theorem winInv3V2_step_triD1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1)
    (htri : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {F : JuncFrontier M} {pid_in pid_out em_in : Nat} {is_first : Bool}
    (hfirst : is_first = (t == 0))
    (hpo_tL : (poolGet pid_out).2 = true)
    (hle : juncPoolLeBool (poolGet pid_out).1
      (.std (poolStepTriD1JuncExact (poolGet pid_in).2 is_first em_in (poolGet pid_in).1)) = true)
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) (poolGet pid_in).2 F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F (poolGet pid_in).1)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F) :
    ∃ F' : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 (.std F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F') (poolGet pid_out).1 ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 0 (t + 1) (.std F') := by
  have hmono : ∀ {F' : Frontier M},
      SoundPool13 F' (poolStepTriD1JuncExact (poolGet pid_in).2 is_first em_in (poolGet pid_in).1) →
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F') (poolGet pid_out).1 := by
    intro F' hs
    cases hpo : (poolGet pid_out).1 with
    | m1 _ => rw [hpo] at hle; cases hle
    | std A =>
      rw [hpo] at hle
      exact SoundPool13.of_poolLeBool hle hs
  cases F with
  | m1In Fmi =>
    obtain ⟨⟨ht', hm1'⟩, _⟩ := hinv.hinv.hm1In Fmi rfl
    rw [hnm1] at hm1'; cases hm1'
  | m1 Fm =>
    have hP_raw := hP.toSoundJuncPool
    cases hpi : (poolGet pid_in).1 with
    | std _ => rw [hpi] at hP_raw; exact False.elim hP_raw
    | m1 P14 =>
      rw [hpi] at hP_raw
      obtain ⟨F', hc', hp', hi'⟩ :=
        winInv3_step_triD1_fromM1_exact hg hcf ht hl1 htri hnm1 ht0 htL
          (by rw [← hcov.2]; exact hcov) hP_raw hinv.hinv (pid_out := pid_out)
      refine ⟨F', by rw [hpo_tL]; exact hc', hmono ?_, hi'⟩
      rw [hpi]; exact hp'
  | std Fs =>
    have hP_raw := hP.toSoundJuncPool
    cases hpi : (poolGet pid_in).1 with
    | m1 _ => rw [hpi] at hP_raw; exact False.elim hP_raw
    | std P13 =>
      have hem2 : em_in ≠ 2 := fun h2 => by
        obtain ⟨_, hEq⟩ := hinv.hm1In_iff.mpr ⟨h2, fun _ h => nomatch h⟩; cases hEq
      have hwin2 : WinInv2 C nodeGeom r0 rule em_in t (.std Fs) :=
        { hinv := hinv.hinv.toWinInv_std
          hs_of_ne1 := hinv.hs_of_ne1
          hm1In_iff := ⟨fun h => absurd h hem2, fun ⟨_, h⟩ => nomatch h⟩
          hs_first := hinv.hs_first }
      obtain ⟨F', hc', hp', hi'⟩ :=
        winInv2_step_triD1 hg hcf ht hl1 htri hnm1 ht0 htL hfirst hcov
          (P := .std P13) (by rw [hpi] at hP_raw; exact hP_raw) hwin2
      refine ⟨F', by rw [hpo_tL]; exact hc', hmono ?_,
        winInv3V2_of_std_sNone (by decide) (hi'.hs_of_ne1 (by decide) F' rfl) hi'.hinv⟩
      rw [hpi]; exact hp'

/-- Exact M1-entry `D = 3` step for `m5e` / `mnte` (`clean01_edge_d3_m1`: `cid ∈ {121, 130, 203, 235}`),
using `ext = 0` at `ivP 1` (`(unitNbs M.X (ivP 1)).card = 4`) followed by `ext = 1` at `ivP 2`
and `ext = 0` at `ivP 3`. -/
theorem winInv3_step_d3_fromM1_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hl3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) 2)
    (etL : Bool)
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2))
    {Fm : M1OutFrontier M} {P14 : List DP14} {pid_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P14)
    (hinv : WinInvV2 C nodeGeom r0 rule t (.m1 Fm)) :
    ∃ G : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) etL (.std G) ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std G)
        (.std (DPEval.poolStepPlain13 0 etL true false
          (DPEval.poolStepPlain13 1 true true false
            (DPEval.poolStepPlain13 0 true false false (poolCloseM1NonTri P14))))) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 0 (t + 1) (.std G) := by
  classical
  set rt := cycShift (numIntervals_pos C) r0 t
  have hl3' : intLen C rt = 3 := hl3
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1
      (by simpa only [intVert_zero] using htri0)
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv
  set W0 : Finset Plane := OuterS3Exec.plainWjunc C nodeGeom r0 rule t
  have hW0 : PlainW C r0 t W0 := OuterS3Exec.plainW_junc hg hcf ht hnm1
    (OuterV10Corners.juncThirdSep_of_lastNt hg hcf ht hnm1)
  have hP_dummy : SoundPoolM1Out (m1GeomLift Fm) [DP14.ofFn (fun _ => NEG)] :=
    ⟨DP14.ofFn (fun _ => NEG), List.mem_singleton_self _, fun s h => by
      rw [DP14.get_ofFn] at h; exact absurd h (lt_irrefl _)⟩
  -- Obtain `PlainBase` and `hdeep_free` directly from `m1_closed_tri_plainMid_exact`!
  obtain ⟨_, hbaseL, _, _, _⟩ :=
    m1_closed_tri_plainMid_exact hg hcf ht hnm1 ht0 hl3.ge hcovL hP_dummy hinvL.h2 hW0
      (by change (unitNbs M.X (ivP C rt 1)).card ≤ 5; omega) htri1
  have hbase : PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) := hbaseL
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  have hb : b < blocks.length := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have hget_b : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_b : shiftVert C i₀ (off b) = deg3Idx C rt := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next (deg3Idx C rt) := by
    rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb
  have htri_cur : isTriEdge M.X C (deg3Idx C rt) := (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hnot : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hm := hinvL.h2.hinv.hm1 (m1GeomLift Fm) rfl
  have hdisj : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) :=
    hinvL.h2.hinv.hch_disj hnot
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcovL hinvL.h2.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb (Or.inl (by rw [hget_b]; exact ht0)) hcovL
    hinvL.h2.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot
  have hdeep_free : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb) .deep y →
      y ∉ insOpt Fm.qLeft Fm.charged :=
    fun hyX hyR => (hbase.hdeep hb hyX hyR).1
  -- Cardinality-0 external budget at `ivP C rt 1`:
  have hext0 : (unitNbs M.X (ivP C rt 1) \ {ivP C rt 0, ivP C rt 2, ivQ C rt 0, ivQ C rt 1}).card = 0 := by
    let N := unitNbs M.X (ivP C rt 1)
    let K : Finset Plane := {ivP C rt 0, ivP C rt 2, ivQ C rt 0, ivQ C rt 1}
    have hp0N : ivP C rt 0 ∈ N := Finset.mem_filter.mpr
      ⟨C.mem_X _, by rw [dist_comm]; simpa only [ivP, intVert_next] using C.edge_dist_one (intVert C rt 0)⟩
    have hp2N : ivP C rt 2 ∈ N := Finset.mem_filter.mpr
      ⟨C.mem_X _, by simpa only [ivP, intVert_next] using C.edge_dist_one (intVert C rt 1)⟩
    have hq0N : ivQ C rt 0 ∈ N := Finset.mem_filter.mpr ⟨ivQ_mem_X C rt htri0, (ivQ_dists C rt 0).2⟩
    have hq1N : ivQ C rt 1 ∈ N := Finset.mem_filter.mpr ⟨ivQ_mem_X C rt htri1, (ivQ_dists C rt 1).1⟩
    have hK_sub : K ⊆ N := by
      intro x hx; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hp02 : ivP C rt 0 ≠ ivP C rt 2 :=
      (interval_p_p_dist_gt_one C rt (j₁ := 0) (j₂ := 2) (by decide) (by rw [hl3']; decide)).2.2
    have hp0q0 : ivP C rt 0 ≠ ivQ C rt 0 := fun h => by
      have hd := (ivQ_dists C rt 0).1; rw [h, dist_self] at hd; norm_num at hd
    have hp0q1 : ivP C rt 0 ≠ ivQ C rt 1 :=
      (interval_p_q_dist_gt_one_right C rt hT (j₁ := 0) (j₂ := 1) (by decide) (by rw [hl3']; decide)).2.2
    have hp2q0 : ivP C rt 2 ≠ ivQ C rt 0 :=
      (interval_p_q_dist_gt_one_left C rt hT (j₁ := 0) (j₂ := 2) le_rfl (by rw [hl3']; decide)).2.2.symm
    have hp2q1 : ivP C rt 2 ≠ ivQ C rt 1 := fun h => by
      have hd := (ivQ_dists C rt 1).2; rw [← h, dist_self] at hd; norm_num at hd
    have hq01 : ivQ C rt 0 ≠ ivQ C rt 1 := (ivQ_succ_dist_ge_one C rt hT (j := 0) (by rw [hl3']; decide)).2
    have hK4 : K.card = 4 := by
      simp [K, hp02, hp0q0, hp0q1, hp2q0, hp2q1, hq01]
    have hc := Finset.card_sdiff_add_card_eq_card hK_sub
    change (N \ K).card = 0
    change N.card ≤ 4 at hdeg1
    omega
  have hn1 : intVert C rt 1 = C.poly.next (deg3Idx C rt) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← intVert_next, intVert_zero]
  let p1 := C.poly.v (C.poly.next (deg3Idx C rt))
  let qB := qInt (C.poly.v (deg3Idx C rt)) p1
  have hpN_fut : p1 ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb, .p1, le_rfl,
      by dsimp only [p1]; rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hqB_fut : qB ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨htri_cur, b, hb, .q0, le_rfl,
      by dsimp only [qB, p1]; rw [← hsh_n, ← hsh_b]
         exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hp2_free : ivP C rt 2 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl (by rw [hl3]; decide))
  have hq1_free : ivQ C rt 1 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (ivQ_mem_X C rt htri1) (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by rw [hl3]; decide) htri1)
  obtain ⟨Fw, hwp, hwc, hwpc, hwq, _, hwcov, hwP, hwcompl⟩ :=
    outer_complChargeM1Out C hcov.1 hP W0
  have hw_notch : ∀ v ∈ W0, v ∉ Fm.charged → v ∉ Fw.charged := by
    intro v hv hn hc
    rw [hwc] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hn hc
    · exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hv)))
  have hw_opt : ∀ v ∈ W0, v ∉ insOpt Fm.qLeft Fm.charged → v ∉ insOpt Fw.qLeft Fw.charged := by
    intro v hv hn hc
    rcases mem_insOpt.mp hc with hq | hc
    · rw [hwq] at hq; exact hn (mem_insOpt.mpr (Or.inl hq))
    · exact hw_notch v hv (fun hh => hn (mem_insOpt.mpr (Or.inr hh))) hc
  have hp1W : ivP C rt 1 ∈ W0 := hW0.hp 1 le_rfl (by rw [hl3]; decide)
  have hp2W : ivP C rt 2 ∈ W0 := hW0.hp 2 (by decide) (by rw [hl3]; decide)
  have hq0W : ivQ C rt 0 ∈ W0 := hW0.hq 0 (by rw [hl3]; decide) htri0
  have hq1W : ivQ C rt 1 ∈ W0 := hW0.hq 1 (by rw [hl3]; decide) htri1
  have hp1_ext0 : (unitNbs M.X p1 ∩ insOpt Fw.qLeft Fw.charged).card ≤ 0 := by
    have hp0_free : ivP C rt 0 ∉ insOpt Fw.qLeft Fw.charged := by
      rw [ivP, intVert_zero, ← hwcov.hpCur]
      exact notMem_insOpt Fw.hp_not_ch (fun q hq => (Fw.hq_sub q hq).2.2)
    have hq0_free : ivQ C rt 0 ∉ insOpt Fw.qLeft Fw.charged := by
      have hqB_nch : qB ∉ Fw.charged :=
        hw_notch _ (by simpa only [ivQ, Nat.zero_add, hn1, intVert_zero] using hq0W)
          (Finset.disjoint_right.mp hdisj hqB_fut)
      simpa only [ivQ, Nat.zero_add, hn1, intVert_zero] using
        notMem_insOpt hqB_nch (fun q hq => hqN.2.1 _ rfl q (hwq ▸ hq))
    calc (unitNbs M.X p1 ∩ insOpt Fw.qLeft Fw.charged).card
      _ ≤ (unitNbs M.X (ivP C rt 1) \ {ivP C rt 0, ivP C rt 2, ivQ C rt 0, ivQ C rt 1}).card := by
        apply Finset.card_le_card; intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        refine Finset.mem_sdiff.mpr ⟨by simpa only [ivP, hn1] using hnb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · exact hp0_free hc
        · exact hw_opt _ hp2W hp2_free hc
        · exact hq0_free hc
        · exact hw_opt _ hq1W hq1_free hc
      _ ≤ 0 := hext0.le
  have htri_out := deg3_unitNbs_of_tri_out C (deg3Idx C rt) (deg3Idx_deg C rt) htri_cur
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1c, h1pre, hP1⟩ :=
    m1_closed_tri_step p1 qB 0 (C.mem_X _)
      (by rw [hwp]; exact hpN.1)
      (hw_notch _ (by simpa only [ivP, hn1] using hp1W) (Finset.disjoint_right.mp hdisj hpN_fut))
      (fun q hq => (hpN.2.1 _ rfl q (hwq ▸ hq)).1)
      (fun x hx hd => by rw [hwpc, hcov.1.hpCur, hwp] at *; exact hpN.2.2 x hx hd)
      hp1_ext0 htri_cur
      (by rw [hwp]; exact hqN.1) htri_out.2.2.1
      (hw_notch _ (by simpa only [ivQ, Nat.zero_add, hn1, intVert_zero] using hq0W)
        (Finset.disjoint_right.mp hdisj hqB_fut))
      (fun q hq => hqN.2.1 _ rfl q (hwq ▸ hq))
      (fun x hx hd => by
        rw [hwpc, hwq]; rw [hwp] at hx
        rcases hqN.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
        · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
        · cases hEq; exact Or.inr hqL) hwP
  have hFcov1 : FrontierCov C F1 (intVert C rt 1) := by
    rw [hn1]
    refine ⟨h1pc, ?_, ?_, by rw [h1pre]; exact Finset.empty_subset _, ?_⟩
    · rw [C.poly.prev_next, ← hwcov.hpCur, h1c]; exact Finset.mem_insert_self _ _
    · intro q hq; rw [h1q, Option.some.injEq] at hq; subst hq; rw [C.poly.prev_next]; exact ⟨htri_cur, rfl⟩
    · intro x hx hne v hv
      refine Finset.mem_union_left _ ?_
      rw [h1p] at hx; rw [h1pc] at hne
      have hx_old : x ∈ Fw.proc := (Finset.mem_insert.mp hx).resolve_left hne
      have hnbs_pB : unitNbs M.X Fw.pCur = {C.poly.v (C.poly.prev (deg3Idx C rt)), p1, qB} := by
        rw [hwcov.hpCur]; exact htri_out.2.2.2.2
      by_cases hxp : x = Fw.pCur
      · subst hxp
        rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by rw [h1c]; exact Finset.mem_insert_of_mem (mem_insOpt_of_mem hwcov.hpPrev_ch))
        · exact Finset.mem_union_right _ ((rs_mem_deferred_iff F1 _).mpr (Or.inl h1pc.symm))
        · exact Finset.mem_union_right _ ((rs_mem_deferred_iff F1 _).mpr (Or.inr (Or.inl h1q)))
      · rcases Finset.mem_union.mp (hwcov.hcov_inner x hx_old hxp hv) with hL | hR
        · exact Finset.mem_union_left _ (by rwa [h1c])
        · rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (by rw [h1c]; exact Finset.mem_insert_of_mem (mem_insOpt_of_mem hwcov.hpPrev_ch))
          · exact Finset.mem_union_right _ ((rs_mem_deferred_iff F1 _).mpr (Or.inl h1pc.symm))
          · exact Finset.mem_union_right _ ((rs_mem_deferred_iff F1 _).mpr (Or.inr (Or.inl h1q)))
  have hmid1 : PlainMid C r0 t W0 (OuterMntiExec.m1BaseFrontier Fm) 1 F1 := by
    refine ⟨hFcov1, h1s, h1pre, ?_, ?_, ?_, ?_⟩
    · intro k hk _
      have hk0 : k = 0 := by omega
      subst hk0
      change F1.qCur = some (qInt (C.poly.v (intVert C rt 0)) (C.poly.v (intVert C rt 1)))
      rw [intVert_zero, hn1]; exact h1q
    · intro x hx; rw [h1p, hwp] at hx
      rcases Finset.mem_insert.mp hx with he | hx
      · exact Or.inr ⟨1, le_rfl, le_rfl, he.trans (congrArg C.poly.v hn1.symm)⟩
      · exact Or.inl hx
    · intro v hv
      by_cases hVW : v ∈ W0
      · rw [h1c] at hv
        rcases Finset.mem_insert.mp hv with rfl | hins
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega,
            by simpa only [intVert_zero] using hwpc.trans hcov.1.hpCur⟩)))
        · rcases mem_insOpt.mp hins with hq | hwc_mem
          · exact Or.inl (mem_insOpt.mpr (Or.inl (hwq ▸ hq)))
          · by_cases hfm : v ∈ Fm.charged
            · exact Or.inl (mem_insOpt.mpr (Or.inr hfm))
            · exact False.elim (hw_notch v hVW hfm hwc_mem)
      · exact Or.inr (Or.inr (Or.inl ⟨F1.hcharged_sub hv, hVW⟩))
    · intro v hvX hvW hvP
      have hvP0 : v ∉ Fw.proc := fun hh => hvP (by rw [h1p]; exact Finset.mem_insert_of_mem hh)
      rcases Finset.mem_union.mp (hwcompl v hvX hvW hvP0) with hk | hnb
      · exact Finset.mem_union_left _ (by rwa [h1c])
      · rw [hwcov.hpCur, htri_out.2.2.2.2] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by rw [h1c]; exact Finset.mem_insert_of_mem (mem_insOpt_of_mem hwcov.hpPrev_ch))
        · exact Finset.mem_union_right _ ((rs_mem_deferred_iff F1 _).mpr (Or.inl h1pc.symm))
        · exact Finset.mem_union_right _ ((rs_mem_deferred_iff F1 _).mpr (Or.inr (Or.inl h1q)))
  have hown1 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F1.proc := by
    rw [h1p, hwp]
    exact OuterMidCorner.ownedBefore_succ_insert ht
      (interval_p_leftDeep hg ht hnm1 (j := 1) hl3.ge)
      (OuterMidCorner.ownedBefore_succ hg ht hnm1 hinv.hown)
  let e : ℕ → Bool := fun k => if k = 2 then etL else true
  have he : ∀ k, k < intLen C rt → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) := by
    intro k hk
    by_cases hk2 : k = 2
    · subst hk2; simp only [e, ite_true]; exact hetL
    · simp only [e, hk2, ite_false]
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact iff_of_true trivial htri0
      · exact iff_of_true trivial htri1
  have hdeg2 : (unitNbs M.X (ivP C rt 2)).card ≤ 1 + 2 + (e 1).toNat + (e 2).toNat := by
    rcases hdefect with h4 | ⟨htr2, h5⟩
    · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, Bool.toNat_true]; omega
    · have het_t : etL = true := hetL.mpr htr2
      simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
  obtain ⟨F2, hmid2, hown2, hP2⟩ := OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW0
    (k := 0) hl3.ge
    hmid1 hown1 hP1 he (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 0) (by rw [hl3']; decide)).2) 1
    (OuterS3Exec.plainK_ext_le hT he (k := 1) hl3.ge hdeg2)
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterMntiExec.plainB_stepLast_finish hg hcf ht hnm1 hbase hW0
    (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) hl3.symm hmid2 hown2 hP2 he
    (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 1) (by rw [hl3']; decide)).2)
  have hGP0 : SoundPool13 G (DPEval.poolStepPlain13 0 (e (1 + 1)) (e 1) false
      (DPEval.poolStepPlain13 1 true true false
        (DPEval.poolStepPlain13 0 true false false (poolCloseM1NonTri P14)))) := hGP
  exact ⟨G, by simpa [e] using hGcov,
    by change SoundPool13 G _; simpa [e] using hGP0,
    winInv3V2_of_std_sNone (by decide) (hGinv2.hs_of_ne1 (by decide) G rfl) hGinv2.hinv⟩

end Erdos1066.Lower19_72.OuterRuleSound

