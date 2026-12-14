module

public import Erdos1066.Lower19_72_OuterV10ExecRun
public import Erdos1066.Lower19_72_OuterV10CornerCompose
public import Erdos1066.Lower19_72_OuterWinInv3
public import Erdos1066.Lower19_72_CertRule_Base

@[expose] public section

/-!
# Window Coverage, M1 Entry, Reserved-U, Open6/WinInv3 & Corner-Composition Execution Bridges

This module completes the `OuterV10ExecRun` / `OuterV10CornerCompose` / `OuterWinInv3`
handoff boundary for `Erdos1066.Lower19_72`:

1. **Section 1 (`WinInv3` Preparation, Lifting & Shared-Flank Exit):**
   Connects `OuterV10ExecRun.SharedEntry` and `OuterWinInv3.SharedEntryPayload`, proves
   `SharedEntry`-preserving `winInv3_prep_nonM1_std`, lifts `WinInv2` outputs into `WinInv3`,
   and closes `em_out = 1` exits via `OuterWinInv3.triJunction_shared_flank_payload`.
2. **Section 2 (Prepay-Aware Run Extraction & Coverage Collapse):**
   Extends `extractRunToPb`, `extractRunToFrontier`, `extractRunToM1In`, and `extractRunToOpen6`
   to `PrefixPrepay.SoundDP10Pre` / `SoundPool10Pre`, collapsing `PrefixPrepay.Coverage` to exact
   `FrontierCov`, `M1InCov`, and `Open6Cov` once pending slots are accounted for.
3. **Section 3 (Exact `v10` Clean-Run Window Execution & M1 Anchored-Ledger Entry):**
   Propagates `PrefixPrepay.Coverage`, `RunCompl`, `OwnedBefore`, `hWx_ch`, arbitrary external
   `U`-reservations, and exact `entryPending` closure through both 1-column (`intLen = 3`) and
   multi-column (`intLen ≥ 4`) clean runs from both `.std` and `.m1` entries, exporting unified
   `JuncFrontier → WinInv3` (`std` / `m1In`) and `Open6` (no `effectiveLast`!) bridges.
4. **Section 4 (Oracle-Free Sub-Strip `MergedTCore` Runners):**
   Generalizes `OuterV10Corners.single_col_apex_charged_le_three` and `OuterMergedT.mergedT_fixpoint_run`
   to arbitrary sub-strips `(E, m₀, Wx, U_ext)` for corner-composed clean runs.
5. **Section 5 (Corner-Composed Interval Execution → `WinInv3`):**
   Wires endpoint-defect (`A5`, `Ant`, `m5e`, `mnte`), double-defect (`E5_*`, `Ent_*`), chord
   clean-strip (`ch2A`, `ch2B` with `v10_s3_caseB_split`), and mid-corner (`m5i`, `mnti`, both
   `L = 0`/`R = 0` and general `L ≥ 1, R ≥ 1`, `deg ≤ 5` budget-capped and `deg = 6` hexagon)
   bridges cleanly into `WinInv3`.
6. **Section 6 (Single-Interval Tail Refutation Bridges):**
   Single-interval refutation helpers deriving `False` from certified initial/table/closure
   checks on clean or corner-composed strips.
-/

namespace Erdos1066.Lower19_72.OuterV10ExecWin

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt colNextProc colNextCharged colFlanks)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.CertRuleBase

private lemma cycShift_succ_ew {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  ext
  simp [cycShift, cycNext, Nat.add_assoc]

private lemma mem_insOpt_ew {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma mem_frontierDeferred_ew {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma bool_if_mul_ew (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

private lemma exists_of_foldl_max2_ew {α : Type*} (l : List α) (f0 f1 : α → Int) (acc : Int)
    (hgt : acc < l.foldl (fun a x => max (max a (f0 x)) (f1 x)) acc) :
    ∃ x ∈ l, f0 x = l.foldl (fun a y => max (max a (f0 y)) (f1 y)) acc ∨
             f1 x = l.foldl (fun a y => max (max a (f0 y)) (f1 y)) acc := by
  have heq_flat : ∀ (xs : List α) (a : Int),
      xs.foldl (fun a x => max (max a (f0 x)) (f1 x)) a =
      (xs.flatMap fun x => [(x, false), (x, true)]).foldl
        (fun a p => max a (if p.2 then f1 p.1 else f0 p.1)) a := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        Bool.false_eq_true, ↓reduceIte]
      exact ih _
  rw [heq_flat] at hgt ⊢
  obtain ⟨⟨x, b⟩, hmem, heq⟩ := exists_eq_foldl_max_of_gt
    (l.flatMap fun x => [(x, false), (x, true)])
    (fun p => if p.2 then f1 p.1 else f0 p.1) acc hgt
  rw [List.mem_flatMap] at hmem
  obtain ⟨y, hy, hpair⟩ := hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, hy, Or.inl (by simpa using heq)⟩
  · exact ⟨x, hy, Or.inr (by simpa using heq)⟩

private lemma stepPbToEnd_cs_false_ew {d : DP13} {end_ext : Nat} {s' : State13}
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

/-! ## Section 1: `WinInv3` Preparation, Lifting & Shared-Flank Exit Bridges -/

/-- `OuterV10ExecRun.SharedEntry` and `OuterWinInv3.SharedEntryPayload` are definitionally equal. -/
theorem sharedEntry_iff_payload {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {F : Frontier M} :
    SharedEntry C r F ↔ SharedEntryPayload C r F := Iff.rfl

/-- Lift any `WinInv2` standard frontier with `em ≠ 1` directly into `WinInv3`. -/
theorem winInv3_of_winInv2_em_ne1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em t : ℕ} {F : Frontier M} (hem : em ≠ 1)
    (h : WinInv2 C nodeGeom r0 rule em t (.std F)) :
    WinInv3 C nodeGeom r0 rule em t (.std F) :=
  winInv3_of_std_none h (h.hs_of_ne1 hem F rfl)

/-- Lift any `WinInv2` `.m1In` frontier directly into `WinInv3`. -/
theorem winInv3_of_winInv2_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em t : ℕ} {F : M1InFrontier M}
    (h : WinInv2 C nodeGeom r0 rule em t (.m1In F)) :
    WinInv3 C nodeGeom r0 rule em t (.m1In F) :=
  ⟨h, fun _ => trivial⟩

/-- Lift any `WinInv2` `.m1` frontier directly into `WinInv3`. -/
theorem winInv3_of_winInv2_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em t : ℕ} {F : M1OutFrontier M}
    (h : WinInv2 C nodeGeom r0 rule em t (.m1 F)) :
    WinInv3 C nodeGeom r0 rule em t (.m1 F) :=
  ⟨h, fun _ => trivial⟩

/-- **Standard Pre-Body Preparation on `WinInv3` (`winInv3_prep_nonM1_std`):**
Exact upgrade of `winInv2_prep_nonM1_std` preserving `SharedEntry C (cycShift r0 t) F'`
in addition to `PreBodyStd` and `SoundPool13` on `poolPrepNonM1`. -/
theorem winInv3_prep_nonM1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in t0_cur is_first : Bool} {em_in : Nat}
    (ht0_eq : t0_cur = (nodeGeom (rule.nodes[t]'ht)).t0)
    (hfirst : is_first = (t == 0))
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs)) :
    ∃ F' : Frontier M,
      F'.proc = Fs.proc ∧ F'.pCur = Fs.pCur ∧ F'.qCur = Fs.qCur ∧
      (F'.sCur = Fs.sCur ∨ F'.sCur = none) ∧
      (em_in ≠ 1 → F'.sCur = none) ∧
      (t = 0 → F'.sCur = none) ∧
      F'.qCur.isSome = tL_in ∧
      SharedEntry C (cycShift (numIntervals_pos C) r0 t) F' ∧
      SoundPool13 F' (poolPrepNonM1 tL_in t0_cur is_first em_in P) ∧
      PreBodyStd C nodeGeom r0 rule t F' := by
  classical
  have hsh0 : SharedEntry C (cycShift (numIntervals_pos C) r0 t) Fs := hinv.hs_shared ht
  by_cases ht0' : t = 0
  · have hf : is_first = true := by rw [hfirst, ht0']; rfl
    have hs : Fs.sCur = none := hinv.h2.hs_first ht0' Fs rfl
    obtain ⟨hpre, hpc⟩ := winInv_first_prepared hg ht ht0' hnm1 hcov hinv.h2.hinv
    refine ⟨Fs, rfl, rfl, rfl, Or.inl rfl, fun _ => hs, fun _ => hs, hcov.2, hsh0, ?_,
      preBodyStd_of_winInv_prepared hg hcf ht hnm1 hcov hinv.h2.hinv hpre hpc⟩
    simpa [poolPrepNonM1, hf] using hP
  · by_cases hem1 : em_in ≠ 1
    · obtain ⟨F', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        winInv2_prep_nonM1_std hg hcf ht hnm1 ht0_eq hfirst hcov hP hinv.h2
      have hsn : F'.sCur = none := h4 hem1
      exact ⟨F', h1, h2, h3, Or.inr hsn, h4, h5, h6, sharedEntryPayload_of_none hsn, h7, h8⟩
    · have hem_eq : em_in = 1 := by omega
      have hf_false : is_first = false := by rw [hfirst]; simpa using ht0'
      let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
      let i₀ := winBaseIdx C r0 rule.la
      let off := winOffExt C r0 rule.la rule.nodes.length
      let b := blockOf rule.la t
      let r := cycShift (numIntervals_pos C) r0 t
      let iCur := deg3Idx C r
      have hb_lt : b < blocks.length := by
        dsimp only [blocks]; rw [ruleBlocks_length]
        by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
      have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
      have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
      have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
      have hpN_fut : C.poly.v (C.poly.next iCur) ∈ futureSelSet C i₀ off blocks b :=
        (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
          by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
      obtain ⟨hq_std, hqn_std, hs_std, hpre_std, _, hnm1_std⟩ := hinv.h2.hinv.hstd Fs rfl
      have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
        ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
      have hpre_empty_of_cover : (is_first = true ∨ tL_in = true ∨ t0_cur = true) → Fs.preSet = ∅ := by
        intro hor
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hvs := hpre_std hv
        obtain ⟨hnb, hnot_u⟩ := Finset.mem_sdiff.mp hvs
        rw [Finset.mem_union, Finset.mem_union] at hnot_u; push Not at hnot_u
        obtain ⟨⟨hv_nch, hv_ndef⟩, hv_nfut⟩ := hnot_u
        rcases hor with hf | htL | ht0
        · rw [hf_false] at hf; cases hf
        · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hcov.2.trans htL)
          obtain ⟨htri_in, hqe⟩ := hcov.1.hq_tri q hq
          have hti := deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) htri_in
          rw [hcov.1.hpCur, hti.2.2.2.2] at hnb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · exact hv_nch hcov.1.hpPrev_ch
          · exact hv_nfut hpN_fut
          · exact hv_ndef (by rw [← hqe]; exact (mem_frontierDeferred_ew Fs q).mpr (Or.inr (Or.inl hq)))
        · have ht0T : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by rw [← ht0_eq]; exact ht0
          have htr : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0T
          have hto := deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htr
          rw [hcov.1.hpCur, hto.2.2.2.2] at hnb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · exact hv_nch hcov.1.hpPrev_ch
          · exact hv_nfut hpN_fut
          · have hqN_fut : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) ∈ futureSelSet C i₀ off blocks b :=
              (mem_futureSelSet_iff ..).mpr ⟨htr, b, hb_lt, .q0, le_rfl,
                by rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0T))⟩
            exact hv_nfut hqN_fut
      have hE_ex : is_first = false → tL_in = false → t0_cur = false →
          ∀ F1 : Frontier M,
            F1.proc = Fs.proc → F1.pCur = Fs.pCur → F1.qCur = Fs.qCur →
            (F1.sCur = Fs.sCur ∨ F1.sCur = none) →
            Fs.charged ⊆ F1.charged → F1.charged ⊆ Fs.charged ∪ Fs.deferred →
            FrontierCov C F1 iCur →
            ∃ E : Finset Plane,
              E ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) ∧ E.card ≤ 1 ∧ Fs.preSet ⊆ E ∧
              unitNbs M.X F1.pCur ⊆ insert (C.poly.v (C.poly.next iCur)) (F1.charged ∪ E ∪ F1.deferred) := by
        intro _ _ ht0f F1 _ h1pc h1q h1s_or _ h1subcd hcov1
        let E : Finset Plane := unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred ∪ futureSelSet C i₀ off blocks b)
        obtain ⟨w0, _, _, _, _, hw0_nbs⟩ := deg3_exists_unique_intNb C iCur (deg3Idx_deg C r)
        refine ⟨E, fun v hv => by
          obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_sdiff.mpr ⟨hnb, fun h => hnu (Finset.mem_union_left _ h)⟩, ?_, ?_, ?_⟩
        · have hE_sub_w0 : E ⊆ {w0} := by
            intro v hv
            obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hv
            rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu
            rw [hcov1.hpCur, hw0_nbs] at hnb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
            rcases hnb with rfl | rfl | rfl
            · exact absurd hcov1.hpPrev_ch hnu.1.1
            · exact absurd hpN_fut hnu.2
            · exact Finset.mem_singleton_self _
          exact le_trans (Finset.card_le_card hE_sub_w0) (by simp)
        · intro v hv
          obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp (hpre_std hv)
          rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu
          refine Finset.mem_sdiff.mpr ⟨by rwa [h1pc], ?_⟩
          rw [Finset.mem_union, Finset.mem_union]; push Not
          refine ⟨⟨fun hc1 => ?_, fun hd1 => ?_⟩, hnu.2⟩
          · rcases Finset.mem_union.mp (h1subcd hc1) with hc0 | hd0
            · exact hnu.1.1 hc0
            · exact hnu.1.2 hd0
          · rcases (mem_frontierDeferred_ew F1 v).mp hd1 with rfl | hq1 | hs1
            · exact hnu.1.2 ((mem_frontierDeferred_ew Fs _).mpr (Or.inl h1pc))
            · exact hnu.1.2 ((mem_frontierDeferred_ew Fs _).mpr (Or.inr (Or.inl (h1q.symm.trans hq1))))
            · rcases h1s_or with hseq | hsn
              · exact hnu.1.2 ((mem_frontierDeferred_ew Fs _).mpr (Or.inr (Or.inr (hseq.symm.trans hs1))))
              · rw [hsn] at hs1; cases hs1
        · intro v hv
          by_cases hvpN : v = C.poly.v (C.poly.next iCur)
          · exact hvpN ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hcd : v ∈ F1.charged ∪ F1.deferred
            · rcases Finset.mem_union.mp hcd with hc | hd
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
              · exact Finset.mem_union_right _ hd
            · have hnt : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0_eq ▸ ht0f) hnm1
              have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
                winInv_w0_notMem_futureSel hg hcf ht hnt (by rw [← hcov1.hpCur]; exact hv) hvpN
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨hv, by rw [Finset.mem_union]; push Not; exact ⟨hcd, hv_nfut⟩⟩))
      obtain ⟨F1, h1p, h1pc, h1q, h1s_or, _, h1pre, h1cov_pCur, hcov1, hP1⟩ :=
        outer_prepNonM1_std_cov C (em_in := em_in) hcov hP hE_ex
      have h1pre_empty : F1.preSet = ∅ := by
        by_cases hall : is_first = false ∧ tL_in = false ∧ t0_cur = false
        · exact h1pre (Or.inr hall)
        · apply h1pre; left; apply hpre_empty_of_cover
          cases is_first <;> cases tL_in <;> cases t0_cur <;> simp at hall ⊢
      have hown1 : OwnedBefore C i₀ off blocks b F1.proc := by rw [h1p]; exact hinv.h2.hinv.hown
      have hpP_not_fut : C.poly.v (C.poly.prev iCur) ∉ futureSelSet C i₀ off blocks b :=
        winInv_pPrev_notMem_futureSel hg hcf (by omega)
      have hno_nb : ∀ v ∈ futureSelSet C i₀ off blocks b,
          ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
        intro v hv x hx hne hdx
        left
        exact winInv_proc_no_future_adj hg hcf (by omega) hcov1 hown1
          (fun Fs' hF hqn => by cases hF; exact hqn_std (h1q.symm.trans hqn))
          (fun Fs' hF hb hbl => by cases hF; exact hnm1_std hb hbl)
          (fun _ h => nomatch h) (fun _ h => nomatch h) hv hx (by rwa [← hcov1.1.hpCur]) hdx
      obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
        frontierCov_erase_futureSel C hcov1.1 hP1 (futureSelSet C i₀ off blocks b) hpP_not_fut hno_nb
      let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks b)
      have h2cov_pCur : (nodeGeom (rule.nodes[t]'ht)).t0 = false →
          unitNbs M.X F2.pCur ⊆ insert (C.poly.v (C.poly.next iCur)) (F2.charged ∪ F2.deferred) := by
        intro ht0f' v hv
        have ht0f : t0_cur = false := ht0_eq.trans ht0f'
        by_cases hvpN : v = C.poly.v (C.poly.next iCur)
        · exact hvpN ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          cases htL : tL_in with
          | true =>
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
              (show F2.qCur.isSome = true by rw [show F2.qCur = Fs.qCur from h2q.trans h1q]; exact hcov.2.trans htL)
            obtain ⟨htri_in, hqe⟩ := hFcov2.hq_tri q hq
            have hti := deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) htri_in
            rw [hFcov2.hpCur, hti.2.2.2.2] at hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact Finset.mem_union_left _ hFcov2.hpPrev_ch
            · exact absurd rfl hvpN
            · exact Finset.mem_union_right _ (by rw [← hqe]; exact (mem_frontierDeferred_ew F2 q).mpr (Or.inr (Or.inl hq)))
          | false =>
            have h1mem := h1cov_pCur ⟨hf_false, htL, ht0f⟩ (by rwa [← h2pc])
            rcases Finset.mem_insert.mp h1mem with rfl | hcd
            · exact absurd rfl hvpN
            · rcases Finset.mem_union.mp hcd with hc1 | hd1
              · have hnt : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 ht0f' hnm1
                have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
                  winInv_w0_notMem_futureSel hg hcf ht hnt (by rw [← hFcov2.hpCur]; exact hv) hvpN
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc1, hv_nfut⟩)
              · exact Finset.mem_union_right _ (by
                  rcases (mem_frontierDeferred_ew F1 v).mp hd1 with rfl | hq1 | hs1
                  · exact (mem_frontierDeferred_ew F2 _).mpr (Or.inl h2pc.symm)
                  · exact (mem_frontierDeferred_ew F2 _).mpr (Or.inr (Or.inl (h2q.trans hq1)))
                  · exact (mem_frontierDeferred_ew F2 _).mpr (Or.inr (Or.inr (h2s.trans hs1))))
      have h2win : WinInv C nodeGeom r0 rule t (.std F2) := by
        refine ⟨(by change OwnedBefore C i₀ off blocks b F2.proc; rw [h2p, h1p]; exact hinv.h2.hinv.hown),
          (fun _ => hdisj2), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        intro Fs' hEq; cases hEq
        refine ⟨(fun q hq => hq_std q ((h2q.trans h1q).symm.trans hq)),
          (fun hqn => hqn_std ((h2q.trans h1q).symm.trans hqn)),
          (fun u hu => by
            rcases h1s_or with hseq | hsn
            · exact hs_std u ((h2s.trans hseq).symm.trans hu)
            · rw [h2s, hsn] at hu; cases hu),
          (by rw [h2pre, h1pre_empty]; exact Finset.empty_subset _),
          (fun h => absurd h ht0'),
          hnm1_std⟩
      have h2s_or : F2.sCur = Fs.sCur ∨ F2.sCur = none := by rw [h2s]; exact h1s_or
      have hsh2 : SharedEntry C r F2 := by
        intro u hu
        rcases h2s_or with hseq | hsn
        · exact hsh0 u (hseq.symm.trans hu)
        · rw [hsn] at hu; cases hu
      refine ⟨F2, h2p.trans h1p, h2pc.trans h1pc, h2q.trans h1q, h2s_or,
        fun h => absurd hem_eq h, fun h => absurd h ht0', by rw [h2q, h1q]; exact hcov.2, hsh2,
        hP2, preBodyStd_of_winInv_prepared hg hcf ht hnm1 (tL_in := tL_in)
          ⟨hFcov2, by rw [h2q, h1q]; exact hcov.2⟩
          h2win (h2pre.trans h1pre_empty) h2cov_pCur⟩

/-- **Shared-Flank Exit Wrapper (`winInv3_finish_nonM1_std_of_triJunction`):**
Discharges `SharedEntryPayload` on a clean-strip `std` exit directly from a realized shared
upper flank at a `TriJunction` (via `triJunction_shared_flank_eq_rightPoint` and
`triJunction_shared_flank_payload`) when `em_out = 1`, or via `sharedEntryPayload_of_none`
when `em_out ≠ 1`. -/
theorem winInv3_finish_nonM1_std_of_triJunction {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_out : Bool} (htL_eq : tL_out = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F1 : Frontier M} {P_out : List DP13} {em_out : Nat}
    (hem2 : em_out ≠ 2) (hs1 : em_out ≠ 1 → F1.sCur = none)
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) F1.proc)
    (hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hq_eq : F1.qCur.isSome = tL_out)
    (hs_wit : ∀ u, F1.sCur = some u → ∃ q ∈ F1.proc, q ≠ F1.pCur ∧ dist q u = 1)
    (hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred))
    (hpre_disj : Disjoint F1.preSet
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (h3 : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hs_right : ∀ u, F1.sCur = some u →
      u = v10RightPoint C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 2))
    (hshared_out : em_out = 1 → t + 1 < rule.nodes.length →
      ∀ u, F1.sCur = some u →
        let r := cycShift (numIntervals_pos C) r0 t
        let r' := cycNext (numIntervals_pos C) r
        TriJunction C r ∧
        (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C r' 0) ∧
        CleanStrip C r' ∧ 3 ≤ intLen C r' ∧ v10ColState C r' 1 = .st2)
    (hP1 : DPRuleCheck.SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) tL_out (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  refine winInv3_finish_nonM1_std_shared hg hcf ht hnm1 htL_eq hem2 hs1
    hown1 hFcov1 hq_eq hs_wit hpre_sub hpre_disj ?_ hP1
  intro ht1
  by_cases hem1 : em_out = 1
  · intro u hu
    set r := cycShift (numIntervals_pos C) r0 t
    set r' := cycNext (numIntervals_pos C) r
    have hshift : cycShift (numIntervals_pos C) r0 (t + 1) = r' := by
      simpa [r, r'] using cycShift_succ_ew (numIntervals_pos C) r0 t
    rw [hshift]
    obtain ⟨hJ, ⟨w, hw⟩, hS', h3', hst2⟩ := hshared_out hem1 ht1 u hu
    set n := intLen C r - 3 with hn_def
    have hlen : intLen C r = n + 3 := by omega
    have hRA : CleanAt C r n := cleanAt_of_cleanStrip hS (by omega)
    have hRB : CleanAt C r (n + 1) := cleanAt_of_cleanStrip hS (by omega)
    have hLA : CleanAt C r' 0 := cleanAt_of_cleanStrip hS' (by omega)
    have hLB : CleanAt C r' 1 := cleanAt_of_cleanStrip hS' (by omega)
    have hpos : (v10Upper C r (n + 1)).Nonempty :=
      ⟨w, by simpa only [v10Upper, show n + 1 - 1 = n by omega] using (Finset.mem_inter.mp hw).1⟩
    have hw_eq : w = v10RightPoint C r (n + 1) :=
      triJunction_shared_flank_eq_rightPoint hlen hJ hRA hRB hLA hLB
        (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2 hS hpos
    have hu_eq : u = w := by
      have hr := hs_right u hu
      have hsub : intLen C r - 2 = n + 1 := by omega
      rw [hsub] at hr
      exact hr.trans hw_eq.symm
    subst hu_eq
    exact triJunction_shared_flank_payload hlen hJ hRA hRB hLA hLB hw hS' h3' hst2 hu u hu
  · exact sharedEntryPayload_of_none (hs1 hem1)

/-! ## Section 2: Prepay-Aware Run Extraction & Coverage Collapse -/

/-- Exact analogue of `DPBridge.RunExtractPbStep` for prefix-prepaid `DP10` frontiers:
an outgoing right flank `sM` may also contact `x ∈ anchor` whenever `sM ∈ pending`, since
`Paid anchor pending T pre` records that contact in `pre` at zero cost. -/
structure PrepayExtractPbStep {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (anchor pending : Finset Plane)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) where
  pB : Plane
  qB : Plane
  sM : Option Plane
  hpB_X : pB ∈ M.X
  hqB_X : qB ∈ M.X
  hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex)
  hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex)
  ht_eq : F.tPrev.isSome = true → t_Mm1_ex = true
  hsM_eq : sM.isSome = has_R_M
  hpB_fresh : pB ∉ F.proc ∧ pB ∉ extractPbCharged F sM leave_s
  hpB_only_pq : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pPrev ∨ x = F.qPrev
  hpB_ext : unitNbs M.X pB ∩ (F.charged \ (if leave_s then insOpt sM ∅ else ∅)) = ∅
  hpB_no_closed :
    (∀ s, F.sPrev = some s → dist pB s ≠ 1) ∧
    (∀ r, F.rCur = some r → dist pB r ≠ 1) ∧
    (∀ t, F.tPrev = some t → dist pB t ≠ 1) ∧
    (∀ sm, sM = some sm → dist pB sm ≠ 1)
  hqB_fresh : qB ∉ insert pB F.proc ∧ qB ∉ extractPbCharged F sM leave_s
  hqB_only_qMpB : ∀ x ∈ insert pB F.proc, dist x qB = 1 → x = F.qPrev ∨ x = pB
  hsM_spec : ∀ sm, sM = some sm →
    sm ∈ M.X ∧ sm ∉ insert pB F.proc ∧ sm ≠ qB ∧
    (∀ x ∈ F.proc, dist x sm = 1 →
      x = F.qPrev ∨ (st_M_is_3 = false ∧ F.tPrev = some x) ∨ sm ∈ F.charged ∨
      (x ∈ anchor ∧ sm ∈ pending))

/-- Promote any ordinary `RunExtractPbStep` to a `PrepayExtractPbStep`. -/
def PrepayExtractPbStep.ofRunExtract {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {anchor pending : Finset Plane}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s) :
    PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s where
  pB := S.pB
  qB := S.qB
  sM := S.sM
  hpB_X := S.hpB_X
  hqB_X := S.hqB_X
  hs_eq := S.hs_eq
  hr_eq := S.hr_eq
  ht_eq := fun h => S.ht_eq.symm.trans h
  hsM_eq := S.hsM_eq
  hpB_fresh := S.hpB_fresh
  hpB_only_pq := S.hpB_only_pq
  hpB_ext := S.hpB_ext
  hpB_no_closed := S.hpB_no_closed
  hqB_fresh := S.hqB_fresh
  hqB_only_qMpB := S.hqB_only_qMpB
  hsM_spec := fun sm hsm =>
    ⟨(S.hsM_spec sm hsm).1, (S.hsM_spec sm hsm).2.1, (S.hsM_spec sm hsm).2.2.1,
      fun x hx hd => by
        rcases (S.hsM_spec sm hsm).2.2.2 x hx hd with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))⟩

/-- Target `Frontier` at `(p_b, some q_b, if leave_s then s_M else none)`. -/
noncomputable def PrepayExtractPbStep.nextFrontier {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {anchor pending : Finset Plane}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    (S : PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s) :
    Frontier M :=
  { proc := insert S.pB F.proc
    hproc_sub := Finset.insert_subset S.hpB_X F.hproc_sub
    charged := if leave_s then extractPbCharged F S.sM true \ insOpt S.sM ∅ else extractPbCharged F S.sM false
    hcharged_sub := by
      classical
      have hsub_base : ∀ ls, (if !ls then insOpt S.sM F.charged else F.charged) ⊆ M.X := by
        intro ls; cases ls
        · exact insOpt_subset F.hcharged_sub (fun sm hsm => (S.hsM_spec sm hsm).1)
        · exact F.hcharged_sub
      have hpb_sub : ∀ ls, extractPbCharged F S.sM ls ⊆ M.X := fun ls => by
        unfold extractPbCharged
        exact Finset.insert_subset (F.hproc_sub F.hp_mem)
          (Finset.insert_subset (F.hproc_sub F.hq_mem)
            (insOpt_subset
              (insOpt_subset (insOpt_subset (hsub_base ls) (fun r hr => (F.hr_sub r hr).1)) (fun s hs => (F.hs_sub s hs).1))
              (fun t ht => F.hproc_sub (F.ht_mem t ht).1)))
      cases leave_s
      · exact hpb_sub false
      · exact Finset.sdiff_subset.trans (hpb_sub true)
    pCur := S.pB
    hp_mem := Finset.mem_insert_self _ _
    hp_not_ch := by
      by_cases hL : leave_s = true
      · simp only [hL, ↓reduceIte]; intro h; exact S.hpB_fresh.2 (by simpa [hL] using (Finset.mem_sdiff.mp h).1)
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simpa [hLf] using S.hpB_fresh.2
    qCur := some S.qB
    sCur := if leave_s then S.sM else none
    hq_sub := fun q hq => by
      cases hq
      refine ⟨S.hqB_X, S.hqB_fresh.1, ?_⟩
      by_cases hL : leave_s = true
      · simp only [hL, ↓reduceIte]; intro h; exact S.hqB_fresh.2 (by simpa [hL] using (Finset.mem_sdiff.mp h).1)
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simpa [hLf] using S.hqB_fresh.2
    hs_sub := fun u hu => by
      by_cases hL : leave_s = true
      · simp only [hL, ↓reduceIte] at hu ⊢
        have hs := S.hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu])⟩
      · simp only [hL] at hu; cases hu
    hqs_ne := fun q u hq hu => by
      cases hq
      by_cases hL : leave_s = true
      · simp only [hL] at hu; exact (S.hsM_spec u hu).2.2.1.symm
      · simp only [hL] at hu; cases hu }

/-- Prepay-aware soundness of `DPBridge.extractRunToPb` on `PrefixPrepay.SoundDP10Pre`. -/
theorem soundDP13_extractRunToPb_prepay {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {anchor pending : Finset Plane}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {d : DP10}
    (S : PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (hd : PrefixPrepay.SoundDP10Pre F anchor pending d) :
    SoundDP13 S.nextFrontier
      (extractRunToPb M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s d) := by
  classical
  intro s' hgt
  rw [extractRunToPb, DP13.get_ofFn] at hgt ⊢
  let f0 : State10 × Int → Int := fun kv =>
    let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
    if p.1 == s' then p.2 else NEG
  let f1 : State10 × Int → Int := fun kv =>
    let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
    if p.1 == s' then p.2 else NEG
  have hfold_eq :
      d.foldl (fun acc kv =>
        let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
        let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
        let a1 := if t0 == s' then max acc sc0 else acc
        if t1 == s' then max a1 sc1 else a1) NEG =
      d.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) NEG := by
    have hstep : ∀ (a : Int) (t : State13) (sc : Int),
        (NEG ≤ a) → (if t == s' then max a sc else a) = max a (if t == s' then sc else NEG) := by
      intro a t sc ha
      cases (t == s') with
      | true => rfl
      | false => simp [max_eq_left ha]
    have hgen : ∀ (xs : List (State10 × Int)) (a : Int), NEG ≤ a →
        xs.foldl (fun acc kv =>
          let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
          let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
          let a1 := if t0 == s' then max acc sc0 else acc
          if t1 == s' then max a1 sc1 else a1) a =
        xs.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) a := by
      intro xs
      induction xs with
      | nil => intro a _; rfl
      | cons hd tl ih =>
        intro a ha
        simp only [List.foldl_cons]
        have h1 := hstep a
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 false).1
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 false).2 ha
        have h2 := hstep (max a (f0 hd))
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 true).1
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 true).2
          (le_trans ha (le_max_left _ _))
        rw [h1, h2]
        exact ih _ (le_trans ha (le_trans (le_max_left _ _) (le_max_left _ _)))
    exact hgen d NEG (le_refl _)
  rw [hfold_eq] at hgt ⊢
  obtain ⟨⟨k, v⟩, hkv, hor⟩ := exists_of_foldl_max2_ew d f0 f1 NEG hgt
  have hex : ∃ xp_b : Bool,
      (let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b
       if p.1 == s' then p.2 else NEG) =
      d.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) NEG := by
    rcases hor with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  obtain ⟨xp_b, hxp_eq⟩ := hex
  rw [← hxp_eq] at hgt ⊢
  set res := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : ((v ≤ NEG || (k.xp && xp_b)) || (k.xq && xp_b)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, extractRunToPbEntry, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
  obtain ⟨⟨hv_not_le, hno_p⟩, hno_q⟩ := hguard
  have hv_gt : NEG < v := lt_of_not_ge hv_not_le
  obtain ⟨T, pre, hsub, hpre, hind, hne, hne_bits, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, _, hpaid, hsc⟩ :=
    hd (k, v) hkv hv_gt
  set s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
  set r_M_op : Bool := has_L_M && !t_Mm1_ex
  set s_M_close : Bool := has_R_M && !leave_s
  set sM_cov : Bool := has_R_M && (k.xq || (!st_M_is_3 && k.xt))
  set cs_out : Bool := if leave_s then sM_cov else false
  have hres_eq :
      res =
        (let sc_b : Int :=
          v +
          (if s_Mm1_op && k.cs then W_N else 0) +
          (if r_M_op && k.cr then W_N else 0) +
          (if s_M_close && sM_cov then W_N else 0) +
          (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
         let sc1 : Int :=
          sc_b + (if xp_b then W_S else 0) +
          (if !k.xp && (k.cp || xp_b) then W_N else 0) +
          (if !k.xq && (k.cq || xp_b) then W_N else 0)
         let t' : State13 :=
          if !(k.ne || xp_b) then .empty
          else if xp_b then .on true cs_out
          else .off (k.xp || k.xq) k.xq cs_out
         (t', sc1)) := by
    have hgf : ((decide (v ≤ NEG) || (k.xp && xp_b)) || (k.xq && xp_b)) = false := by
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hv_not_le, hno_p⟩, hno_q⟩
    simp only [hres_def, extractRunToPbEntry, hgf, Bool.false_eq_true, ↓reduceIte,
      s_Mm1_op, r_M_op, s_M_close, sM_cov, cs_out]
  let T' : Finset Plane := if xp_b then insert S.pB T else T
  let Sfl : Finset Plane := if leave_s then insOpt S.sM ∅ else ∅
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hpB_not_T : S.pB ∉ T := fun h => S.hpB_fresh.1 (hsub h)
  have hT_sub_T' : T ⊆ T' := by cases hb : xp_b <;> simp [T', hb, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro u hu; rw [Finset.mem_sdiff] at hu
    obtain ⟨huX, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp (hpre_sw_sub hu.1)
    exact Finset.mem_filter.mpr ⟨huX, hu.2, x, hT_sub_T' hxT, hdxu⟩
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    change T' ⊆ insert S.pB F.proc
    cases hb : xp_b with
    | false =>
      intro x hx; have hxT : x ∈ T := by simpa [T', hb] using hx
      exact Finset.mem_insert_of_mem (hsub hxT)
    | true =>
      intro x hx
      have hx' : x = S.pB ∨ x ∈ T := by simpa [T', hb, Finset.mem_insert] using hx
      rcases hx' with rfl | hxT
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub hxT)
  have hT'_ind : IsIndepPlane T' := by
    cases hb : xp_b with
    | false => simpa [T', hb] using hind
    | true =>
      have hkxp_f : k.xp = false := by rw [hb, Bool.and_true] at hno_p; exact hno_p
      have hkxq_f : k.xq = false := by rw [hb, Bool.and_true] at hno_q; exact hno_q
      have hp_not_T : F.pPrev ∉ T := fun h => by have := hxp.mp h; simp [hkxp_f] at this
      have hq_not_T : F.qPrev ∉ T := fun h => by have := hxq.mp h; simp [hkxq_f] at this
      intro x hx y hy hxy hd1
      simp only [T', hb, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact hxy rfl
      · rcases S.hpB_only_pq y (hsub hyT) (by rw [dist_comm]; exact hd1) with rfl | rfl
        · exact hp_not_T hyT
        · exact hq_not_T hyT
      · rcases S.hpB_only_pq x (hsub hxT) hd1 with rfl | rfl
        · exact hp_not_T hxT
        · exact hq_not_T hxT
      · exact hind hxT hyT hxy hd1
  have hs'_fields :
      (s'.ne = (k.ne || xp_b)) ∧
      (s'.xp = xp_b) ∧
      (s'.cp = if xp_b then false else if k.ne then (k.xp || k.xq) else false) ∧
      (s'.cq = if !(k.ne || xp_b) then false else if xp_b then true else k.xq) ∧
      (s'.cs = if !(k.ne || xp_b) then false else cs_out) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases hneb : k.ne <;> cases hb : xp_b <;> simp [State13.ne, State13.xp, State13.cp, State13.cq, State13.cs]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro h; rw [hs'_fields.1] at h
    cases hb : xp_b with
    | true => simp [T', hb]
    | false => rw [hb, Bool.or_false] at h; simpa [T', hb] using hne h
  have hT'_xp : S.pB ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]; cases hb : xp_b <;> simp [T', hb, hpB_not_T]
  have hT'_cp : S.pB ∈ openNbPlane M.X T' → s'.cp = true ∨ S.pB ∈ pre' := by
    intro hnb; left
    obtain ⟨_, hpB_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    have hbf : xp_b = false := by
      cases hb : xp_b with | false => rfl | true => exact absurd (by simp [T', hb]) hpB_not_T'
    have hxT : x ∈ T := by simpa [T', hbf] using hxT'
    have hne_or : (k.xp || k.xq) = true := by
      rcases S.hpB_only_pq x (hsub hxT) hd1 with rfl | rfl
      · have h1 : k.xp = true := hxp.mp hxT; simp [h1]
      · have h1 : k.xq = true := hxq.mp hxT; simp [h1]
    have hne_t : k.ne = true := hne_bits (by simp [hne_or])
    rw [hs'_fields.2.2.1, hbf, hne_t, hne_or]; rfl
  have hT'_cq : ∀ q, some S.qB = some q → q ∈ openNbPlane M.X T' → s'.cq = true ∨ q ∈ pre' := by
    intro q hq hnb; cases hq; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    cases hb : xp_b with
    | true => rw [hs'_fields.2.2.2.1, hb]; simp
    | false =>
      have hxT : x ∈ T := by simpa [T', hb] using hxT'
      rcases S.hqB_only_qMpB x (hT'_sub hxT') hd1 with rfl | hxpB
      · have hq_t : k.xq = true := hxq.mp hxT
        have hne_t : k.ne = true := hne_bits (by simp [hq_t])
        rw [hs'_fields.2.2.2.1, hb, hne_t, hq_t]; rfl
      · exact absurd (hxpB ▸ hsub hxT) S.hpB_fresh.1
  have hT'_cs : ∀ u, (if leave_s then S.sM else none) = some u → u ∈ openNbPlane M.X T' → s'.cs = true ∨ u ∈ pre' := by
    intro u hu hnb
    cases hL : leave_s with
    | false => simp [hL] at hu
    | true =>
      simp only [hL, ↓reduceIte] at hu
      have hRM : has_R_M = true := by rw [← S.hsM_eq, hu]; rfl
      obtain ⟨huX, hu_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
      have hxT : x ∈ T := by
        cases hb : xp_b with
        | false => simpa [T', hb] using hxT'
        | true =>
          simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
          rcases hxT' with rfl | hxT
          · exact absurd hd1 (S.hpB_no_closed.2.2.2 u hu)
          · exact hxT
      rcases (S.hsM_spec u hu).2.2.2 x (hsub hxT) hd1 with rfl | ⟨hst3, htx⟩ | huCh | ⟨hxAnc, huPend⟩
      · left
        have hq_t : k.xq = true := hxq.mp hxT
        have hne_t : k.ne = true := hne_bits (by simp [hq_t])
        rw [hs'_fields.2.2.2.2, hne_t]; simp [cs_out, sM_cov, hL, hRM, hq_t]
      · left
        have ht_t : k.xt = true := (hxt x htx).mp hxT
        have hne_t : k.ne = true := hne_bits (by simp [ht_t])
        rw [hs'_fields.2.2.2.2, hne_t]; simp [cs_out, sM_cov, hL, hRM, hst3, ht_t]
      · right
        have hunbT : u ∈ openNbPlane M.X T :=
          Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd1⟩
        have huSfl : u ∈ Sfl := by unfold Sfl; simp [hL, insOpt, hu]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · right
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hpaid x hxT hxAnc u huPend hd1), hu_not_T'⟩
  have hnb_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) := by
    have hsub_o : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ openNbPlane M.X T ∩ (ch_sw ∪ pre_sw) := by
      intro u hu
      rw [Finset.mem_inter, Finset.mem_union] at hu
      rcases hu.2 with huCh | huPre'
      · obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hu.1
        have hxT : x ∈ T := by
          cases hb : xp_b with
          | false => simpa [T', hb] using hxT'
          | true =>
            simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
            rcases hxT' with rfl | hxT
            · have hm : u ∈ unitNbs M.X S.pB ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hdxu⟩, huCh⟩
              rw [S.hpB_ext] at hm; cases hm
            · exact hxT
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩, Finset.mem_union_left _ huCh⟩
      · have huPre : u ∈ pre_sw := (Finset.mem_sdiff.mp huPre').1
        exact Finset.mem_inter.mpr ⟨hpre_sw_sub huPre, Finset.mem_union_right _ huPre⟩
    rw [DPRun.openNb_inter_preSwap_run] at hsub_o
    exact_mod_cast Finset.card_le_card hsub_o
  let SsPrev : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let SrCur : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let StPrev : Finset Plane := F.tPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let SsM : Finset Plane := if !leave_s then S.sM.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' ∧ u ∉ F.charged then {u} else ∅) else ∅
  let SpM : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
  let SqM : Finset Plane := if F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre' then {F.qPrev} else ∅
  have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
  have hxT_of_no_pB : ∀ u, dist S.pB u ≠ 1 → u ∈ openNbPlane M.X T' → u ∈ openNbPlane M.X T := by
    intro u hne' hnb
    obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb
    have hxT : x ∈ T := by
      cases hb : xp_b with
      | false => simpa [T', hb] using hxT'
      | true =>
        simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
        rcases hxT' with rfl | hxT
        · exact absurd hdxu hne'
        · exact hxT
    exact Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
  have hSsPrev_le : (SsPrev.card : Int) ≤ if s_Mm1_op && k.cs then 1 else 0 := by
    cases hs : F.sPrev with
    | none => simp only [SsPrev, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    | some u =>
      have hop : s_Mm1_op = true := by dsimp only [s_Mm1_op]; rw [← S.hs_eq, hs]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : SsPrev = {u} := by simp [SsPrev, hs, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        have hunbT := hxT_of_no_pB u (S.hpB_no_closed.1 u hs) hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_filter.mp hnb.1).2.1⟩)
        have h1 : k.cs = true := (hcs u hs hunbT).resolve_right hu_not_pre
        simp [hop, h1]
      · have hEq : SsPrev = ∅ := by simp [SsPrev, hs, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSrCur_le : (SrCur.card : Int) ≤ if r_M_op && k.cr then 1 else 0 := by
    cases hr : F.rCur with
    | none => simp only [SrCur, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    | some u =>
      have hop : r_M_op = true := by dsimp only [r_M_op]; rw [← S.hr_eq, hr]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : SrCur = {u} := by simp [SrCur, hr, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        have hunbT := hxT_of_no_pB u (S.hpB_no_closed.2.1 u hr) hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_filter.mp hnb.1).2.1⟩)
        have h1 : k.cr = true := (hcr u hr hunbT).resolve_right hu_not_pre
        simp [hop, h1]
      · have hEq : SrCur = ∅ := by simp [SrCur, hr, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hStPrev_le : (StPrev.card : Int) ≤ if t_Mm1_ex && !k.xt && k.ct then 1 else 0 := by
    cases ht : F.tPrev with
    | none => simp only [StPrev, ht, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    | some u =>
      have hop : t_Mm1_ex = true := S.ht_eq (by rw [ht]; rfl)
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : StPrev = {u} := by simp [StPrev, ht, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        have hunbT := hxT_of_no_pB u (S.hpB_no_closed.2.2.1 u ht) hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_filter.mp hnb.1).2.1⟩)
        have hxt_f : k.xt = false := by
          cases h : k.xt with
          | false => rfl
          | true => exact absurd ((hxt u ht).mpr h) (Finset.mem_filter.mp hunbT).2.1
        have h1 : k.ct = true := (hct u ht hunbT).resolve_right hu_not_pre
        simp [hop, hxt_f, h1]
      · have hEq : StPrev = ∅ := by simp [StPrev, ht, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSsM_le : (SsM.card : Int) ≤ if s_M_close && sM_cov then 1 else 0 := by
    cases hL : leave_s with
    | true => simp [SsM, hL, s_M_close]
    | false =>
      cases hsm : S.sM with
      | none => simp only [SsM, hL, hsm, Option.elim_none, Bool.not_false, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
      | some u =>
        have hRM : has_R_M = true := by rw [← S.hsM_eq, hsm]; rfl
        by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre' ∧ u ∉ F.charged
        · have hEq : SsM = {u} := by simp [SsM, hL, hsm, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          have hunbT := hxT_of_no_pB u (S.hpB_no_closed.2.2.2 u hsm) hnb.1
          obtain ⟨_, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp hunbT
          rcases (S.hsM_spec u hsm).2.2.2 x (hsub hxT) hdxu with rfl | ⟨hst3, htx⟩ | huCh | ⟨hxAnc, huPend⟩
          · have h1 : k.xq = true := hxq.mp hxT; simp [s_M_close, sM_cov, hL, hRM, h1]
          · have h1 : k.xt = true := (hxt x htx).mp hxT; simp [s_M_close, sM_cov, hL, hRM, hst3, h1]
          · exact absurd huCh hnb.2.2
          · exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hpaid x hxT hxAnc u huPend hdxu),
              (Finset.mem_filter.mp hnb.1).2.1⟩) hnb.2.1
        · have hEq : SsM = ∅ := by simp [SsM, hL, hsm, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSpM_le : (SpM.card : Int) ≤ if !k.xp && (k.cp || xp_b) then 1 else 0 := by
    by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
    · have hEq : SpM = {F.pPrev} := by simp [SpM, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hxp_f : k.xp = false := by
        cases h : k.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
      cases hb : xp_b with
      | true => simp [hxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hb] using hxT'
        have hpnbT : F.pPrev ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
        have h1 : k.cp = true := (hcp hpnbT).resolve_right hp_not_pre
        simp [hxp_f, h1]
    · have hEq : SpM = ∅ := by simp [SpM, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSqM_le : (SqM.card : Int) ≤ if !k.xq && (k.cq || xp_b) then 1 else 0 := by
    by_cases hnb : F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre'
    · have hEq : SqM = {F.qPrev} := by simp [SqM, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
      have hq_not_pre : F.qPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
      have hxq_f : k.xq = false := by
        cases h : k.xq with | false => rfl | true => exact absurd (hT_sub_T' (hxq.mpr h)) hq_not_T'
      cases hb : xp_b with
      | true => simp [hxq_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hb] using hxT'
        have hqnbT : F.qPrev ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
        have h1 : k.cq = true := (hcq hqnbT).resolve_right hq_not_pre
        simp [hxq_f, h1]
    · have hEq : SqM = ∅ := by simp [SqM, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪
        (SsPrev ∪ (SrCur ∪ (StPrev ∪ (SsM ∪ (SpM ∪ SqM))))) := by
    intro u hu
    rw [Finset.mem_inter, Finset.mem_union] at hu
    obtain ⟨huNb, huCh | huPre'⟩ := hu
    · by_cases hup : u ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hup⟩)
      · have hpair : u ∈ extractPbCharged F S.sM leave_s ∧ u ∉ Sfl := by
          by_cases hL : leave_s = true
          · have hs : u ∈ extractPbCharged F S.sM true \ insOpt S.sM ∅ := by
              simpa [PrepayExtractPbStep.nextFrontier, hL] using huCh
            simpa [Sfl, hL] using Finset.mem_sdiff.mp hs
          · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
            simp only [Sfl, hLf, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true]
            simpa [PrepayExtractPbStep.nextFrontier, hLf] using huCh
        obtain ⟨huCh1, huNotSfl⟩ := hpair
        unfold extractPbCharged at huCh1
        rcases Finset.mem_insert.mp huCh1 with rfl | hu1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SpM, huNb, hup]))))))
        · rcases Finset.mem_insert.mp hu1 with rfl | hu2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SqM, huNb, hup]))))))
          · rcases mem_insOpt_ew.mp hu2 with ht | hu3
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (by simp [StPrev, ht, huNb, hup]))))
            · rcases mem_insOpt_ew.mp hu3 with hs | hu4
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup]))
              · rcases mem_insOpt_ew.mp hu4 with hr | hu5
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup])))
                · cases hL : leave_s with
                  | true =>
                    simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu5
                    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu5, huNotSfl⟩)⟩)
                  | false =>
                    simp only [hL, Bool.not_false, ↓reduceIte] at hu5
                    rcases mem_insOpt_ew.mp hu5 with hsm | huOld
                    · by_cases huc : u ∈ F.charged
                      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huc, huNotSfl⟩)⟩)
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsM, hL, hsm, huNb, hup, huc])))))
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huOld, huNotSfl⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ huPre'⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) +
      (SsPrev.card : Int) + (SrCur.card : Int) + (StPrev.card : Int) +
      (SsM.card : Int) + (SpM.card : Int) + (SqM.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) (SsPrev ∪ (SrCur ∪ (StPrev ∪ (SsM ∪ (SpM ∪ SqM)))))
    have c2 := Finset.card_union_le SsPrev (SrCur ∪ (StPrev ∪ (SsM ∪ (SpM ∪ SqM))))
    have c3 := Finset.card_union_le SrCur (StPrev ∪ (SsM ∪ (SpM ∪ SqM)))
    have c4 := Finset.card_union_le StPrev (SsM ∪ (SpM ∪ SqM))
    have c5 := Finset.card_union_le SsM (SpM ∪ SqM)
    have c6 := Finset.card_union_le SpM SqM
    exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card + SsPrev.card + SrCur.card + StPrev.card + SsM.card + SpM.card + SqM.card)
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp_b then 1 else 0) := by
    cases hb : xp_b with
    | false => simp [T', hb]
    | true => simp [T', hb, Finset.card_insert_of_notMem hpB_not_T]
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, hT'_cs, fun _ h => (by cases h), ?_⟩
  have hres2 : res.2 =
      v +
      (if s_Mm1_op && k.cs then W_N else 0) +
      (if r_M_op && k.cr then W_N else 0) +
      (if s_M_close && sM_cov then W_N else 0) +
      (if t_Mm1_ex && !k.xt && k.ct then W_N else 0) +
      (if xp_b then W_S else 0) +
      (if !k.xp && (k.cp || xp_b) then W_N else 0) +
      (if !k.xq && (k.cq || xp_b) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_bound : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if s_Mm1_op && k.cs then (1 : Int) else 0) +
      (if r_M_op && k.cr then 1 else 0) +
      (if s_M_close && sM_cov then 1 else 0) +
      (if t_Mm1_ex && !k.xt && k.ct then 1 else 0) +
      (if !k.xp && (k.cp || xp_b) then 1 else 0) +
      (if !k.xq && (k.cq || xp_b) then 1 else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_bound hWN
  rw [bool_if_mul_ew (s_Mm1_op && k.cs) W_N,
      bool_if_mul_ew (r_M_op && k.cr) W_N,
      bool_if_mul_ew (s_M_close && sM_cov) W_N,
      bool_if_mul_ew (t_Mm1_ex && !k.xt && k.ct) W_N,
      bool_if_mul_ew xp_b W_S,
      bool_if_mul_ew (!k.xp && (k.cp || xp_b)) W_N,
      bool_if_mul_ew (!k.xq && (k.cq || xp_b)) W_N]
  linarith

/-- Prepay-aware soundness of `extractRunToFrontier` with `preSet` swap `Sw`. -/
theorem soundDP13_extractRunToFrontier_preSet_prepay {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {anchor pending : Finset Plane}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat} {d : DP10}
    (S : PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (pEnd : Plane) (Sw : Finset Plane) (hSw_sub : Sw ⊆ S.nextFrontier.charged)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ S.nextFrontier.proc)
    (hpE_not_ch : pEnd ∉ S.nextFrontier.charged)
    (hpE_ne_qB : pEnd ≠ S.qB)
    (hpE_ne_sM : ∀ u, S.nextFrontier.sCur = some u → u ≠ pEnd)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpE_ext : (unitNbs M.X pEnd ∩ (S.nextFrontier.charged \ Sw)).card ≤ end_ext)
    (hpE_no_sM : ∀ u, S.nextFrontier.sCur = some u → dist pEnd u ≠ 1)
    (hd : PrefixPrepay.SoundDP10Pre F anchor pending d) :
    SoundDP13
      { proc := insert pEnd S.nextFrontier.proc
        hproc_sub := Finset.insert_subset hpE_X S.nextFrontier.hproc_sub
        charged := insert S.pB (S.nextFrontier.charged \ Sw)
        hcharged_sub := Finset.insert_subset (S.nextFrontier.hproc_sub S.nextFrontier.hp_mem)
          (Finset.sdiff_subset.trans S.nextFrontier.hcharged_sub)
        pCur := pEnd
        hp_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), fun h => hpE_not_ch (Finset.mem_sdiff.mp h).1⟩
        qCur := some S.qB
        sCur := S.nextFrontier.sCur
        hq_sub := fun q hq => by
          cases hq
          refine ⟨S.hqB_X, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, S.hqB_fresh.1⟩
          · rw [Finset.mem_insert]; push Not
            exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem),
              fun h => (S.nextFrontier.hq_sub S.qB rfl).2.2 (Finset.mem_sdiff.mp h).1⟩
        hs_sub := fun u hu => by
          have hs := S.nextFrontier.hs_sub u hu
          refine ⟨hs.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
          · rw [Finset.mem_insert]; push Not
            exact ⟨fun h => hs.2.1 (h ▸ S.nextFrontier.hp_mem),
              fun h => hs.2.2 (Finset.mem_sdiff.mp h).1⟩
        hqs_ne := fun q u hq hu => S.nextFrontier.hqs_ne q u hq hu
        preSet := Sw }
      (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d) :=
  SoundDP13.stepPbToEnd_preSet pEnd S.qB Sw hSw_sub end_ext rfl hpE_X hpE_not_proc hpE_not_ch hpE_ne_qB
    hpE_ne_sM hpE_only_pB hpE_ext hpE_no_sM (soundDP13_extractRunToPb_prepay S hd)

/-- Prepay-aware soundness of `extractRunToM1In`. Notice the strictly weakened `hqB_ext`
condition: when `S.sM = some sm` is not adjacent to `S.qB`, `sm` only needs to be counted
in `EqB` if it is neither already charged nor disjoint from `F.tPrev`. -/
theorem soundM1In_extractRunToM1In_prepay {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {anchor pending : Finset Plane}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool} {d : DP10}
    (S : PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false)
    (pEnd : Plane)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ S.nextFrontier.proc)
    (hpE_not_ch : pEnd ∉ S.nextFrontier.charged)
    (hpE_ne_qB : pEnd ≠ S.qB)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpE_ext : unitNbs M.X pEnd ∩ S.nextFrontier.charged = ∅)
    (hqB_only_qM : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (_hqB_dist_pE : dist S.qB pEnd = 1)
    (hqB_no_closed :
      (∀ s, F.sPrev = some s → dist S.qB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist S.qB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist S.qB t ≠ 1))
    (hqB_ext : st_M_is_3 = false →
      ((unitNbs M.X S.qB ∩ insOpt S.sM F.charged) ∪
        (S.sM.elim ∅ fun sm =>
          if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2)
    (hd : PrefixPrepay.SoundDP10Pre F anchor pending d) :
    SoundM1In
      { proc := insert S.qB (insert pEnd S.nextFrontier.proc)
        hproc_sub := Finset.insert_subset S.hqB_X (Finset.insert_subset hpE_X S.nextFrontier.hproc_sub)
        charged := insert S.pB S.nextFrontier.charged
        hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
        pCur := pEnd
        qSel := S.qB
        hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        hq_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
        hq_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
        hqp_ne := hpE_ne_qB.symm }
      (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d) := by
  classical
  have hA := soundDP13_extractRunToFrontier_preSet_prepay S pEnd ∅ (Finset.empty_subset _)
    hpE_X hpE_not_proc hpE_not_ch hpE_ne_qB (fun _ h => by cases h) hpE_only_pB
    (show (unitNbs M.X pEnd ∩ (S.nextFrontier.charged \ ∅)).card ≤ 0 by rw [Finset.sdiff_empty, hpE_ext]; simp)
    (fun _ h => by cases h) hd
  set dA := extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d
  set scB := extractRunM1BranchBScore M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 d
  have hA_to_M1 : ∀ s', NEG < dA.get s' →
      ({ proc := insert S.qB (insert pEnd S.nextFrontier.proc)
         hproc_sub := Finset.insert_subset S.hqB_X (Finset.insert_subset hpE_X S.nextFrontier.hproc_sub)
         charged := insert S.pB S.nextFrontier.charged
         hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
         pCur := pEnd
         qSel := S.qB
         hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
         hq_mem := Finset.mem_insert_self _ _
         hp_not_ch := by
           rw [Finset.mem_insert]; push Not
           exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
         hq_not_ch := by
           rw [Finset.mem_insert]; push Not
           exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
         hqp_ne := hpE_ne_qB.symm } : M1InFrontier M).Realizes s' (dA.get s') := by
    intro s' hgtA
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, _, _, hsc⟩ := hA s' hgtA
    have hcs_f : s'.cs = false := stepPbToEnd_cs_false_ew (fun s hs => extractRunToPb_cs_false hs) hgtA
    have hqB_not_T : S.qB ∉ T := by
      intro hmem
      rcases Finset.mem_insert.mp (hsub hmem) with heq | hmem2
      · exact hpE_ne_qB heq.symm
      · exact S.hqB_fresh.1 hmem2
    refine ⟨T, pre, hsub.trans (Finset.subset_insert _ _), hpre, hind, hne, hxp, hcp,
      by simp [hqB_not_T, hcs_f], hcq S.qB rfl, ?_⟩
    simpa [Frontier.penScorePre, Finset.sdiff_empty] using hsc
  intro s' hgt
  rw [DPBridge.extractRunToM1In, DP13.get_ofFn] at hgt ⊢
  change NEG < (if s' == .off true true true then max (dA.get s') scB else dA.get s') at hgt
  by_cases hst : (s' == .off true true true) = true
  · simp only [hst, ↓reduceIte] at hgt ⊢
    rcases le_total (dA.get s') scB with hle | hle
    · rw [max_eq_right hle] at hgt ⊢
      have hs'_eq : s' = .off true true true := eq_of_beq hst
      subst hs'_eq
      dsimp only [scB, extractRunM1BranchBScore] at hgt ⊢
      by_cases h3t : st_M_is_3 = true
      · simp [h3t] at hgt
      · have h3 : st_M_is_3 = false := Bool.eq_false_iff.mpr h3t
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
        set s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
        set r_M_op : Bool := has_L_M && !t_Mm1_ex
        let evalKV : State10 × Int → Int := fun kv =>
          let k := kv.1; let v := kv.2
          if v ≤ NEG || k.xq then NEG
          else
            v + (if s_Mm1_op && k.cs then W_N else 0) +
            (if r_M_op && k.cr then W_N else 0) +
            (if t_Mm1_ex && !k.xt && k.ct then W_N else 0) +
            W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
        have hfold_b :
            d.foldl (fun acc kv =>
              let k := kv.1; let v := kv.2
              if v ≤ NEG || k.xq then acc
              else
                let sc_b := v + (if s_Mm1_op && k.cs then W_N else 0) +
                  (if r_M_op && k.cr then W_N else 0) +
                  (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
                let sc_q := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
                max acc sc_q) NEG =
            d.foldl (fun acc kv => max acc (evalKV kv)) NEG := by
          have hgen : ∀ (xs : List (State10 × Int)) (a : Int), NEG ≤ a →
              xs.foldl (fun acc kv =>
                let k := kv.1; let v := kv.2
                if v ≤ NEG || k.xq then acc
                else
                  let sc_b := v + (if s_Mm1_op && k.cs then W_N else 0) +
                    (if r_M_op && k.cr then W_N else 0) +
                    (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
                  let sc_q := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
                  max acc sc_q) a =
              xs.foldl (fun acc kv => max acc (evalKV kv)) a := by
            intro xs; induction xs with
            | nil => intro a _; rfl
            | cons hd tl ih =>
              intro a ha; simp only [List.foldl_cons]
              by_cases hg : (hd.2 ≤ NEG || hd.1.xq) = true
              · have h1 : evalKV hd = NEG := by dsimp only [evalKV]; rw [hg]; rfl
                simp only [hg, ↓reduceIte, h1, max_eq_left ha]
                exact ih a ha
              · have hgf : (hd.2 ≤ NEG || hd.1.xq) = false := Bool.eq_false_iff.mpr hg
                simp only [hgf, Bool.false_eq_true, ↓reduceIte, evalKV]
                exact ih _ (le_trans ha (le_max_left _ _))
          exact hgen d NEG (le_refl _)
        rw [hfold_b] at hgt ⊢
        obtain ⟨⟨k, v⟩, hkv, hkv_eq⟩ := exists_eq_foldl_max_of_gt d evalKV NEG hgt
        rw [← hkv_eq] at hgt ⊢
        dsimp only [evalKV] at hgt ⊢
        have hguard : (v ≤ NEG || k.xq) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hgt
        simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
        obtain ⟨hv_not_le, hxq_f⟩ := hguard
        have hv_gt : NEG < v := lt_of_not_ge hv_not_le
        obtain ⟨T, pre, hsub, hpre, hind, _, _, hxp, hxq, hxt, hcp, _, hct, hcs, hcr, _, hpaid, hsc⟩ :=
          hd (k, v) hkv hv_gt
        let T' : Finset Plane := insert S.qB T
        let pre' : Finset Plane := pre \ T'
        have hqB_not_Fproc : S.qB ∉ F.proc := fun h => S.hqB_fresh.1 (Finset.mem_insert_of_mem h)
        have hqB_not_T : S.qB ∉ T := fun h => hqB_not_Fproc (hsub h)
        have hT_sub_T' : T ⊆ T' := Finset.subset_insert _ _
        have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
          intro u hu; rw [Finset.mem_sdiff] at hu
          obtain ⟨huX, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp (hpre hu.1)
          exact Finset.mem_filter.mpr ⟨huX, hu.2, x, hT_sub_T' hxT, hdxu⟩
        have hT'_sub : T' ⊆ insert S.qB (insert pEnd S.nextFrontier.proc) :=
          Finset.insert_subset_insert S.qB (hsub.trans (fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          simp only [T', Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
          · exact hxy rfl
          · have hyq := hqB_only_qM y (hsub hyT) (by rw [dist_comm]; exact hd1)
            have := hxq.mp (hyq ▸ hyT); simp [hxq_f] at this
          · have hxq' := hqB_only_qM x (hsub hxT) hd1
            have := hxq.mp (hxq' ▸ hxT); simp [hxq_f] at this
          · exact hind hxT hyT hxy hd1
        have hpE_not_T' : pEnd ∉ T' := by
          rw [Finset.mem_insert]; push Not
          exact ⟨hpE_ne_qB, fun h => hpE_not_proc (Finset.mem_insert_of_mem (hsub h))⟩
        have hxT_of_no_qB : ∀ u, dist S.qB u ≠ 1 → u ∈ openNbPlane M.X T' → u ∈ openNbPlane M.X T := by
          intro u hne' hnb
          obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb
          rcases Finset.mem_insert.mp hxT' with rfl | hxT
          · exact absurd hdxu hne'
          · exact Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let EqB : Finset Plane :=
          (unitNbs M.X S.qB ∩ insOpt S.sM F.charged) ∪
            (S.sM.elim ∅ fun sm =>
              if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
              then ∅ else {sm})
        let SsPrev : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let SrCur : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let StPrev : Finset Plane := F.tPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let SpM : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hSsPrev_le : (SsPrev.card : Int) ≤ if s_Mm1_op && k.cs then 1 else 0 := by
          cases hs : F.sPrev with
          | none => simp only [SsPrev, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : s_Mm1_op = true := by dsimp only [s_Mm1_op]; rw [← S.hs_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SsPrev = {u} := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hunbT := hxT_of_no_qB u (hqB_no_closed.1 u hs) hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
              have h1 : k.cs = true := (hcs u hs hunbT).resolve_right hu_not_pre
              simp [hop, h1]
            · have hEq : SsPrev = ∅ := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSrCur_le : (SrCur.card : Int) ≤ if r_M_op && k.cr then 1 else 0 := by
          cases hr : F.rCur with
          | none => simp only [SrCur, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : r_M_op = true := by dsimp only [r_M_op]; rw [← S.hr_eq, hr]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SrCur = {u} := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hunbT := hxT_of_no_qB u (hqB_no_closed.2.1 u hr) hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
              have h1 : k.cr = true := (hcr u hr hunbT).resolve_right hu_not_pre
              simp [hop, h1]
            · have hEq : SrCur = ∅ := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hStPrev_le : (StPrev.card : Int) ≤ if t_Mm1_ex && !k.xt && k.ct then 1 else 0 := by
          cases ht : F.tPrev with
          | none => simp only [StPrev, ht, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : t_Mm1_ex = true := S.ht_eq (by rw [ht]; rfl)
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : StPrev = {u} := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hunbT := hxT_of_no_qB u (hqB_no_closed.2.2 u ht) hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
              have hxt_f : k.xt = false := by
                cases h : k.xt with
                | false => rfl
                | true => exact absurd ((hxt u ht).mpr h) (Finset.mem_filter.mp hunbT).2.1
              have h1 : k.ct = true := (hct u ht hunbT).resolve_right hu_not_pre
              simp [hop, hxt_f, h1]
            · have hEq : StPrev = ∅ := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSpM_le : (SpM.card : Int) ≤ if !k.xp && k.cp then 1 else 0 := by
          by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
          · have hEq : SpM = {F.pPrev} := by simp [SpM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            have hp_not_qB : dist S.qB F.pPrev ≠ 1 := fun hd1 =>
              F.hpq_ne (hqB_only_qM F.pPrev F.hp_mem (by rw [dist_comm]; exact hd1))
            have hpnbT := hxT_of_no_qB F.pPrev hp_not_qB hnb.1
            have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
            have hxp_f : k.xp = false := by
              cases h : k.xp with | false => rfl | true => exact absurd (hxp.mpr h) (Finset.mem_filter.mp hpnbT).2.1
            have h1 : k.cp = true := (hcp hpnbT).resolve_right hp_not_pre
            simp [hxp_f, h1]
          · have hEq : SpM = ∅ := by simp [SpM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hsub_all : openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (EqB ∪ ({S.pB} ∪ ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM)))))) := by
          intro u hu
          rw [Finset.mem_inter, Finset.mem_union] at hu
          obtain ⟨huNb, huCh | huPre'⟩ := hu
          · by_cases hup : u ∈ pre'
            · have huPre : u ∈ pre := (Finset.mem_sdiff.mp hup).1
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre huPre, Finset.mem_union_right _ huPre⟩)
            · rcases Finset.mem_insert.mp huCh with rfl | huCh1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
              · change u ∈ extractPbCharged F S.sM false at huCh1
                unfold extractPbCharged at huCh1
                rcases Finset.mem_insert.mp huCh1 with rfl | hu1
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (by simp [SpM, huNb, hup])))))))
                · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
                  · rcases mem_insOpt_ew.mp hu2 with ht | hu3
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_left _ (by simp [StPrev, ht, huNb, hup])))))))
                    · rcases mem_insOpt_ew.mp hu3 with hs | hu4
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup])))))
                      · rcases mem_insOpt_ew.mp hu4 with hr | hu5
                        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_right _ (Finset.mem_union_right _
                              (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup]))))))
                        · simp only [Bool.not_false, ↓reduceIte] at hu5
                          obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp huNb
                          rcases Finset.mem_insert.mp hxT' with rfl | hxT
                          · exact Finset.mem_union_right _ (Finset.mem_union_left _
                              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hdxu⟩, hu5⟩)))
                          · rcases mem_insOpt_ew.mp hu5 with hsm | huOld
                            · rcases (S.hsM_spec u hsm).2.2.2 x (hsub hxT) hdxu with rfl | ⟨_, htx⟩ | huChF | ⟨hxAnc, huPend⟩
                              · exact absurd (hxq.mp hxT) (by simp [hxq_f])
                              · by_cases hdq : dist S.qB u = 1
                                · exact Finset.mem_union_right _ (Finset.mem_union_left _
                                    (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hdq⟩, hu5⟩)))
                                · by_cases huc : u ∈ F.charged
                                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                                      ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩,
                                       Finset.mem_union_left _ huc⟩)
                                  · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
                                    have hnot : ¬ (dist S.qB u = 1 ∨ u ∈ F.charged ∨ ∀ t0, F.tPrev = some t0 → dist t0 u ≠ 1) := by
                                      push Not; exact ⟨hdq, huc, x, htx, hdxu⟩
                                    simp [hsm, hnot]
                              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                                  ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩,
                                   Finset.mem_union_left _ huChF⟩)
                              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                                  ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩,
                                   Finset.mem_union_right _ (hpaid x hxT hxAnc u huPend hdxu)⟩)
                            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                                ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩,
                                 Finset.mem_union_left _ huOld⟩)
          · have huPre : u ∈ pre := (Finset.mem_sdiff.mp huPre').1
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre huPre, Finset.mem_union_right _ huPre⟩)
        have hEqB_le : (EqB.card : Int) ≤ 2 := by exact_mod_cast hqB_ext h3
        have hcard_all : ((openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre')).card : Int) ≤
            ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + 4 +
            (if s_Mm1_op && k.cs then (1 : Int) else 0) +
            (if r_M_op && k.cr then 1 else 0) +
            (if t_Mm1_ex && !k.xt && k.ct then 1 else 0) +
            (if !k.xp && k.cp then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (EqB ∪ ({S.pB} ∪ ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM))))))
          have c2 := Finset.card_union_le EqB ({S.pB} ∪ ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM)))))
          have c3 := Finset.card_union_le ({S.pB} : Finset Plane) ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM))))
          have c4 := Finset.card_union_le ({F.qPrev} : Finset Plane) (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM)))
          have c5 := Finset.card_union_le SsPrev (SrCur ∪ (StPrev ∪ SpM))
          have c6 := Finset.card_union_le SrCur (StPrev ∪ SpM)
          have c7 := Finset.card_union_le StPrev SpM
          have hp1 : ({S.pB} : Finset Plane).card = 1 := Finset.card_singleton _
          have hq1 : ({F.qPrev} : Finset Plane).card = 1 := Finset.card_singleton _
          have hci : ((openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (EqB.card : Int) + 1 + 1 +
              (SsPrev.card : Int) + (SrCur.card : Int) + (StPrev.card : Int) + (SpM.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + EqB.card + 1 + 1 + SsPrev.card + SrCur.card + StPrev.card + SpM.card)
          linarith
        have hT'_card : (T'.card : Int) = (T.card : Int) + 1 := by
          simp [T', Finset.card_insert_of_notMem hqB_not_T]
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, fun _ => Finset.insert_nonempty _ _,
          by simp [hpE_not_T', State13.xp], fun _ => Or.inl rfl,
          by simp [T', State13.cs], fun _ => Or.inl rfl, ?_⟩
        simp only [RunFrontier.penScorePre] at hsc
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        rw [bool_if_mul_ew (s_Mm1_op && k.cs) W_N,
            bool_if_mul_ew (r_M_op && k.cr) W_N,
            bool_if_mul_ew (t_Mm1_ex && !k.xt && k.ct) W_N,
            bool_if_mul_ew (!k.xp && k.cp) W_N]
        linarith
    · rw [max_eq_left hle] at hgt ⊢
      exact hA_to_M1 s' hgt
  · have hstf : (s' == .off true true true) = false := Bool.eq_false_iff.mpr hst
    simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
    exact hA_to_M1 s' hgt

/-- Prepay-aware soundness of `DPCorner.extractRunToOpen6` on `PrefixPrepay.SoundDP10Pre`
(NO `effectiveLast` normalization!). -/
theorem soundDP6_extractRunToOpen6_prepay {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {anchor pending : Finset Plane}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool} {d : DP10}
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = true → t_km2_ex = true)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 →
        x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged ∨ (x ∈ anchor ∧ u ∈ pending)))
    (hd : PrefixPrepay.SoundDP10Pre F anchor pending d) :
    SoundDP6
      ({ proc := F.proc
         hproc_sub := F.hproc_sub
         charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
         hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
           (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
             (fun s hs => (F.hs_sub s hs).1))
           (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
         pM := F.pPrev
         hpM_mem := F.hp_mem
         hpM_not_ch := fun h => notMem_insOpt
           (notMem_insOpt
             (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
             (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
           (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
         qM := some F.qPrev
         hqM_spec := fun q hq => by
           cases hq
           refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
           intro h
           exact notMem_insOpt
             (notMem_insOpt
               (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
               (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
             (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
         sM := sM
         hsM_spec := fun u hu => by
           have hs := hsM_spec u hu
           exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
             fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ } :
        Open6Frontier M false)
      (DPCorner.extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d) := by
  classical
  set s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
  set r_km1_op : Bool := has_L_km1 && !t_km2_ex
  let F' : Open6Frontier M false :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
      hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
        (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
          (fun s hs => (F.hs_sub s hs).1))
        (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
      pM := F.pPrev
      hpM_mem := F.hp_mem
      hpM_not_ch := fun h => notMem_insOpt
        (notMem_insOpt
          (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
          (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
        (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
      qM := some F.qPrev
      hqM_spec := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
        intro h
        exact notMem_insOpt
          (notMem_insOpt
            (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
            (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
          (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
      sM := sM
      hsM_spec := fun u hu => by
        have hs := hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
          fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ }
  have hstep : ∀ (xs : DP10) (acc : DP6), PrefixPrepay.SoundDP10Pre F anchor pending xs → SoundDP6 F' acc →
      SoundDP6 F' (xs.foldl (fun acc kv =>
        let k := kv.1; let sc_p := kv.2
        if sc_p ≤ NEG then acc
        else
          let sc : Int :=
            sc_p +
            (if s_km2_op && k.cs then W_N else 0) +
            (if r_km1_op && k.cr then W_N else 0) +
            (if t_km2_ex && !k.xt && k.ct then W_N else 0)
          let cs_raw : Bool := has_R_km1 && (k.xq || k.xt)
          let k6 : Open6State := DP6.norm
            { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
          DP6.insertMax k6 sc acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons hd_kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
      rcases hd_kv with ⟨k, sc_p⟩
      by_cases hle : sc_p ≤ NEG
      · simp [hle]; exact hacc
      · simp only [hle, ↓reduceIte]
        apply SoundDP6.insertMax hacc
        intro _
        have hgt0 : NEG < sc_p := lt_of_not_ge hle
        obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, _, hpaid, hsc⟩ :=
          hxs (k, sc_p) (List.mem_cons_self ..) hgt0
        let Sfl : Finset Plane := insOpt sM ∅
        let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
        have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
        let SsPrev : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅)
        let SrCur : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅)
        let StPrev : Finset Plane := F.tPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅)
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hSs_le : (SsPrev.card : Int) ≤ if s_km2_op && k.cs then 1 else 0 := by
          cases hs : F.sPrev with
          | none => simp only [SsPrev, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : s_km2_op = true := by rw [← hs_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
            · have hEq : SsPrev = {u} := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have h1 : k.cs = true := (hcs u hs hnb.1).resolve_right hnb.2
              simp [hop, h1]
            · have hEq : SsPrev = ∅ := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSr_le : (SrCur.card : Int) ≤ if r_km1_op && k.cr then 1 else 0 := by
          cases hr : F.rCur with
          | none => simp only [SrCur, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : r_km1_op = true := by rw [← hr_eq, hr]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
            · have hEq : SrCur = {u} := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have h1 : k.cr = true := (hcr u hr hnb.1).resolve_right hnb.2
              simp [hop, h1]
            · have hEq : SrCur = ∅ := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSt_le : (StPrev.card : Int) ≤ if t_km2_ex && !k.xt && k.ct then 1 else 0 := by
          cases ht : F.tPrev with
          | none => simp only [StPrev, ht, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : t_km2_ex = true := ht_eq (by rw [ht]; rfl)
            by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
            · have hEq : StPrev = {u} := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hxt_f : k.xt = false := by
                cases h : k.xt with
                | false => rfl
                | true => exact absurd ((hxt u ht).mpr h) (Finset.mem_filter.mp hnb.1).2.1
              have h1 : k.ct = true := (hct u ht hnb.1).resolve_right hnb.2
              simp [hop, hxt_f, h1]
            · have hEq : StPrev = ∅ := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hsub_all : openNbPlane M.X T ∩ (F'.charged ∪ pre_sw) ⊆
            (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ (SsPrev ∪ (SrCur ∪ StPrev)) := by
          intro u hu
          rw [Finset.mem_inter, Finset.mem_union] at hu
          obtain ⟨huNb, huCh | huPre⟩ := hu
          · by_cases hup : u ∈ pre
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hup⟩)
            · have huCh1 : u ∈ insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) :=
                (Finset.mem_sdiff.mp huCh).1
              rcases mem_insOpt_ew.mp huCh1 with ht | hu1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [StPrev, ht, huNb, hup])))
              · rcases mem_insOpt_ew.mp hu1 with hs | hu2
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup]))
                · rcases mem_insOpt_ew.mp hu2 with hr | hc
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup])))
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ hc⟩)
          · rcases Finset.mem_union.mp huPre with hp | hsw
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hp⟩)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_inter.mp (Finset.mem_inter.mp hsw).2).1⟩)
        have hcard_all : ((openNbPlane M.X T ∩ (F'.charged ∪ pre_sw)).card : Int) ≤
            ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
            (if s_km2_op && k.cs then (1 : Int) else 0) +
            (if r_km1_op && k.cr then 1 else 0) +
            (if t_km2_ex && !k.xt && k.ct then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) (SsPrev ∪ (SrCur ∪ StPrev))
          have c2 := Finset.card_union_le SsPrev (SrCur ∪ StPrev)
          have c3 := Finset.card_union_le SrCur StPrev
          have hci : ((openNbPlane M.X T ∩ (F'.charged ∪ pre_sw)).card : Int) ≤
              ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
              (SsPrev.card : Int) + (SrCur.card : Int) + (StPrev.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T ∩ (F'.charged ∪ pre_sw)).card ≤
              (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + SsPrev.card + SrCur.card + StPrev.card)
          linarith
        refine ⟨T, pre_sw, hsub, hpre_sw_sub, hind, hne, hxp, ?_, (fun _ q hq => by cases hq; exact hxq),
          (fun h => by cases h), ?_, ?_, ?_⟩
        · intro hnb
          have hxp_f : k.xp = false := by
            cases h : k.xp with | false => rfl | true => exact absurd (hxp.mpr h) (Finset.mem_filter.mp hnb).2.1
          exact (hcp hnb).imp (by simp [DP6.norm, hxp_f]) (fun hp => Finset.mem_union_left _ hp)
        · intro q hq hnb; cases hq
          have hxq_f : k.xq = false := by
            cases h : k.xq with | false => rfl | true => exact absurd (hxq.mpr h) (Finset.mem_filter.mp hnb).2.1
          exact (hcq hnb).imp (by simp [DP6.norm, hxq_f]) (fun hp => Finset.mem_union_left _ hp)
        · intro u hu hnb
          have hRM : has_R_km1 = true := by change sM = some u at hu; rw [← hsM_eq, hu]; rfl
          obtain ⟨_, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp hnb
          rcases (hsM_spec u hu).2.2 x (hsub hxT) hdxu with rfl | htx | huCh | ⟨hxAnc, huPend⟩
          · left; have h1 : k.xq = true := hxq.mp hxT; simp [DP6.norm, hRM, h1]
          · left; have h1 : k.xt = true := (hxt x htx).mp hxT; simp [DP6.norm, hRM, h1]
          · right
            have hu' : sM = some u := hu
            have huSfl : u ∈ Sfl := by unfold Sfl; simp [insOpt, hu']
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnb, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩)
          · right
            exact Finset.mem_union_left _ (hpaid x hxT hxAnc u huPend hdxu)
        · simp only [Open6Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
          have hWN : W_N ≤ 0 := by decide
          have hm := mul_le_mul_of_nonpos_left hcard_all hWN
          rw [bool_if_mul_ew (s_km2_op && k.cs) W_N,
              bool_if_mul_ew (r_km1_op && k.cr) W_N,
              bool_if_mul_ew (t_km2_ex && !k.xt && k.ct) W_N]
          linarith
  exact hstep d [] hd (fun _ h => by cases h)

/-- Pool-lifted prepay-aware clean-run exit to `FrontierCov` with `preSet` swap `Sw`,
collapsing `PrefixPrepay.Coverage` to exact `FrontierCov` whenever every pending vertex
is already in `F.charged ∪ runDeferred F ∪ insOpt S.sM ∅`. -/
theorem outer_extractRunToFrontier_prepay_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {anchor pending : Finset Plane} {P : List DP10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    (hcov : PrefixPrepay.Coverage C F i pending)
    (hP : PrefixPrepay.SoundPool10Pre F anchor pending P)
    (S : PrepayExtractPbStep F anchor pending M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (hpending_done : pending ⊆ F.charged ∪ runDeferred F ∪ insOpt S.sM ∅)
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ S.nextFrontier.charged)
    (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))))
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hpE_not_proc : C.poly.v (C.poly.next (C.poly.next i)) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (C.poly.next (C.poly.next i)) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (C.poly.next (C.poly.next i)) ≠ S.qB)
    (hpE_ne_sM : ∀ u, S.nextFrontier.sCur = some u → u ≠ C.poly.v (C.poly.next (C.poly.next i)))
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (C.poly.next (C.poly.next i))) = 1 → x = S.pB)
    (hpE_ext : (unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))) ∩ (S.nextFrontier.charged \ Sw)).card ≤ end_ext)
    (hpE_no_sM : ∀ u, S.nextFrontier.sCur = some u → dist (C.poly.v (C.poly.next (C.poly.next i))) u ≠ 1)
    (hrNext_none : F.rNext = none)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB) →
      unitNbs M.X x ⊆ insert (C.poly.v (C.poly.next (C.poly.next i)))
        (insert S.qB (insOpt (if leave_s then S.sM else none) (insert S.pB S.nextFrontier.charged)))) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (C.poly.next i))) S.nextFrontier.proc ∧
      F'.charged = insert S.pB (S.nextFrontier.charged \ Sw) ∧
      F'.pCur = C.poly.v (C.poly.next (C.poly.next i)) ∧
      F'.qCur = some S.qB ∧
      F'.sCur = (if leave_s then S.sM else none) ∧
      F'.preSet = Sw ∧
      FrontierCov C F' (C.poly.next (C.poly.next i)) ∧
      SoundPool13 F' (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext P) := by
  classical
  let iEnd := C.poly.next (C.poly.next i)
  let pEnd := C.poly.v iEnd
  let F' : Frontier M :=
    { proc := insert pEnd S.nextFrontier.proc
      hproc_sub := Finset.insert_subset (C.mem_X iEnd) S.nextFrontier.hproc_sub
      charged := insert S.pB (S.nextFrontier.charged \ Sw)
      hcharged_sub := Finset.insert_subset (S.nextFrontier.hproc_sub S.nextFrontier.hp_mem)
        (Finset.sdiff_subset.trans S.nextFrontier.hcharged_sub)
      pCur := pEnd
      hp_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpE_not_proc (by change pEnd ∈ S.nextFrontier.proc; rw [h]; exact S.nextFrontier.hp_mem),
          fun h => hpE_not_ch (Finset.mem_sdiff.mp h).1⟩
      qCur := some S.qB
      sCur := S.nextFrontier.sCur
      hq_sub := fun q hq => by
        cases hq
        refine ⟨S.hqB_X, ?_, ?_⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, S.hqB_fresh.1⟩
        · rw [Finset.mem_insert]; push Not
          exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem),
            fun h => (S.nextFrontier.hq_sub S.qB rfl).2.2 (Finset.mem_sdiff.mp h).1⟩
      hs_sub := fun u hu => by
        have hs := S.nextFrontier.hs_sub u hu
        refine ⟨hs.1, ?_, ?_⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
        · rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hs.2.1 (h ▸ S.nextFrontier.hp_mem),
            fun h => hs.2.2 (Finset.mem_sdiff.mp h).1⟩
      hqs_ne := fun q u hq hu => S.nextFrontier.hqs_ne q u hq hu
      preSet := Sw }
  have hch_to_F' : ∀ v ∈ S.nextFrontier.charged, v ∈ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    by_cases hvSw : v ∈ Sw
    · exact Finset.mem_union_right _ hvSw
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, hvSw⟩)))
  have hsub_cov : insert pEnd (insert S.qB (insOpt (if leave_s then S.sM else none) (insert S.pB S.nextFrontier.charged))) ⊆
      F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    simp only [Finset.mem_insert, mem_insOpt_ew] at hv
    rcases hv with rfl | rfl | hs | rfl | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_frontierDeferred_ew F' _).mpr (Or.inl rfl)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_frontierDeferred_ew F' _).mpr (Or.inr (Or.inl rfl))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_frontierDeferred_ew F' _).mpr (Or.inr (Or.inr hs))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · exact hch_to_F' v hc
  have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur (insOpt S.sM F.charged))))) →
      w ∈ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro w hw
    cases hL : leave_s with
    | false =>
      have hw_pb : w ∈ extractPbCharged F S.sM false := by
        simpa [extractPbCharged] using hw
      exact hch_to_F' w (by simpa [PrepayExtractPbStep.nextFrontier, hL] using hw_pb)
    | true =>
      by_cases hws : w ∈ insOpt S.sM ∅
      · rcases mem_insOpt_ew.mp hws with hs | h0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_frontierDeferred_ew F' w).mpr (Or.inr (Or.inr (by simp [F', PrepayExtractPbStep.nextFrontier, hL, hs])))))
        · cases h0
      · have hw_pb : w ∈ extractPbCharged F S.sM true := by
          unfold extractPbCharged
          simp only [Finset.mem_insert, mem_insOpt_ew, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          rcases hw with rfl | rfl | ht | hs | hr | hsm | hc
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ht))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          · exact absurd (mem_insOpt_ew.mpr (Or.inl hsm)) hws
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))
        exact hch_to_F' w (by simpa [PrepayExtractPbStep.nextFrontier, hL] using Finset.mem_sdiff.mpr ⟨hw_pb, hws⟩)
  have hfold_cov : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt S.sM ∅ →
      v ∈ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hcd | hsm
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact hch_old v (by simp [mem_insOpt_ew, hc])
      · rcases (mem_deferred (F := F) (u := v)).mp hd with rfl | rfl | ht | hs | hr | hrn
        · exact hch_old _ (by simp [mem_insOpt_ew])
        · exact hch_old _ (by simp [mem_insOpt_ew])
        · exact hch_old _ (by simp [mem_insOpt_ew, ht])
        · exact hch_old _ (by simp [mem_insOpt_ew, hs])
        · exact hch_old _ (by simp [mem_insOpt_ew, hr])
        · rw [hrNext_none] at hrn; cases hrn
    · rcases mem_insOpt_ew.mp hsm with hs | h0
      · exact hch_old v (by simp [mem_insOpt_ew, hs])
      · cases h0
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, hSw_nb, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hpB_eq]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri_end, hqB_eq⟩
  · intro x hx hne v hv
    have hx1 : x = S.pB ∨ x ∈ F.proc := by
      have hm : x ∈ insert pEnd (insert S.pB F.proc) := hx
      exact Finset.mem_insert.mp ((Finset.mem_insert.mp hm).resolve_left hne)
    rcases hx1 with rfl | hx_old
    · exact hsub_cov (hact_cov S.pB (Or.inr rfl) hv)
    · by_cases hact : runIsActive F x
      · exact hsub_cov (hact_cov x (Or.inl hact) hv)
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hcd | hpend
        · exact hfold_cov v (Finset.mem_union_left _ hcd)
        · exact hfold_cov v (hpending_done hpend)
  · exact soundPool_paretoMap (leB := DP13.leBool)
      (fun _ _ hle hs => SoundDP13.mono_leBool hle hs)
      (fun d hd => soundDP13_extractRunToFrontier_preSet_prepay S pEnd Sw hSw_sub (C.mem_X iEnd)
        hpE_not_proc hpE_not_ch hpE_ne_qB hpE_ne_sM hpE_only_pB hpE_ext hpE_no_sM hd) hP

/-- Pool-lifted prepay-aware clean-run exit into `M1InCov`, collapsing `PrefixPrepay.Coverage`
to exact `M1InCov`. -/
theorem outer_extractRunToM1In_prepay_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {anchor pending : Finset Plane} {P : List DP10}
    (rM1 : Fin (numIntervals C))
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
    (hqB_ext : st_M_is_3 = false →
      ((unitNbs M.X S.qB ∩ insOpt S.sM F.charged) ∪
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
      FM.charged = insert S.pB S.nextFrontier.charged ∧
      FM.pCur = C.poly.v (deg3Idx C rM1) ∧
      FM.qSel = S.qB ∧
      M1InCov C FM (deg3Idx C rM1) ∧
      SoundPoolM1In FM
        (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P) := by
  classical
  have hprev_E : C.poly.prev (deg3Idx C rM1) = C.poly.next i := by rw [hrM1_idx, C.poly.prev_next]
  have hd_pBpE : dist (C.poly.v (C.poly.next i)) (C.poly.v (deg3Idx C rM1)) = 1 := by
    have := C.edge_dist_one (C.poly.next i); rwa [← hrM1_idx] at this
  have hqB_dist_pE : dist S.qB (C.poly.v (deg3Idx C rM1)) = 1 := by
    rw [hqB_eq, dist_comm]; exact (qInt_dists hd_pBpE).2
  let FM : M1InFrontier M :=
    { proc := insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc)
      hproc_sub := Finset.insert_subset S.hqB_X
        (Finset.insert_subset (C.mem_X (deg3Idx C rM1)) S.nextFrontier.hproc_sub)
      charged := insert S.pB S.nextFrontier.charged
      hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
      pCur := C.poly.v (deg3Idx C rM1)
      qSel := S.qB
      hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      hq_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
      hq_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
      hqp_ne := hpE_ne_qB.symm }
  have hPM : SoundPoolM1In FM
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P) :=
    soundPool_paretoMap (leB := DP13.leBool)
      (fun _ _ hle hs => SoundM1In.mono_leBool hle hs)
      (fun d hd => soundM1In_extractRunToM1In_prepay S (C.poly.v (deg3Idx C rM1)) (C.mem_X (deg3Idx C rM1))
        hpE_not_proc hpE_not_ch hpE_ne_qB hpE_only_pB hpE_ext hqB_only_qM hqB_dist_pE
        hqB_no_closed hqB_ext hd) hP
  have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev
      (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur (insOpt S.sM F.charged))))) → w ∈ FM.charged := by
    intro w hw
    refine Finset.mem_insert_of_mem ?_
    change w ∈ extractPbCharged F S.sM false
    simpa [extractPbCharged] using hw
  have hfold_cov : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt S.sM ∅ →
      v ∈ insert FM.pCur (insert FM.qSel FM.charged) ∪ unitNbs M.X FM.pCur := by
    intro v hv
    have hmem_ch : v ∈ FM.charged := by
      rcases Finset.mem_union.mp hv with hcd | hsm
      · rcases Finset.mem_union.mp hcd with hc | hd
        · exact hch_old v (by simp [mem_insOpt_ew, hc])
        · rcases (mem_deferred (F := F) (u := v)).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact hch_old _ (by simp [mem_insOpt_ew])
          · exact hch_old _ (by simp [mem_insOpt_ew])
          · exact hch_old _ (by simp [mem_insOpt_ew, ht])
          · exact hch_old _ (by simp [mem_insOpt_ew, hs])
          · exact hch_old _ (by simp [mem_insOpt_ew, hr])
          · rw [hrNext_none] at hrn; cases hrn
      · rcases mem_insOpt_ew.mp hsm with hs | h0
        · exact hch_old v (by simp [mem_insOpt_ew, hs])
        · cases h0
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem_ch))
  refine ⟨FM, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, ?_⟩, hPM⟩
  · rw [hprev_E, ← hpB_eq]; exact Finset.mem_insert_self _ _
  · rw [hprev_E]; exact ⟨htri_end, hqB_eq⟩
  · intro x hx hne v hv
    have hx_cases : x = S.qB ∨ x = S.pB ∨ x ∈ F.proc := by
      have hm : x ∈ insert S.qB (insert FM.pCur (insert S.pB F.proc)) := hx
      rcases Finset.mem_insert.mp hm with rfl | hm1
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hm1 with h | hm2
        · exact absurd h hne
        · exact Or.inr (Finset.mem_insert.mp hm2)
    rcases hx_cases with rfl | rfl | hx_old
    · exact hact_cov S.qB (Or.inr (Or.inr rfl)) hv
    · exact hact_cov S.pB (Or.inr (Or.inl rfl)) hv
    · by_cases hact : runIsActive F x
      · exact hact_cov x (Or.inl hact) hv
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hcd | hpend
        · exact hfold_cov v (Finset.mem_union_left _ hcd)
        · exact hfold_cov v (hpending_done hpend)

/-- Pool-lifted prepay-aware exit to `Open6Frontier M false` (NO `effectiveLast` normalization!).
When `pending ⊆ F.charged ∪ runDeferred F ∪ insOpt sM ∅`, `PrefixPrepay.Coverage` collapses to
exact `Open6Cov`. -/
theorem outer_extractRunToOpen6_prepay_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {anchor pending : Finset Plane} {P : List DP10}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    (hcov : PrefixPrepay.Coverage C F i pending)
    (hP : PrefixPrepay.SoundPool10Pre F anchor pending P)
    (sM : Option Plane)
    (hpending_done : pending ⊆ F.charged ∪ runDeferred F ∪ insOpt sM ∅)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = true → t_km2_ex = true)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 →
        x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged ∨ (x ∈ anchor ∧ u ∈ pending)))
    (hrNext_none : F.rNext = none)
    (htPrev_cov : ∀ t, F.tPrev = some t →
      unitNbs M.X t ⊆ insert F.pPrev (insert F.qPrev (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))))) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = F.pPrev ∧ F'.qM = some F.qPrev ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' i ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P) := by
  classical
  let F' : Open6Frontier M false :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
      hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
        (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
          (fun s hs => (F.hs_sub s hs).1))
        (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
      pM := F.pPrev
      hpM_mem := F.hp_mem
      hpM_not_ch := fun h => notMem_insOpt
        (notMem_insOpt
          (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
          (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
        (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
      qM := some F.qPrev
      hqM_spec := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
        intro h
        exact notMem_insOpt
          (notMem_insOpt
            (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
            (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
          (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
      sM := sM
      hsM_spec := fun u hu => by
        have hs := hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
          fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ }
  have hmem_def : ∀ v, v ∈ open6Deferred F' ↔ v = F.pPrev ∨ v = F.qPrev ∨ sM = some v := by
    intro v; unfold open6Deferred; simp [F', mem_insOpt_ew, eq_comm]
  have hlift : ∀ v, v ∈ insert F.pPrev (insert F.qPrev (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged))))) →
      v ∈ F'.charged ∪ open6Deferred F' := by
    intro v hv
    simp only [Finset.mem_insert, mem_insOpt_ew] at hv
    rcases hv with rfl | rfl | hsm | hch
    · exact Finset.mem_union_right _ ((hmem_def _).mpr (Or.inl rfl))
    · exact Finset.mem_union_right _ ((hmem_def _).mpr (Or.inr (Or.inl rfl)))
    · exact Finset.mem_union_right _ ((hmem_def _).mpr (Or.inr (Or.inr hsm)))
    · by_cases hs : sM = some v
      · exact Finset.mem_union_right _ ((hmem_def _).mpr (Or.inr (Or.inr hs)))
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · simp only [mem_insOpt_ew]; exact hch
        · intro h; rcases mem_insOpt_ew.mp h with h1 | h2
          · exact hs h1
          · exact Finset.notMem_empty _ h2
  have hfold : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ → v ∈ F'.charged ∪ open6Deferred F' := by
    intro v hv
    rcases Finset.mem_union.mp hv with hcd | hsm
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact hlift v (by simp [mem_insOpt_ew, hc])
      · rcases (mem_deferred (F := F) (u := v)).mp hd with rfl | rfl | ht | hs | hr | hrn
        · exact hlift _ (by simp [mem_insOpt_ew])
        · exact hlift _ (by simp [mem_insOpt_ew])
        · exact hlift _ (by simp [mem_insOpt_ew, ht])
        · exact hlift _ (by simp [mem_insOpt_ew, hs])
        · exact hlift _ (by simp [mem_insOpt_ew, hr])
        · rw [hrNext_none] at hrn; cases hrn
    · rcases mem_insOpt_ew.mp hsm with hs | h0
      · exact hlift v (by simp [mem_insOpt_ew, hs])
      · cases h0
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ⟨hcov.hpPrev, ?_, ?_⟩, ?_⟩
  · refine Finset.mem_sdiff.mpr ⟨by simp [mem_insOpt_ew, hcov.hpPrev2_ch], ?_⟩
    intro h
    rcases mem_insOpt_ew.mp h with hs | h0
    · exact (hsM_spec _ hs).2.1 hcov.hpPrev2_proc
    · exact Finset.notMem_empty _ h0
  · intro x hx hxnp hxnq v hv
    by_cases hxt : F.tPrev = some x
    · exact hlift v (htPrev_cov x hxt hv)
    · have hna : ¬ runIsActive F x := by
        rintro (rfl | rfl | ht)
        · exact hxnp rfl
        · exact hxnq rfl
        · exact hxt ht
      rcases Finset.mem_union.mp (hcov.hcov_inner x hx hna hv) with hcd | hpend
      · exact hfold v (Finset.mem_union_left _ hcd)
      · exact hfold v (hpending_done hpend)
  · exact soundPool_paretoMap (leB := DP6.leBool)
      (fun _ _ hle hs => SoundDP6.mono_leBool hle hs)
      (fun d hd => soundDP6_extractRunToOpen6_prepay sM hs_eq hr_eq ht_eq hsM_eq hsM_spec hd) hP

/-! ## Section 3: Exact `v10` Clean-Run Window Invariant, M1 Anchored-Ledger Entry & Unified Execution -/

/-- Every merged apex on a clean strip belongs to `entryPending C r`. -/
theorem mergedApex_mem_entryPending {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 3 ≤ intLen C r) (hm : MergedAt C r j) :
    mergedApex C r j ∈ entryPending C r := by
  classical
  have hR := v10RightSlot_merge hS hj hend hm
  have hU := v10RightSlot_mem hS hj (by omega) hR
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, by omega⟩,
    Finset.mem_inter.mpr ⟨mem_insOpt_ew.mpr (Or.inr (mem_insOpt_ew.mpr (Or.inl hR))), hU⟩⟩, ?_⟩
  intro hL
  rcases mem_insOpt_ew.mp hL with hL | h0
  · by_cases hj1 : j = 1
    · subst hj1
      exact v10LeftSlot_not_next hS (by omega) hend hL (OuterV10Geom.mergedApex_dist_right C r 1)
    · have hU1 := v10LeftSlot_mem hS (by omega) (by omega) hL
      exact (upper_far_q_right hS (j := 1) (k := j + 1) (by omega) (by omega) (by omega) (by omega) hU1).2.1
        (by rw [dist_comm]; exact OuterV10Geom.mergedApex_dist_right C r j)
  · exact Finset.notMem_empty _ h0

/-- No vertex in `entryPending C r` is adjacent to the boundary apex `ivQ C r 0`.
This lets the M1 anchored ledger add `ivQ C r 0` to `anchor` with zero extra prepayment cost. -/
theorem entryPending_not_adj_q0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {u : Plane} (hu : u ∈ entryPending C r) : dist (ivQ C r 0) u ≠ 1 := by
  classical
  obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hu
  by_cases hj1 : j = 1
  · subst hj1
    have hslot := entryPending_upper_slots hS (j := 1) le_rfl hend hu hU
    rcases mem_insOpt_ew.mp hslot with hL | hR
    · exact False.elim ((Finset.mem_sdiff.mp hu).2 (mem_insOpt_ew.mpr (Or.inl hL)))
    · rcases mem_insOpt_ew.mp hR with hR | h0
      · simpa using v10RightSlot_not_prev hS (j := 1) le_rfl hend hR
      · exact False.elim (Finset.notMem_empty _ h0)
  · exact (upper_far_q_left hS (k := 0) hj hjD (by omega) hU).2.1

/-- At the final interior column `m = intLen C r - 2`, no pending vertex remains. -/
theorem pendingFrom_end_empty {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hend : 3 ≤ intLen C r) :
    pendingFrom C r (intLen C r - 2) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hE, hnot⟩ := mem_pendingFrom.mp hu
  obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hE
  exact hnot j hj (by omega) hU

/-- Any right slot `v10RightSlot C r j` (`1 ≤ j, j + 2 ≤ intLen C r`) belongs to `entryPending C r`. -/
theorem v10RightSlot_mem_entryPending {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : v10RightSlot C r j = some u) :
    u ∈ entryPending C r := by
  classical
  by_cases hj1 : j = 1
  · subst hj1; exact entryPending_right hS hend hu
  · have hU := v10RightSlot_mem hS hj hend hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, by omega⟩,
      Finset.mem_inter.mpr ⟨mem_insOpt_ew.mpr (Or.inr (mem_insOpt_ew.mpr (Or.inl hu))), hU⟩⟩, ?_⟩
    intro hL
    rcases mem_insOpt_ew.mp hL with hL | h0
    · have hU1 := v10LeftSlot_mem hS le_rfl (by omega) hL
      by_cases hj2 : j = 2
      · subst hj2
        have hq1 : dist (ivQ C r 1) u = 1 := by
          rw [v10Upper_eq (by omega : 1 ≤ 1)] at hU1
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU1).1).2
        exact v10RightSlot_not_prev hS (j := 2) (by omega) hend hu hq1
      · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS le_rfl (by omega : 1 + 2 ≤ j) hend) hU1 hU
    · exact Finset.notMem_empty _ h0

/-- At column `1`, every vertex in `entryPending C r \ pendingFrom C r 1` is `v10RightSlot C r 1`. -/
theorem entryPending_diff_pendingFrom_init {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {u : Plane} (hu : u ∈ entryPending C r) (hnot : u ∉ pendingFrom C r 1) :
    v10RightSlot C r 1 = some u := by
  classical
  have hU : u ∈ v10Upper C r 1 := by
    by_contra hn
    apply hnot
    refine mem_pendingFrom.mpr ⟨hu, fun i hi hi1 => ?_⟩
    have hi_eq : i = 1 := by omega
    rwa [hi_eq]
  have hslot := entryPending_upper_slots hS (j := 1) le_rfl hend hu hU
  rcases mem_insOpt_ew.mp hslot with hL | hR
  · exact False.elim ((Finset.mem_sdiff.mp hu).2 (mem_insOpt_ew.mpr (Or.inl hL)))
  · rcases mem_insOpt_ew.mp hR with hR | h0
    · exact hR
    · exact False.elim (Finset.notMem_empty _ h0)

/-- Upper column sets are disjoint from any reserved set `Wx` separated from `ivQ C r j`. -/
theorem v10Upper_disjoint_of_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {Wx : Finset Plane} {j : ℕ} (hj : 1 ≤ j)
    (hsep : ∀ y ∈ Wx, dist (ivQ C r j) y ≠ 1) :
    Disjoint (v10Upper C r j) Wx := by
  classical
  refine Finset.disjoint_left.mpr fun u hu hy => ?_
  rw [v10Upper_eq hj] at hu
  exact hsep u hy (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2

/-- **Clean-Run Window Coverage, Complement, Ownership-Support & Reservation Invariant (`RunWinInv`).**
Paired with `OuterV10ExecRun.RunReady` / `RunTerminal`, this carries full complement coverage,
closed-vertex charging, arbitrary external `U`-reservation separation, and exact `entryPending`
closure through every interior and terminal clean-run step. -/
structure RunWinInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) (Wx U anchor : Finset Plane)
    (F : RunFrontier M) : Prop where
  hm_pos : 1 ≤ m
  hm_end : m + 2 ≤ E
  hE_le : E ≤ intLen C r
  hcov : PrefixPrepay.Coverage C F (intVert C r m) (entryPending C r)
  hcompl : RunCompl F (Wx ∪ runFutureSet C r E m ∪ U ∪ entryPending C r)
  hq0_ch : ivQ C r 0 ∈ F.charged
  hq1_anchor : ivQ C r 1 ∉ anchor ∧ ∀ x ∈ anchor, dist x (ivQ C r 1) = 1 → x = ivQ C r 0
  hWx_ch : ∀ y ∈ Wx, y ∉ F.charged
  hU_disj : Disjoint F.proc U
  hU_ch : ∀ u ∈ U, u ∉ F.charged
  hU_def : Disjoint U (runDeferred F)
  hclosed_ch : ∀ x ∈ F.proc, ¬ runIsActive F x → x ∉ anchor → x ∈ F.charged
  hpending_cov : ∀ u ∈ entryPending C r, u ∉ pendingFrom C r m →
    u ∈ F.charged ∪ runDeferred F ∪ insOpt (v10RightSlot C r m) ∅

/-- Restoring `v10Upper C r m` via `chargePrepaid` (used for `effectiveLast` on `.st1R`)
preserves `RunWinInv` and closes `hpending_cov` into `G.charged ∪ runDeferred G`. -/
theorem RunWinInv.chargePrepaid_singleRight {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U anchor : Finset Plane} {F : RunFrontier M}
    (hS : CleanStrip C r) (W : RunWinInv C r E m Wx U anchor F)
    (hdef : Disjoint (v10Upper C r m) (runDeferred F))
    (hWx : Disjoint (v10Upper C r m) Wx)
    (hU : Disjoint (v10Upper C r m) U) :
    let G := chargePrepaid F (v10Upper C r m) (fun _ hu => apexUpper_mem_X hu) hdef
    RunWinInv C r E m Wx U anchor G ∧
    (∀ u ∈ entryPending C r, u ∉ pendingFrom C r m → u ∈ G.charged ∪ runDeferred G) := by
  classical
  let A := v10Upper C r m
  have hX : A ⊆ M.X := fun _ hu => apexUpper_mem_X hu
  let G := chargePrepaid F A hX hdef
  have hdef_eq : runDeferred G = runDeferred F := rfl
  have hact_eq : ∀ x, runIsActive G x ↔ runIsActive F x := fun _ => Iff.rfl
  have hcovG : PrefixPrepay.Coverage C G (intVert C r m) (entryPending C r) :=
    ⟨W.hcov.hpPrev, W.hcov.hpPrev2_proc, Finset.mem_union_left _ W.hcov.hpPrev2_ch,
      fun x hx hna u hu => by
        rcases Finset.mem_union.mp (W.hcov.hcov_inner x hx hna hu) with hcd | hp
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
        · exact Finset.mem_union_right _ hp⟩
  have hcomplG : RunCompl G (Wx ∪ runFutureSet C r E m ∪ U ∪ entryPending C r) := by
    intro v hvX hvW hvP
    rcases Finset.mem_union.mp (W.hcompl v hvX hvW hvP) with hc | hd
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    · exact Finset.mem_union_right _ hd
  have hpend : ∀ u ∈ entryPending C r, u ∉ pendingFrom C r m → u ∈ G.charged ∪ runDeferred G := by
    intro u hu hnot
    rcases Finset.mem_union.mp (W.hpending_cov u hu hnot) with hcd | hR
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
      · exact Finset.mem_union_right _ hd
    · rcases mem_insOpt_ew.mp hR with hR | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (v10RightSlot_mem hS W.hm_pos (by have := W.hm_end; have := W.hE_le; omega) hR))
      · exact False.elim (Finset.notMem_empty _ h0)
  refine ⟨⟨W.hm_pos, W.hm_end, W.hE_le, hcovG, hcomplG,
    Finset.mem_union_left _ W.hq0_ch, W.hq1_anchor,
    fun y hy hc => (Finset.mem_union.mp hc).elim (W.hWx_ch y hy) (fun ha => Finset.disjoint_left.mp hWx ha hy),
    W.hU_disj,
    fun u hu hc => (Finset.mem_union.mp hc).elim (W.hU_ch u hu) (fun ha => Finset.disjoint_left.mp hU ha hu),
    W.hU_def,
    fun x hx hna hxa => Finset.mem_union_left _ (W.hclosed_ch x hx hna hxa),
    fun u hu hnot => Finset.mem_union_left _ (hpend u hu hnot)⟩, hpend⟩

/-- Separation of an arbitrary external reserved set `U` from a clean strip up to column `E`. -/
structure RunUSep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E : ℕ) (U : Finset Plane) : Prop where
  hX : U ⊆ M.X
  hp : ∀ u ∈ U, ∀ j, j ≤ E → ivP C r j ≠ u
  hq : ∀ u ∈ U, ∀ j, j < E → ivQ C r j ≠ u
  hq_adj : ∀ u ∈ U, ∀ j, j + 2 ≤ E → dist (ivQ C r j) u ≠ 1
  ht : ∀ u ∈ U, ∀ j, 1 ≤ j → j + 3 ≤ E → MergedAt C r j →
    mergedApex C r j ≠ u ∧ dist (mergedApex C r j) u ≠ 1
  hupper : ∀ u ∈ U, ∀ j, 1 ≤ j → j + 2 ≤ intLen C r → u ∉ v10Upper C r j

theorem runUSep_empty {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E : ℕ) : RunUSep C r E ∅ :=
  ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- Separation of `Wx` from a clean strip up to column `E` (matching `cleanWx` via
`window_cleanWx_sep_all` and `merged_far_cleanWx`). -/
structure RunWxSep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E : ℕ) (Wx : Finset Plane) : Prop where
  hp : ∀ y ∈ Wx, ∀ j, j ≤ E → ivP C r j ≠ y
  hq : ∀ y ∈ Wx, ∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y
  ht : ∀ y ∈ Wx, ∀ j, 1 ≤ j → j + 3 ≤ E → MergedAt C r j →
    dist (mergedApex C r j) y ≠ 1 ∧ mergedApex C r j ≠ y

theorem runWxSep_cleanWx {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t)) :
    RunWxSep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t) := by
  have hall := window_cleanWx_sep_all hg hcf ht hnm1 (fun j hj => hS.htri j (by omega))
  refine ⟨fun y hy => (hall y hy).2, fun y hy => (hall y hy).1,
    fun y hy j _ hjD hm => merged_far_cleanWx hg hcf ht hnm1 hhasT hS j hjD hm y hy⟩

/-- Helper: any vertex in `F.charged ∪ runDeferred F` advances into
`G.charged ∪ runDeferred G ∪ pendingFrom C r (m + 1)` across a column step whose charged set
contains `(colNextCharged F (columnMerged C r m) closeNow \ colFlanks ...) \ pendingFrom C r (m + 1)`. -/
private lemma runWin_step_advance_core {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U anchor initialCharged base : Finset Plane}
    {F G : RunFrontier M}
    (hS : CleanStrip C r) (hE : m + 3 ≤ E)
    (H : RunReady C r anchor initialCharged base m F)
    (Esep : RunEntrySeparation C r anchor initialCharged)
    (W : RunWinInv C r E m Wx U anchor F)
    (hWx : RunWxSep C r E Wx) (hU : RunUSep C r E U)
    (hproc : G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m))
    (hp : G.pPrev = ivP C r (m + 1)) (hq : G.qPrev = ivQ C r (m + 1))
    (closeNow : Bool)
    (ht : G.tPrev = if closeNow then none else columnMerged C r m)
    (hs : G.sPrev = columnRightOpen C r m) (hr : G.rCur = columnLeftOpen C r m)
    (hrn_upper : ∀ u, G.rNext = some u → u ∈ v10Upper C r (m + 2) ∧ m + 2 + 2 ≤ intLen C r)
    (hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u)
    (hch_sub : G.charged ⊆ colNextCharged F (columnMerged C r m) closeNow ∪ v10Upper C r (m + 1))
    (hch_sup : ∀ u ∈ colNextCharged F (columnMerged C r m) closeNow,
      u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ pendingFrom C r (m + 1) → u ∈ G.charged) :
    RunWinInv C r E (m + 1) Wx U anchor G := by
  classical
  have hm1 : 1 ≤ m := W.hm_pos
  have hED : E ≤ intLen C r := W.hE_le
  have hsub_proc : F.proc ⊆ G.proc := by
    intro x hx; rw [hproc]; simp [colNextProc, mem_insOpt_ew, hx]
  have ht_mem_G : ∀ u, columnMerged C r m = some u → u ∈ G.proc := by
    intro u hu; rw [hproc]; simp [colNextProc, mem_insOpt_ew, hu]
  -- Every flank of `G` is in `runDeferred G`, and none of them is in `G.proc` or `Wx` or `U`.
  have hs_mem_upper : ∀ u, G.sPrev = some u → u ∈ v10Upper C r m := by
    intro u hu; rw [hs] at hu; unfold columnRightOpen at hu
    split at hu
    · cases hu
    · exact v10RightSlot_mem hS hm1 (by omega) hu
  have hr_mem_upper : ∀ u, G.rCur = some u → u ∈ v10Upper C r (m + 1) := by
    intro u hu; rw [hr] at hu; unfold columnLeftOpen at hu
    split at hu
    · cases hu
    · exact v10LeftSlot_mem hS (by omega) (by omega) hu
  have hfl_not_proc : ∀ u, u ∈ colFlanks G.sPrev G.rCur G.rNext → u ∉ G.proc := by
    intro u hu
    unfold colFlanks at hu
    simp only [mem_insOpt_ew, Finset.notMem_empty, or_false] at hu
    rcases hu with h1 | h1 | h1
    · exact (G.hs_sub u h1).2.1
    · exact (G.hr_sub u h1).2.1
    · exact (G.hrn_sub u h1).2.1
  -- Transport `colNextCharged` into `G.charged ∪ runDeferred G ∪ pendingFrom C r (m + 1)`.
  have hnext_cov : ∀ v, v ∈ colNextCharged F (columnMerged C r m) closeNow →
      v ∈ G.charged ∪ runDeferred G ∪ pendingFrom C r (m + 1) := by
    intro v hv
    by_cases hfl : v ∈ colFlanks G.sPrev G.rCur G.rNext
    · unfold colFlanks at hfl
      simp only [mem_insOpt_ew, Finset.notMem_empty, or_false] at hfl
      rcases hfl with h1 | h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1)))))))
    · by_cases hpnd : v ∈ pendingFrom C r (m + 1)
      · exact Finset.mem_union_right _ hpnd
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup v hv hfl hpnd))
  have hbase_mem : ∀ v, v ∈ F.charged ∪ runDeferred F →
      v ∈ G.charged ∪ runDeferred G ∪ pendingFrom C r (m + 1) := by
    intro v hv
    have hch_lift : ∀ w, w ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
        (insert F.pPrev (insert F.qPrev F.charged)))) →
        w ∈ colNextCharged F (columnMerged C r m) closeNow := by
      intro w hw; unfold colNextCharged
      cases closeNow <;> simp [mem_insOpt_ew, hw]
    rcases Finset.mem_union.mp hv with hc | hd
    · exact hnext_cov v (hch_lift v (by simp [mem_insOpt_ew, hc]))
    · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
      · exact hnext_cov _ (hch_lift _ (by simp [mem_insOpt_ew]))
      · exact hnext_cov _ (hch_lift _ (by simp [mem_insOpt_ew]))
      · exact hnext_cov _ (hch_lift _ (by simp [mem_insOpt_ew, ht0]))
      · exact hnext_cov _ (hch_lift _ (by simp [mem_insOpt_ew, hs0]))
      · exact hnext_cov _ (hch_lift _ (by simp [mem_insOpt_ew, hr0]))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrNext_carry v hrn0))))))))
  have hbase_cov : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ entryPending C r →
      v ∈ G.charged ∪ runDeferred G ∪ entryPending C r := by
    intro v hv
    rcases Finset.mem_union.mp hv with hcd | hpnd
    · rcases Finset.mem_union.mp (hbase_mem v hcd) with hcd' | hp'
      · exact Finset.mem_union_left _ hcd'
      · exact Finset.mem_union_right _ (pendingFrom_subset (m + 1) hp')
    · exact Finset.mem_union_right _ hpnd
  -- Coverage of active vertices of `F` and closed `columnMerged C r m`.
  have hmem_F_ch_or_def : ∀ v ∈ M.X, v ∉ Wx → v ∉ runFutureSet C r E m → v ∉ U →
      v ∉ entryPending C r → v ∉ F.proc → v ∈ G.charged ∪ runDeferred G ∪ entryPending C r := by
    intro v hvX hvW hvF hvU hvE hvP
    refine hbase_cov v (Finset.mem_union_left _ (W.hcompl v hvX ?_ hvP))
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hvW, hvF⟩, hvU⟩, hvE⟩
  have hnb_pPrev : unitNbs M.X F.pPrev ⊆ G.charged ∪ runDeferred G ∪ entryPending C r := by
    intro v hv
    have hpm : F.pPrev = ivP C r m := H.hp
    have hm_sub : m = m - 1 + 1 := by omega
    have hpv : C.poly.prev (intVert C r m) = intVert C r (m - 1) := by
      conv_lhs => rw [hm_sub]
      exact prev_intVert_succ C r (m - 1)
    have hnb' : unitNbs M.X (ivP C r m) = {ivP C r (m - 1), ivP C r (m + 1), ivQ C r (m - 1), ivQ C r m} := by
      have hh := (deg4_tri_tri_unitNbs C (intVert C r m) (hS.hdeg m hm1 (by omega))
        (by rw [hpv]; exact hS.htri (m - 1) (by omega))
        (hS.htri m (by omega))).2.2.2.2.2.2.2
      rw [hpv, next_intVert] at hh
      simpa only [ivP, ivQ, show m - 1 + 1 = m by omega] using hh
    rw [hpm, hnb'] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have hp2 : ivP C r (m - 1) ∈ F.charged := by
        have hch := W.hcov.hpPrev2_ch
        rw [hpv] at hch
        exact hch
      exact hbase_cov _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp2))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inl hp.symm)))
    · by_cases hm_eq1 : m = 1
      · subst hm_eq1
        exact hbase_cov _ (Finset.mem_union_left _ (Finset.mem_union_left _ W.hq0_ch))
      · have hq_in : ivQ C r (m - 1) ∈ F.charged ∪ runDeferred F := by
          by_cases hact : runIsActive F (ivQ C r (m - 1))
          · exact Finset.mem_union_right _ (by
              rcases hact with h1 | h1 | h1
              · exact (mem_deferred (F := F)).mpr (Or.inl h1)
              · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl h1))
              · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl h1))))
          · by_cases hproc' : ivQ C r (m - 1) ∈ F.proc
            · have hna : ivQ C r (m - 1) ∉ anchor := by
                have h2 : 2 ≤ m - 1 ∨ m - 1 = 1 := by omega
                rcases h2 with h2 | h1
                · exact (Esep.q (m - 1) h2 (by omega)).1
                · rw [h1]; exact W.hq1_anchor.1
              exact Finset.mem_union_left _ (W.hclosed_ch _ hproc' hact hna)
            · refine W.hcompl _ (ivQ_mem_X C r (hS.htri (m - 1) (by omega))) ?_ hproc'
              simp only [Finset.mem_union, not_or]
              refine ⟨⟨⟨fun hW => (hWx.hq _ hW (m - 1) (by omega)).2 rfl,
                fun hF => ?_⟩, fun hUu => hU.hq _ hUu (m - 1) (by omega) rfl⟩,
                fun hE' => ?_⟩
              · rcases ((mem_runFutureSet_iff C r E m).mp hF).2 with ⟨k, hk1, hk2, he⟩ | ⟨k, hk1, hk2, he⟩
                · by_cases heq : k = m
                  · rw [heq] at he
                    have hd := (ivQ_dists C r (m - 1)).2
                    rw [show m - 1 + 1 = m by omega, he, dist_self] at hd; exact zero_ne_one hd
                  · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m - 1) (j₂ := k) (by omega) (by omega)).2.2 he
                · exact (interval_q_q_dist_gt_one C r hS.hT (j₁ := m - 1) (j₂ := k) (by omega) (by omega)).2.2 he
              · obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper _ hE'
                exact upper_ne_q hS hj hjD (by omega) hU' rfl
        exact hbase_cov _ (Finset.mem_union_left _ hq_in)
    · exact hbase_cov _ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((mem_deferred (F := F)).mpr (Or.inr (Or.inl H.hq.symm)))))
  have hnb_qPrev : unitNbs M.X F.qPrev ⊆ G.charged ∪ runDeferred G ∪ entryPending C r := by
    intro v hv
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hdv : dist (ivQ C r m) v = 1 := by rw [← H.hq]; exact (Finset.mem_filter.mp hv).2
    by_cases hvE : v ∈ entryPending C r
    · exact Finset.mem_union_right _ hvE
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.hq v hvW m (by omega)).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim (hU.hq_adj v hvU m (by omega) hdv)
    by_cases hvF : v ∈ runFutureSet C r E m
    · rcases ((mem_runFutureSet_iff C r E m).mp hvF).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
      · by_cases hk : k = m + 1
        · subst hk; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inl hp.symm)))
        · exact False.elim ((interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := k) (by omega) (by omega)).2.1 hdv)
      · by_cases hk : k = m + 1
        · subst hk; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inl hq.symm))))
        · exact False.elim ((interval_q_q_dist_gt_one C r hS.hT (j₁ := m) (j₂ := k) (by omega) (by omega)).2.1 hdv)
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact hbase_cov v (Finset.mem_union_left _ (Finset.mem_union_right _ (by
          rcases hact with h1 | h1 | h1
          · exact (mem_deferred (F := F)).mpr (Or.inl h1)
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl h1))
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl h1))))))
      · by_cases hvA : v ∈ anchor
        · by_cases hm_eq1 : m = 1
          · have hvq0 : v = ivQ C r 0 := W.hq1_anchor.2 v hvA (by rw [dist_comm, ← hm_eq1]; exact hdv)
            exact hbase_cov v (Finset.mem_union_left _ (Finset.mem_union_left _ (hvq0 ▸ W.hq0_ch)))
          · exact False.elim ((Esep.q m (by omega) (by omega)).2.2 v hvA (by rw [dist_comm]; exact hdv))
        · exact hbase_cov v (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA)))
    · exact hmem_F_ch_or_def v hvX hvW hvF hvU hvE hvP
  have hnb_merged : ∀ {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hmt : MergedAt C r j),
      unitNbs M.X (mergedApex C r j) ⊆ G.charged ∪ runDeferred G ∪ entryPending C r := by
    intro j hj hjm hmt v hv
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hdv : dist (mergedApex C r j) v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvE : v ∈ entryPending C r
    · exact Finset.mem_union_right _ hvE
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.ht v hvW j hj (by omega) hmt).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim ((hU.ht v hvU j hj (by omega) hmt).2 hdv)
    by_cases hvF : v ∈ runFutureSet C r E m
    · rcases ((mem_runFutureSet_iff C r E m).mp hvF).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
      · by_cases hkj : k = j + 1
        · subst hkj
          have heq : j = m := by omega
          subst heq
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inl hp.symm)))
        · exact False.elim ((merged_far_p hS (j := j) (i := k) (by omega) (by omega) hmt).1 hdv)
      · by_cases hkj : k = j + 1
        · subst hkj
          have heq : j = m := by omega
          subst heq
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inl hq.symm))))
        · exact False.elim ((merged_far_q hS (j := j) (i := k) (by omega) (by omega) hmt).1 hdv)
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact hbase_cov v (Finset.mem_union_left _ (Finset.mem_union_right _ (by
          rcases hact with h1 | h1 | h1
          · exact (mem_deferred (F := F)).mpr (Or.inl h1)
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl h1))
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl h1))))))
      · by_cases hvA : v ∈ anchor
        · exact False.elim ((Esep.t j hj (by omega) hmt).2.2 v hvA (by rw [dist_comm]; exact hdv))
        · exact hbase_cov v (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA)))
    · exact hmem_F_ch_or_def v hvX hvW hvF hvU hvE hvP
  have hpPrev_not_fl : F.pPrev ∉ colFlanks G.sPrev G.rCur G.rNext :=
    fun h => hfl_not_proc _ h (hsub_proc F.hp_mem)
  have hpPrev_not_pnd : F.pPrev ∉ pendingFrom C r (m + 1) := by
    rw [H.hp]; exact fun h => pendingFrom_not_p hS (by omega) h rfl
  have hcovG : PrefixPrepay.Coverage C G (intVert C r (m + 1)) (entryPending C r) := by
    refine ⟨hp, ?_, ?_, ?_⟩
    · show C.poly.v (C.poly.prev (intVert C r (m + 1))) ∈ G.proc
      rw [prev_intVert_succ]
      exact hsub_proc (show ivP C r m ∈ F.proc by rw [← H.hp]; exact F.hp_mem)
    · show C.poly.v (C.poly.prev (intVert C r (m + 1))) ∈ G.charged
      rw [prev_intVert_succ]
      show ivP C r m ∈ G.charged
      rw [← H.hp]
      apply hch_sup _ _ hpPrev_not_fl hpPrev_not_pnd
      unfold colNextCharged; cases closeNow <;> simp [mem_insOpt_ew]
    · intro x hx hna v hv
      rw [hproc] at hx
      simp only [colNextProc, Finset.mem_insert, mem_insOpt_ew] at hx
      rcases hx with rfl | rfl | htc | hx_old
      · exact absurd (Or.inl hp.symm) hna
      · exact absurd (Or.inr (Or.inl hq.symm)) hna
      · have hcl : closeNow = true := by
          cases hc : closeNow with
          | true => rfl
          | false => exact absurd (Or.inr (Or.inr (by simp [ht, hc, htc]))) hna
        obtain ⟨hmt, rfl⟩ := columnMerged_some.mp htc
        exact hnb_merged hm1 le_rfl hmt hv
      · by_cases hact : runIsActive F x
        · rcases hact with rfl | rfl | ht0
          · exact hnb_pPrev hv
          · exact hnb_qPrev hv
          · obtain ⟨hm2, hmt, rfl⟩ := H.provenance hm1 x ht0
            exact hnb_merged (by omega) (by omega) hmt hv
        · exact hbase_cov v (W.hcov.hcov_inner x hx_old hact hv)
  have hcomplG : RunCompl G (Wx ∪ runFutureSet C r E (m + 1) ∪ U ∪ entryPending C r) := by
    intro v hvX hvW hvP
    have hnotW : v ∉ Wx := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hnotF1 : v ∉ runFutureSet C r E (m + 1) := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hnotU : v ∉ U := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotE : v ∉ entryPending C r := fun h => hvW (Finset.mem_union_right _ h)
    have hnotF : v ∉ runFutureSet C r E m := by
      intro hF
      rcases ((mem_runFutureSet_iff C r E m).mp hF).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
      · by_cases hk : k = m + 1
        · subst hk; exact hvP (by rw [hproc]; simp [colNextProc])
        · exact hnotF1 (ivP_mem_runFutureSet C r (by omega) hk2)
      · by_cases hk : k = m + 1
        · subst hk; exact hvP (by rw [hproc]; simp [colNextProc])
        · exact hnotF1 (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri k (by omega)))
    have hnotP : v ∉ F.proc := fun h => hvP (hsub_proc h)
    rcases Finset.mem_union.mp (hbase_mem v (W.hcompl v hvX (by simp [hnotW, hnotF, hnotU, hnotE]) hnotP)) with hcd | hp'
    · exact hcd
    · exact absurd (pendingFrom_subset (m + 1) hp') hnotE
  have hq0G : ivQ C r 0 ∈ G.charged := by
    apply hch_sup
    · unfold colNextCharged; cases closeNow <;> simp [mem_insOpt_ew, W.hq0_ch]
    · unfold colFlanks; simp only [mem_insOpt_ew, Finset.notMem_empty, or_false, not_or]
      refine ⟨fun h => upper_ne_q hS hm1 (by omega) (by omega) (hs_mem_upper _ h) rfl,
        fun h => upper_ne_q hS (by omega) (by omega) (by omega) (hr_mem_upper _ h) rfl,
        fun h => by obtain ⟨hU2, hm2⟩ := hrn_upper _ h; exact upper_ne_q hS (by omega) hm2 (by omega) hU2 rfl⟩
    · exact fun h => pendingFrom_not_q hS (by omega) h rfl
  have hWx_not_ch_base : ∀ y ∈ Wx, y ∉ colNextCharged F (columnMerged C r m) closeNow := by
    intro y hy hc
    have hbase_not : y ∉ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
        (insert F.pPrev (insert F.qPrev F.charged)))) := by
      simp only [mem_insOpt_ew, Finset.mem_insert, not_or]
      refine ⟨fun hs0 => ?_, fun hr0 => ?_, fun ht0 => ?_, fun hp0 => ?_, fun hq0 => ?_, W.hWx_ch y hy⟩
      · have hh := H.previous_right hS hm1 (by omega) hs0
        exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep (by omega) (fun z hz => (hWx.hq z hz (m - 1) (by omega)).1)) hh.2.2.1 hy
      · have hh := v10LeftSlot_mem hS hm1 (by omega) (H.current_left hm1 hr0)
        exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep hm1 (fun z hz => (hWx.hq z hz m (by omega)).1)) hh hy
      · obtain ⟨hm2, hmt, rfl⟩ := H.provenance hm1 y ht0
        exact (hWx.ht _ hy (m - 1) (by omega) (by omega) hmt).2 rfl
      · exact hWx.hp y hy m (by omega) (H.hp.symm.trans hp0.symm)
      · exact (hWx.hq y hy m (by omega)).2 (H.hq.symm.trans hq0.symm)
    unfold colNextCharged at hc
    cases hcl : closeNow with
    | false => simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hc; exact hbase_not hc
    | true =>
      simp only [hcl, ↓reduceIte] at hc
      rcases mem_insOpt_ew.mp hc with htc | hb
      · obtain ⟨hmt, rfl⟩ := columnMerged_some.mp htc
        exact (hWx.ht _ hy m hm1 (by omega) hmt).2 rfl
      · exact hbase_not hb
  have hWxG : ∀ y ∈ Wx, y ∉ G.charged := by
    intro y hy hc
    rcases Finset.mem_union.mp (hch_sub hc) with h1 | h2
    · exact hWx_not_ch_base y hy h1
    · exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep (by omega) (fun z hz => (hWx.hq z hz (m + 1) (by omega)).1)) h2 hy
  have hU_disjG : Disjoint G.proc U := by
    refine Finset.disjoint_left.mpr fun x hx hxU => ?_
    rw [hproc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_ew] at hx
    rcases hx with rfl | rfl | htc | hxF
    · exact hU.hp _ hxU (m + 1) (by omega) rfl
    · exact hU.hq _ hxU (m + 1) (by omega) rfl
    · obtain ⟨hmt, rfl⟩ := columnMerged_some.mp htc
      exact (hU.ht _ hxU m hm1 (by omega) hmt).1 rfl
    · exact Finset.disjoint_left.mp W.hU_disj hxF hxU
  have hU_chG : ∀ u ∈ U, u ∉ G.charged := by
    intro u hu hc
    rcases Finset.mem_union.mp (hch_sub hc) with h1 | h2
    · have hbase_not : u ∉ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
          (insert F.pPrev (insert F.qPrev F.charged)))) := by
        simp only [mem_insOpt_ew, Finset.mem_insert, not_or]
        refine ⟨fun hs0 => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inl hs0))))),
          fun hr0 => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0)))))),
          fun ht0 => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl ht0)))),
          fun hp0 => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inl hp0)),
          fun hq0 => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inl hq0))),
          W.hU_ch u hu⟩
      unfold colNextCharged at h1
      cases hcl : closeNow with
      | false => simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h1; exact hbase_not h1
      | true =>
        simp only [hcl, ↓reduceIte] at h1
        rcases mem_insOpt_ew.mp h1 with htc | hb
        · obtain ⟨hmt, rfl⟩ := columnMerged_some.mp htc
          exact (hU.ht _ hu m hm1 (by omega) hmt).1 rfl
        · exact hbase_not hb
    · exact hU.hupper u hu (m + 1) (by omega) (by omega) h2
  have hU_defG : Disjoint U (runDeferred G) := by
    refine Finset.disjoint_left.mpr fun u hu hd => ?_
    rcases (mem_deferred (F := G)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
    · exact hU.hp _ hu (m + 1) (by omega) hp.symm
    · exact hU.hq _ hu (m + 1) (by omega) hq.symm
    · rw [ht] at ht0
      split at ht0
      · cases ht0
      · obtain ⟨hmt, rfl⟩ := columnMerged_some.mp ht0
        exact (hU.ht _ hu m hm1 (by omega) hmt).1 rfl
    · exact hU.hupper u hu m hm1 (by omega) (hs_mem_upper u hs0)
    · exact hU.hupper u hu (m + 1) (by omega) (by omega) (hr_mem_upper u hr0)
    · obtain ⟨hU2, hm2⟩ := hrn_upper u hrn0
      exact hU.hupper u hu (m + 2) (by omega) hm2 hU2
  have hclosedG : ∀ x ∈ G.proc, ¬ runIsActive G x → x ∉ anchor → x ∈ G.charged := by
    intro x hx hna hxa
    have hnot_pnd : x ∉ pendingFrom C r (m + 1) := by
      intro hpnd
      rw [hproc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_ew] at hx
      rcases hx with rfl | rfl | htc | hxF
      · exact pendingFrom_not_p hS (by omega) hpnd rfl
      · exact pendingFrom_not_q hS (by omega) hpnd rfl
      · obtain ⟨hmt, rfl⟩ := columnMerged_some.mp htc
        have hU := v10RightSlot_mem hS hm1 (by omega) (v10RightSlot_merge hS hm1 (by omega) hmt)
        exact Finset.disjoint_left.mp (pendingFrom_disjoint_upper hm1 (by omega : m ≤ m + 1)) hpnd hU
      · exact pendingFrom_not_processed hS (by omega) (fun u hu => (Esep.pending u hu).1) hpnd
          (processedAt_mono (by omega : m ≤ m + 1) (H.hproc x hxF))
    apply hch_sup x _ (fun h => hfl_not_proc x h hx) hnot_pnd
    rw [hproc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_ew] at hx
    rcases hx with rfl | rfl | htc | hxF
    · exact absurd (Or.inl hp.symm) hna
    · exact absurd (Or.inr (Or.inl hq.symm)) hna
    · have hcl : closeNow = true := by
        cases hc : closeNow with
        | true => rfl
        | false => exact absurd (Or.inr (Or.inr (by simp [ht, hc, htc]))) hna
      unfold colNextCharged; simp [hcl, mem_insOpt_ew, htc]
    · have hmem : x ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
        by_cases hact : runIsActive F x
        · rcases hact with rfl | rfl | ht0
          · simp [mem_insOpt_ew]
          · simp [mem_insOpt_ew]
          · simp [mem_insOpt_ew, ht0]
        · simp [mem_insOpt_ew, W.hclosed_ch x hxF hact hxa]
      unfold colNextCharged; cases closeNow <;> simp [mem_insOpt_ew, hmem]
  have hpendG : ∀ u ∈ entryPending C r, u ∉ pendingFrom C r (m + 1) →
      u ∈ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (m + 1)) ∅ := by
    intro u hu hnot1
    by_cases hnot0 : u ∉ pendingFrom C r m
    · rcases Finset.mem_union.mp (W.hpending_cov u hu hnot0) with hcd | hR
      · rcases Finset.mem_union.mp (hbase_mem u hcd) with hcd' | hp1
        · exact Finset.mem_union_left _ hcd'
        · exact absurd hp1 hnot1
      · rcases mem_insOpt_ew.mp hR with hRm | h0
        · by_cases hmt : MergedAt C r m
          · have heq : u = mergedApex C r m := Option.some.inj (hRm.symm.trans (v10RightSlot_merge hS hm1 (by omega) hmt))
            subst heq
            have htc : columnMerged C r m = some (mergedApex C r m) := columnMerged_some.mpr ⟨hmt, rfl⟩
            by_cases hcl : closeNow = true
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ ?_ ?_ hnot1))
              · unfold colNextCharged; simp [hcl, mem_insOpt_ew, htc]
              · exact fun h => hfl_not_proc _ h (ht_mem_G _ htc)
            · have hclf : closeNow = false := Bool.eq_false_iff.mpr hcl
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inl (by simp [ht, hclf, htc]))))))
          · have hsG : G.sPrev = some u := by rw [hs]; simp [columnRightOpen, hmt, hRm]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inl hsG))))))
        · exact False.elim (Finset.notMem_empty _ h0)
    · push Not at hnot0
      have hU : u ∈ v10Upper C r (m + 1) := by
        by_contra hn
        apply hnot1
        refine mem_pendingFrom.mpr ⟨hu, fun i hi hi1 => ?_⟩
        by_cases him : i ≤ m
        · exact (mem_pendingFrom.mp hnot0).2 i hi him
        · have heq : i = m + 1 := by omega
          rwa [heq]
      have hslot := entryPending_upper_slots hS (j := m + 1) (by omega) (by omega) hu hU
      rcases mem_insOpt_ew.mp hslot with hL | hR
      · by_cases hmt : MergedAt C r m
        · have heq : u = mergedApex C r m := Option.some.inj (hL.symm.trans (v10LeftSlot_merge hS (by omega) hmt))
          subst heq
          have htc : columnMerged C r m = some (mergedApex C r m) := columnMerged_some.mpr ⟨hmt, rfl⟩
          by_cases hcl : closeNow = true
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ ?_ ?_ hnot1))
            · unfold colNextCharged; simp [hcl, mem_insOpt_ew, htc]
            · exact fun h => hfl_not_proc _ h (ht_mem_G _ htc)
          · have hclf : closeNow = false := Bool.eq_false_iff.mpr hcl
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inl (by simp [ht, hclf, htc]))))))
        · have hrG : G.rCur = some u := by rw [hr]; simp [columnLeftOpen, hmt, hL]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrG)))))))
      · rcases mem_insOpt_ew.mp hR with hR | h0
        · exact Finset.mem_union_right _ (mem_insOpt_ew.mpr (Or.inl hR))
        · exact False.elim (Finset.notMem_empty _ h0)
  exact ⟨by omega, by omega, hED, hcovG, hcomplG, hq0G, W.hq1_anchor, hWxG, hU_disjG, hU_chG, hU_defG, hclosedG, hpendG⟩

private lemma leftEndpoint_p1_eq_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : ℕ} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .p1 x) : x = C.poly.v (shiftVert C i₀ (aHi - 1)) := by
  cases hx; rfl

private lemma leftEndpoint_q0_eq_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : ℕ} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .q0 x) :
    x = qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)) ∧
    (b.tL = true ∨ b.isAnc = true) := by
  cases hx with | q0 _ htr => exact ⟨rfl, htr⟩

private lemma fut_rightEndpoint_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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

private lemma fut_mem_futureSel_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := fut_rightEndpoint_ew hg ht hnm1 hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt_length nodeGeom ht, kR, le_rfl, hR⟩

private lemma cleanWx_subset_futureSel_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : ℕ} (ht : t < rule.nodes.length) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  rw [hye]
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, next_block_p1 ht hnext⟩

private lemma qLeft_sep_right_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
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
  obtain ⟨i', hi', kL', _, hib', hxL', hmax'⟩ := leftEndpoint_max_rep hg (show b - 2 < b by omega) (by omega) hxL_idx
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
      have heq1 := leftEndpoint_p1_eq_ew hxL''
      obtain ⟨heq2, _⟩ := leftEndpoint_q0_eq_ew hxL
      have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
        have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
      have hd1 := (qInt_dists (C.edge_dist_one (shiftVert C i₀ (off (b - 1) - 1)))).2
      rw [shiftVert_next, show off (b - 1) - 1 + 1 = off (b - 1) by omega, ← heq2] at hd1
      rw [show off b - 1 = off (b - 1) by omega] at heq1
      rw [heq1, dist_self] at hd1; norm_num at hd1
    | q0 =>
      rw [hk'] at hxL''
      obtain ⟨_, htr⟩ := leftEndpoint_q0_eq_ew hxL''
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

/-- **Standard Clean-Run Entry with Full Window Coverage, Complement, Ownership & `U`-Reservation
(`v10_init_fromFrontier_win`):**
Upgrades `v10_init_fromFrontier_ready` by running `outer_complCharge13` before prepayment,
establishing `RunEntrySeparation`, `RunReady`, `RunWinInv`, `OwnedBefore`, and
`AnchoredPrepay.SoundPool10Pre` on `poolInitRunFromFrontier` for an arbitrary separated `U`. -/
theorem v10_init_fromFrontier_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F)
    (U : Finset Plane) (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
    (hU_init : Disjoint F.proc U ∧ (∀ u ∈ U, u ∉ F.charged) ∧ (∀ u ∈ U, F.sCur ≠ some u)) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ F1 : RunFrontier M,
      RunEntrySeparation C r F.proc F1.charged ∧
      RunReady C r F.proc F1.charged F.proc 1 F1 ∧
      RunWinInv C r (intLen C r) 1 (cleanWx C nodeGeom r0 rule t) U F.proc F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre F.proc (entryPending C r) F1 F.proc (pendingFrom C r 1)
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt pool) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set D := intLen C r
  set Wx := cleanWx C nodeGeom r0 rule t
  have hWx : RunWxSep C r D Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length :=
    blockOf_lt_length nodeGeom ht
  have h0 : intVert C r 0 = deg3Idx C r := intVert_zero C r
  have htri0 : isTriEdge M.X C (intVert C r 0) := hS.htri 0 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (h0 ▸ htri0)
  obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) (by rw [h0]; exact deg3Idx_deg C r) htri0
  have hnb0 : unitNbs M.X (ivP C r 0) = {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    have h := hnb0'; rw [next_intVert] at h; exact h
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r D 0 ∪ U)
  have hcov0 : FrontierCov C F (intVert C r 0) := by rw [h0]; exact hpb.hcov
  have hpCurW : unitNbs M.X F.pCur ⊆ W ∪ F.charged ∪ F.deferred := by
    intro v hv
    rw [hcov0.hpCur, hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcov0.hpPrev_ch)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (ivP_mem_runFutureSet C r le_rfl (by omega))))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  obtain ⟨F', hF'p, hF'ch, hF'pc, hF'q, hF's, hF'pre, hcov', hpool', hcompl'⟩ :=
    outer_complCharge13 C hcov0 hpool hpb.hpre_empty W hpCurW
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := by
    intro y hyW hyc hy'
    rw [hF'ch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyW)))
  have hWx_notch : ∀ y ∈ Wx, y ∉ F'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
      (fun hc => Finset.disjoint_left.mp hpb.hdisj hc (cleanWx_subset_futureSel_ew ht hy))
  have hU_notch : ∀ u ∈ U, u ∉ F'.charged := fun u hu =>
    hW_notch u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) (hU_init.2.1 u hu)
  have hfut_notch : ∀ y ∈ runFutureSet C r D 0, y ∉ F'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
      (fun hc => Finset.disjoint_left.mp hpb.hdisj hc (fut_mem_futureSel_ew hg ht hnm1 hy))
  have hP1eq : ivP C r 1 = C.poly.v (C.poly.next (deg3Idx C r)) := by
    rw [← h0, next_intVert]
  have hQ0eq : ivQ C r 0 = qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) := by
    rw [← h0, next_intVert]
  have hhp1 : ivP C r 1 ∉ F'.proc ∧ ivP C r 1 ∉ F'.charged ∧
      ∀ x ∈ F'.proc, dist x (ivP C r 1) = 1 → x = F'.pCur := by
    have h1 := hpb.hpNext_fr
    change C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc ∧
      C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur at h1
    rw [← hP1eq] at h1
    exact ⟨by rw [hF'p]; exact h1.1, hfut_notch _ (ivP_mem_runFutureSet C r le_rfl (by omega)),
      by rw [hF'p, hF'pc]; exact h1.2.2⟩
  have hhq0 : F'.qCur = none → ivQ C r 0 ∉ F'.charged ∧
      ∀ x ∈ F'.proc, dist x (ivQ C r 0) = 1 → x = F'.pCur := by
    intro hqn
    have hq0 := hpb.hqNext_fr ht ht0
    change qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc ∧
      (F.qCur = none → qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged ∧
        ∀ x ∈ F.proc, dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 → x = F.pCur) at hq0
    rw [← hQ0eq] at hq0
    exact ⟨hW_notch _ (Finset.mem_insert_self _ _) (hq0.2 (hF'q ▸ hqn)).1,
      by rw [hF'p, hF'pc]; exact (hq0.2 (hF'q ▸ hqn)).2⟩
  have hhq1 : ivQ C r 1 ∉ F'.charged ∧ ∀ x ∈ F'.proc, dist x (ivQ C r 1) ≠ 1 ∧ x ≠ ivQ C r 1 := by
    have hd := hpb.hdeep hb (ivQ_mem_X C r (hS.htri 1 (by omega)))
      (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by change 1 < intLen C r; omega) (hS.htri 1 (by omega)))
    exact ⟨hfut_notch _ (ivQ_mem_runFutureSet C r le_rfl (by omega) (hS.htri 1 (by omega))),
      fun x hx => by rw [hF'p] at hx; exact ⟨(hd.2 x hx).2.1, (hd.2 x hx).2.2⟩⟩
  let P := entryPending C r
  have hP : UpperPending C r P := entryPending_upper
  have hL : Disjoint P (insOpt (firstLeftSlot C r) ∅) := entryPending_disjoint_left
  have hsh' : SharedEntry C r F' := by intro u hu; exact hshared u (hF's.symm.trans hu)
  have hH : CanonicalEntryPrefix C r (prepayFrontier F' P) := by
    refine ⟨hcov'.hpCur, fun q hq => ?_,
      ⟨hhp1.1, fun hc => hhp1.2.1 (Finset.mem_sdiff.mp hc).1, hhp1.2.2⟩,
      fun hqn => ⟨fun hc => (hhq0 hqn).1 (Finset.mem_sdiff.mp hc).1, (hhq0 hqn).2⟩,
      ⟨fun hc => hhq1.1 (Finset.mem_sdiff.mp hc).1, hhq1.2⟩,
      fun hc => hfut_notch _ (ivP_mem_runFutureSet C r (by omega) (by omega)) (Finset.mem_sdiff.mp hc).1,
      fun hc => hfut_notch _ (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri 2 (by omega))) (Finset.mem_sdiff.mp hc).1,
      fun u hu hc => (Finset.mem_sdiff.mp hc).2 (entryPending_right hS hend hu),
      by show Disjoint (F'.preSet ∪ P) _; rw [hF'pre, Finset.empty_union]; exact hL,
      prepayFrontier_inner P hcov'.hcov_inner⟩
    obtain ⟨htin, hqe⟩ := hcov'.hq_tri q hq
    have h := (tri_deg3_shared_apex M.hX C (intVert C r 0) (by rw [h0]; exact deg3Idx_deg C r) htin htri0).1
    rw [next_intVert] at h; rw [hqe, h]
  let S := canonicalInitStep hS hend hH (show SharedEntry C r (prepayFrontier F' P) from hsh')
  -- `RunEntrySeparation C r F.proc S.nextFrontier.charged`
  have hEsep : RunEntrySeparation C r F.proc S.nextFrontier.charged := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj hjD
      have hd := hpb.hdeep hb (C.mem_X (intVert C r j)) (interval_p_rightDeep hg ht hnm1 hj hjD)
      refine ⟨fun hx => (hd.2 _ hx).2.2 rfl, ?_, fun x hx => (hd.2 x hx).2.1⟩
      intro hc
      rcases canonicalInit_charged_origin hS hend hH hsh' hc with hc' | he | he | hs
      · exact hfut_notch _ (ivP_mem_runFutureSet C r (by omega) hjD) hc'
      · exact (interval_p_p_dist_gt_one C r (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
      · exact upper_ne_p hS le_rfl hend hjD (hsh'.upper hS hend hs) rfl
    · intro j hj hjD
      have hd := hpb.hdeep hb (ivQ_mem_X C r (hS.htri j hjD))
        (interval_q_rightDeep hg ht hnm1 (by omega) (by change j < intLen C r; omega) (hS.htri j hjD))
      refine ⟨fun hx => (hd.2 _ hx).2.2 rfl, ?_, fun x hx => (hd.2 x hx).2.1⟩
      intro hc
      rcases canonicalInit_charged_origin hS hend hH hsh' hc with hc' | he | he | hs
      · exact hfut_notch _ (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri j hjD)) hc'
      · exact (interval_p_q_dist_gt_one_right C r hS.hT (by omega : 0 + 1 ≤ j) hjD).2.2 he.symm
      · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
      · exact upper_ne_q hS le_rfl hend hjD (hsh'.upper hS hend hs) rfl
    · intro j hj hjD hm
      have hd := merged_far_preBody hg ht hnm1 hhasT hpb hS hj (by change j + 2 ≤ intLen C r; omega) hm
      refine ⟨fun hx => (hd.2 _ hx).2.2 rfl, ?_, fun x hx => (hd.2 x hx).2.1⟩
      exact canonicalInit_pending_fresh hS hend hH hsh' hP hL (mergedApex_mem_entryPending hS hj hjD hm)
    · intro u hu
      obtain ⟨j, hj, hjD, hU'⟩ := hP u hu
      exact ⟨upper_not_preBody_proc hg ht hnm1 hpb hS hj hjD hU',
        canonicalInit_pending_fresh hS hend hH hsh' hP hL hu⟩
  -- `RunReady`
  have hready : RunReady C r F.proc S.nextFrontier.charged F.proc 1 S.nextFrontier :=
    RunReady.initial (by show insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) = _; rw [hF'p])
      rfl rfl rfl rfl rfl rfl
  -- Transport `F'.charged ∪ F'.deferred` into `S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ P`.
  have hfl1_not_q0 : firstLeftSlot C r ≠ some (ivQ C r 0) := fun h =>
    upper_ne_q hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend h) rfl
  have hfl1_not_p0 : firstLeftSlot C r ≠ some (ivP C r 0) := fun h =>
    upper_ne_p hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend h) rfl
  have hq0_ch1 : ivQ C r 0 ∈ S.nextFrontier.charged := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
    · show ivQ C r 0 ∈ initStep1Charged (prepayFrontier F' P) (ivQ C r 0) F'.qCur.isSome (effectiveFirst (v10ColState C r 1)).hasL
      unfold initStep1Charged
      cases hq : F'.qCur.isSome with
      | false => cases (effectiveFirst (v10ColState C r 1)).hasL <;> simp [mem_insOpt_ew]
      | true =>
        obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp hq
        have hq0 : F'.qCur = some (ivQ C r 0) := hH.hq q hq' ▸ hq'
        cases (effectiveFirst (v10ColState C r 1)).hasL <;> simp
    · rcases mem_insOpt_ew.mp h with h1 | h0
      · exact hfl1_not_q0 h1
      · exact Finset.notMem_empty _ h0
  have hp0_ch1 : ivP C r 0 ∈ S.nextFrontier.charged := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
    · show ivP C r 0 ∈ initStep1Charged (prepayFrontier F' P) (ivQ C r 0) F'.qCur.isSome (effectiveFirst (v10ColState C r 1)).hasL
      unfold initStep1Charged
      have hp' : (prepayFrontier F' P).pCur = ivP C r 0 := hH.hp
      cases F'.qCur.isSome <;> cases (effectiveFirst (v10ColState C r 1)).hasL <;> simp [mem_insOpt_ew, hp']
    · rcases mem_insOpt_ew.mp h with h1 | h0
      · exact hfl1_not_p0 h1
      · exact Finset.notMem_empty _ h0
  have hF'_to_S : ∀ v, v ∈ F'.charged ∪ F'.deferred →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ P := by
    intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_right _ hvP
    · by_cases hvL : firstLeftSlot C r = some v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := S.nextFrontier)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩))
        · show v ∈ initStep1Charged (prepayFrontier F' P) (ivQ C r 0) F'.qCur.isSome (effectiveFirst (v10ColState C r 1)).hasL
          rcases Finset.mem_union.mp hv with hc | hd
          · have hcs : v ∈ (prepayFrontier F' P).charged := Finset.mem_sdiff.mpr ⟨hc, hvP⟩
            unfold initStep1Charged
            cases F'.qCur.isSome <;> cases (effectiveFirst (v10ColState C r 1)).hasL <;> simp [mem_insOpt_ew, hcs]
          · rcases (mem_frontierDeferred_ew F' v).mp hd with rfl | hq' | hs'
            · have hp' : (prepayFrontier F' P).pCur = F'.pCur := rfl
              unfold initStep1Charged
              cases F'.qCur.isSome <;> cases (effectiveFirst (v10ColState C r 1)).hasL <;> simp [mem_insOpt_ew, hp']
            · have hqt : F'.qCur.isSome = true := by rw [hq']; rfl
              have hv_eq : v = ivQ C r 0 := hH.hq v hq'
              unfold initStep1Charged
              cases (effectiveFirst (v10ColState C r 1)).hasL <;> simp [hqt, hv_eq, mem_insOpt_ew]
            · exact absurd (firstLeftSlot_shared hsh' hs') hvL
        · rcases mem_insOpt_ew.mp h with h1 | h0
          · exact hvL h1
          · exact Finset.notMem_empty _ h0
  -- `RunWinInv`
  have hwin : RunWinInv C r D 1 Wx U F.proc S.nextFrontier := by
    refine ⟨le_rfl, by omega, le_rfl, ?_, ?_, hq0_ch1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [prev_intVert_succ, ← hcov'.hpCur]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F'.hp_mem)
      · rw [prev_intVert_succ]; exact hp0_ch1
      · intro x hx hna v hv
        have hxF' : x ∈ F'.proc := by
          change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact absurd (Or.inl rfl) hna
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact absurd (Or.inr (Or.inl rfl)) hna
            · exact hx2
        by_cases hxp : x = F'.pCur
        · rw [hxp, hcov'.hpCur, hnb0] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hF'_to_S _ (Finset.mem_union_left _ hcov'.hpPrev_ch)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier)).mpr (Or.inl rfl)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
        · have hin := hcov'.hcov_inner x hxF' hxp hv
          rw [hF'pre, Finset.union_empty] at hin
          exact hF'_to_S v hin
    · intro v hvX hvW hvP
      have hnotWx : v ∉ Wx := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotF1 : v ∉ runFutureSet C r D 1 := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotU : v ∉ U := fun h => hvW (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotE : v ∉ P := fun h => hvW (Finset.mem_union_right _ h)
      by_cases hvq0 : v = ivQ C r 0
      · exact Finset.mem_union_left _ (hvq0 ▸ hq0_ch1)
      have hnotF0 : v ∉ runFutureSet C r D 0 := by
        intro hF0
        rcases ((mem_runFutureSet_iff C r D 0).mp hF0).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
        · by_cases hk : k = 1
          · subst hk; exact hvP (Finset.mem_insert_self _ _)
          · exact hnotF1 (ivP_mem_runFutureSet C r (by omega) hk2)
        · by_cases hk : k = 1
          · subst hk; exact hvP (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hnotF1 (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri k (by omega)))
      have hnotW0 : v ∉ W := by simp [W, hvq0, hnotWx, hnotF0, hnotU]
      have hnotP' : v ∉ F'.proc := fun h => hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      rcases Finset.mem_union.mp (hF'_to_S v (hcompl' v hvX hnotW0 hnotP')) with hcd | hp'
      · exact hcd
      · exact absurd hp' hnotE
    · exact ⟨fun h => (hhq1.2 _ (by rwa [hF'p])).2 rfl,
        fun x hx hd => False.elim ((hhq1.2 x (by rwa [hF'p])).1 hd)⟩
    · intro y hy hc
      rcases canonicalInit_charged_origin hS hend hH hsh' hc with hc' | he | he | hs
      · exact hWx_notch y hy hc'
      · exact hWx.hp y hy 0 (by omega) he.symm
      · exact (hWx.hq y hy 0 (by omega)).2 he.symm
      · exact hpb.hs_not_fut y (hF's ▸ hs) (cleanWx_subset_futureSel_ew ht hy)
    · refine Finset.disjoint_left.mpr fun x hx hxU => ?_
      change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxF'
      · exact hU.hp _ hxU 1 (by omega) rfl
      · exact hU.hq _ hxU 1 (by omega) rfl
      · exact Finset.disjoint_left.mp hU_init.1 (hF'p ▸ hxF') hxU
    · intro u hu hc
      rcases canonicalInit_charged_origin hS hend hH hsh' hc with hc' | he | he | hs
      · exact hU_notch u hu hc'
      · exact hU.hp u hu 0 (by omega) he.symm
      · exact hU.hq u hu 0 (by omega) he.symm
      · exact hU_init.2.2 u hu (hF's ▸ hs)
    · refine Finset.disjoint_left.mpr fun u hu hd => ?_
      rcases (mem_deferred (F := S.nextFrontier)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
      · exact hU.hp _ hu 1 (by omega) rfl
      · exact hU.hq _ hu 1 (by omega) rfl
      · cases ht0
      · cases hs0
      · exact hU.hupper u hu 1 le_rfl hend (firstLeftSlot_mem hS hend hr0)
      · cases hrn0
    · intro x hx hna hxa
      change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd (Or.inl rfl) hna
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact absurd (Or.inr (Or.inl rfl)) hna
        · exact absurd (hF'p ▸ hx2) hxa
    · intro u hu hnot
      exact Finset.mem_union_right _ (mem_insOpt_ew.mpr (Or.inl (entryPending_diff_pendingFrom_init hS hend hu hnot)))
  -- `OwnedBefore`
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) S.nextFrontier.proc := by
    have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
      ownedBefore_step_of_mem C hb hpb.hown (fun _ => ⟨.deep, by
        rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← h0]
        exact interval_p_leftDeep hg ht hnm1 (by change 0 + 2 ≤ intLen C r; omega)⟩)
    change OwnedBefore C _ _ _ _ (insert (ivP C r 1) (insert (ivQ C r 1) F'.proc))
    rw [hF'p]
    exact ownedBefore_insert C
      (ownedBefore_insert C hown' (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
        interval_q_leftDeep hg ht hnm1 (by change 1 + 2 ≤ intLen C r; omega) (hS.htri 1 (by omega))⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
        interval_p_leftDeep hg ht hnm1 (by change 1 + 2 ≤ intLen C r; omega)⟩)
  -- `AnchoredPrepay.SoundPool10Pre`
  have hsound_pre : AnchoredPrepay.SoundPool10Pre F.proc P S.nextFrontier F.proc (pendingFrom C r 1)
      (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
        (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt pool) := by
    have hsound := soundPool13_prepayFrontier P hpool'
      (upperPending_prefix_contact hS (by rw [← h0]; exact hcov') hF'pre hsh' hP hL)
    have hPX : P ⊆ M.X := fun u hu => let ⟨_, _, _, hU'⟩ := hP u hu; apexUpper_mem_X hU'
    have hactive : ∀ u ∈ P, dist (prepayFrontier F' P).pCur u ≠ 1 := by
      intro u hu
      obtain ⟨j, hj, hjD, hU'⟩ := hP u hu
      have hp : (prepayFrontier F' P).pCur = ivP C r 0 := hH.hp
      rw [hp]; exact (upper_far_p_left hS hj hjD (by omega) hU').2.1
    have hfresh : Disjoint P S.nextFrontier.proc := by
      refine Finset.disjoint_left.mpr fun u hu hx => ?_
      obtain ⟨j, hj, hjD, hU'⟩ := hP u hu
      change u ∈ insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with he | he | hx
      · exact upper_ne_p hS hj hjD (by omega) hU' he
      · exact upper_ne_q hS hj hjD (by omega) hU' he
      · exact upper_not_preBody_proc hg ht hnm1 hpb hS hj hjD hU' (hF'p ▸ hx)
    have hpool1 : PrefixPrepay.SoundPool10Pre S.nextFrontier F.proc P
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt pool) := by
      rw [← hF'q]
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_frontier S hd (by intro x hx; exact hF'p ▸ hx)
        Finset.subset_union_right hPX hactive hfresh
    exact AnchoredPrepay.SoundPool10Pre.of_initial (pendingFrom_subset 1) hpool1
  exact ⟨S.nextFrontier, hEsep, hready, hwin, hown1, hsound_pre⟩

/-- **M1 Anchored-Ledger Clean-Run Entry (`v10_init_fromM1_win`):**
Connects `v10_init_fromM1_data_exact` (including the inserted boundary apex `q_0`) directly
to the anchored induction ledger (`anchor = insert (ivQ C r 0) Fm.proc`), establishing
`RunEntrySeparation`, `RunReady`, `RunWinInv`, `OwnedBefore`, and `AnchoredPrepay.SoundPool10Pre`
for an arbitrary separated reservation set `U`. -/
theorem v10_init_fromM1_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fm : M1OutFrontier M} {pool : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hpool : SoundPoolM1Out Fm pool)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (U : Finset Plane) (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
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
  have hWx : RunWxSep C r D Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length :=
    blockOf_lt_length nodeGeom ht
  have h0 : intVert C r 0 = deg3Idx C r := intVert_zero C r
  have htri0 : isTriEdge M.X C (intVert C r 0) := hS.htri 0 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (h0 ▸ htri0)
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hm := hinv.hinv.hm1 Fm rfl
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb
    (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
    hcov hinv.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot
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
    exact qLeft_sep_right_ew hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  -- Complement charge `Fm` outside `W := insert (ivQ C r 0) (Wx ∪ runFutureSet C r D 0 ∪ U)`.
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r D 0 ∪ U)
  have hcov0 : M1OutCov C Fm (intVert C r 0) := by rw [h0]; exact hcov.1
  obtain ⟨Fm', hF'p, hF'ch, hF'pc, hF'qL, hF'pre, hcov', hpool', hcompl'⟩ :=
    outer_complChargeM1Out C hcov0 hpool W
  have hW_notch : ∀ y ∈ W, y ∉ Fm.charged → y ∉ Fm'.charged := by
    intro y hyW hyc hy'
    rw [hF'ch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyW)))
  have hWx_notch : ∀ y ∈ Wx, y ∉ Fm'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
      (fun hc => Finset.disjoint_left.mp hdisj hc (cleanWx_subset_futureSel_ew ht hy))
  have hU_notch : ∀ u ∈ U, u ∉ Fm'.charged := fun u hu =>
    hW_notch u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) (hU_init.2.1 u hu)
  have hfut_notch : ∀ y ∈ runFutureSet C r D 0, y ∉ Fm'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
      (fun hc => Finset.disjoint_left.mp hdisj hc (fut_mem_futureSel_ew hg ht hnm1 hy))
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
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (C.mem_X _)
      (interval_p_rightDeep hg ht hnm1 hj hjD)
    exact ⟨hfut_notch _ (ivP_mem_runFutureSet C r (by omega) hjD),
      fun x hx => by rw [hF'p] at hx; exact ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩
  have hdeepQ : ∀ j, 1 ≤ j → j < D →
      ivQ C r j ∉ Fm'.charged ∧ ∀ x ∈ Fm'.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j := by
    intro j hj hjD
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (ivQ_mem_X C r (hS.htri j hjD))
      (interval_q_rightDeep hg ht hnm1 hj hjD (hS.htri j hjD))
    exact ⟨hfut_notch _ (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri j hjD)),
      fun x hx => by rw [hF'p] at hx; exact ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩
  have hdeepT : ∀ j, 1 ≤ j → j + 3 ≤ D → MergedAt C r j →
      ∀ x ∈ Fm.proc, dist x (mergedApex C r j) ≠ 1 ∧ x ≠ mergedApex C r j := by
    intro j hj hjD hmt
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot hmt.1
      (interval_tApex_rightDeep hg ht hnm1 hhasT hj (by change j + 2 ≤ intLen C r; omega) (hS.htri j (by omega))
        (hS.htri (j + 1) (by omega))
        (merged_hang_le ht (hS.hdeg (j + 1) (by omega) (by omega)) (hS.htri j (by omega))
          (hS.htri (j + 1) (by omega)) hmt.1 hmt.2))
    exact fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩
  have hqL : ∀ q, Fm'.qLeft = some q → q ≠ ivQ C r 0 ∧ dist (ivP C r 1) q ≠ 1 ∧
      ∀ j, 1 ≤ j → j < D → dist (ivQ C r j) q ≠ 1 := by
    intro q hq
    have hq0' : Fm.qLeft = some q := hF'qL ▸ hq
    refine ⟨by rw [hQ0eq]; exact hqN.2.1 Fm rfl q hq0', ?_, ?_⟩
    · obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint_ew hg ht hnm1 (ivP_mem_runFutureSet C r le_rfl (by change 1 ≤ intLen C r; omega))
      rw [dist_comm]; exact (hqsep q hq0' _ hb le_rfl kR hkR _ hR).2.1
    · intro j hj hjD
      obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint_ew hg ht hnm1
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
    exact (hqsep q (hF'qL ▸ hq) _ hnext (by omega) .p1 (by decide) _ (next_block_p1 ht hnext)).2.2
  -- Build canonical M1 prefix on `prepayM1Frontier Fm' (entryPending C r)`.
  obtain ⟨H, hcontact⟩ := canonicalM1EntryPrefix_prepaid hS hend (by rw [← h0]; exact hcov')
    hhp1 hhq0 (hdeepP 2 le_rfl (by omega)).1 hdeepQ hqL
  have hsound := soundPoolM1Out_prepayFrontier (entryPending C r) hpool' hcontact
  let P := entryPending C r
  have hPX : P ⊆ M.X := fun u hu => let ⟨_, _, _, hU'⟩ := entryPending_upper u hu; apexUpper_mem_X hU'
  have hactive : ∀ u ∈ P, dist (prepayM1Frontier Fm' P).pCur u ≠ 1 := by
    intro u hu
    obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper u hu
    rw [H.hp]; exact (upper_far_p_left hS hj hjD (by omega) hU').2.1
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
  -- Helper proving `RunEntrySeparation`, `RunReady`, `RunWinInv`, `OwnedBefore` for ANY `canonicalM1InitStep`.
  have hpost : ∀ {isTwo : Bool} {qb : ℕ}
      (hqb' : selected = true → (unitNbs M.X (ivQ C r 0) ∩ ((prepayM1Frontier Fm' P).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ qb)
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
      change u ∈ insert (ivQ C r 0) (insert Fm'.pCur (insOpt Fm'.qLeft (Fm'.charged \ P))) at h1
      simp only [Finset.mem_insert, mem_insOpt_ew] at h1
      rcases h1 with rfl | rfl | hq' | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl H.hp)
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
      RunReady.initial (by show insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc)) = _; rw [hF'p])
        rfl rfl rfl rfl rfl rfl
    have hfl1_not_q0 : firstLeftSlot C r ≠ some (ivQ C r 0) := fun h =>
      upper_ne_q hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend h) rfl
    have hfl1_not_p0 : firstLeftSlot C r ≠ some (ivP C r 0) := fun h =>
      upper_ne_p hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend h) rfl
    have hq0_ch1 : ivQ C r 0 ∈ S.nextFrontier.charged :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h =>
        (mem_insOpt_ew.mp h).elim hfl1_not_q0 (Finset.notMem_empty _)⟩
    have hp0_ch1 : ivP C r 0 ∈ S.nextFrontier.charged :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (by rw [H.hp]; exact Finset.mem_insert_self _ _),
        fun h => (mem_insOpt_ew.mp h).elim hfl1_not_p0 (Finset.notMem_empty _)⟩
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
            ((mem_deferred (F := S.nextFrontier)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
        · rcases Finset.mem_union.mp hv with hk | hnb
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h =>
              (mem_insOpt_ew.mp h).elim hvL (Finset.notMem_empty _)⟩))
            rcases Finset.mem_insert.mp hk with rfl | hk1
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases mem_insOpt_ew.mp hk1 with hq' | hc
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_ew.mpr (Or.inl hq')))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_ew.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvP⟩))))
          · rw [hcov'.hpCur, hnb0] at hnb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
            rcases hnb with rfl | rfl | rfl
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h =>
                (mem_insOpt_ew.mp h).elim hvL (Finset.notMem_empty _)⟩))
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (mem_insOpt_ew.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hcov'.hpPrev_ch, hvP⟩))))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier)).mpr (Or.inl rfl)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
    have hwin : RunWinInv C r D 1 Wx U anchor S.nextFrontier := by
      refine ⟨le_rfl, by omega, le_rfl, ?_, ?_, hq0_ch1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [prev_intVert_succ, ← hcov'.hpCur]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem Fm'.hp_mem))
        · rw [prev_intVert_succ]; exact hp0_ch1
        · intro x hx hna v hv
          change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc)) at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact absurd (Or.inl rfl) hna
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact absurd (Or.inr (Or.inl rfl)) hna
            · rcases Finset.mem_insert.mp hx2 with rfl | hxF'
              · -- `x = ivQ C r 0`
                have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
                have hdv : dist (ivQ C r 0) v = 1 := (Finset.mem_filter.mp hv).2
                by_cases hvP' : v ∈ Fm'.proc
                · rcases hhq0.2.2 v hvP' (by rw [dist_comm]; exact hdv) with rfl | hq'
                  · exact hK_to_S _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
                  · exact hK_to_S _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_ew.mpr (Or.inl hq'))))
                · by_cases hvW0 : v ∈ W
                  · rcases Finset.mem_insert.mp hvW0 with rfl | hvW1
                    · rw [dist_self] at hdv; norm_num at hdv
                    · rcases Finset.mem_union.mp hvW1 with hvW2 | hvU
                      · rcases Finset.mem_union.mp hvW2 with hvWx | hvF0
                        · exact False.elim ((hWx.hq v hvWx 0 (by omega)).1 hdv)
                        · rcases ((mem_runFutureSet_iff C r D 0).mp hvF0).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
                          · by_cases hk : k = 1
                            · subst hk; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier)).mpr (Or.inl rfl)))
                            · exact False.elim ((interval_p_q_dist_gt_one_left C r hS.hT (j₁ := 0) (j₂ := k) (by omega) hk2).2.1 hdv)
                          · by_cases hk : k = 1
                            · subst hk; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier)).mpr (Or.inr (Or.inl rfl))))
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
          rcases ((mem_runFutureSet_iff C r D 0).mp hF0).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
          · by_cases hk : k = 1
            · subst hk; exact hvP (Finset.mem_insert_self _ _)
            · exact hnotF1 (ivP_mem_runFutureSet C r (by omega) hk2)
          · by_cases hk : k = 1
            · subst hk; exact hvP (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hnotF1 (ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri k (by omega)))
        have hnotW0 : v ∉ W := by simp [W, hvq0, hnotWx, hnotF0, hnotU]
        have hnotP' : v ∉ Fm'.proc := fun h => hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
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
        change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc)) at hx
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
        rcases (mem_deferred (F := S.nextFrontier)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
        · exact hU.hp _ hu 1 (by omega) rfl
        · exact hU.hq _ hu 1 (by omega) rfl
        · cases ht0
        · cases hs0
        · exact hU.hupper u hu 1 le_rfl hend (firstLeftSlot_mem hS hend hr0)
        · cases hrn0
      · intro x hx hna hxa
        change x ∈ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc)) at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · exact absurd (by simpa [anchor, hF'p] using hx2) hxa
      · intro u hu hnot
        exact Finset.mem_union_right _ (mem_insOpt_ew.mpr (Or.inl (entryPending_diff_pendingFrom_init hS hend hu hnot)))
    have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) S.nextFrontier.proc := by
      have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
          (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc :=
        ownedBefore_step_of_mem C hb hinv.hinv.hown (fun _ => ⟨.deep, by
          rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← h0]
          exact interval_p_leftDeep hg ht hnm1 (by change 0 + 2 ≤ intLen C r; omega)⟩)
      change OwnedBefore C _ _ _ _ (insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc)))
      rw [hF'p]
      exact ownedBefore_insert C
        (ownedBefore_insert C
          (ownedBefore_insert C hown' (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
            interval_q_leftDeep hg ht hnm1 (by change 0 + 2 ≤ intLen C r; omega) htri0⟩))
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
            interval_q_leftDeep hg ht hnm1 (by change 1 + 2 ≤ intLen C r; omega) (hS.htri 1 (by omega))⟩))
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
          interval_p_leftDeep hg ht hnm1 (by change 1 + 2 ≤ intLen C r; omega)⟩)
    exact ⟨hEsep, hready, hwin, hown1⟩
  -- Lift `PrefixPrepay.SoundPool10Pre F1 Fm'.proc P` → `AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (pendingFrom C r 1)`.
  have hlift_pool : ∀ {F1 : RunFrontier M} {Q : List DP10},
      PrefixPrepay.SoundPool10Pre F1 Fm'.proc P Q →
      AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (pendingFrom C r 1) Q := by
    intro F1 Q ⟨d, hd, hs⟩
    refine AnchoredPrepay.SoundPool10Pre.of_initial (pendingFrom_subset 1) ⟨d, hd, ?_⟩
    intro kv hkv hgt
    obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hpaid, hsc⟩ := hs kv hkv hgt
    refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, hsc⟩
    intro x hx hxA u hu hdxu
    rcases Finset.mem_insert.mp hxA with rfl | hxF
    · exact False.elim (entryPending_not_adj_q0 hS hend hu hdxu)
    · exact hpaid x hx (hF'p ▸ hxF) u hu hdxu
  -- Dispatch the 3 contact cases exactly as in `v10_init_fromM1_data_exact`.
  by_cases htwo : v10ColState C r 1 = .st2
  · have hb' : selected = true →
        (unitNbs M.X (ivQ C r 0) ∩ ((prepayM1Frontier Fm' P).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 1 :=
      fun hs => (Finset.card_le_card (m1_first_boundary_charged_subset H)).trans (by simpa [htwo] using hqb hs)
    let S := canonicalM1InitStep hS hend H selected true 1 hb' (fun _ _ _ => rfl)
    obtain ⟨hE, hR, hW, hO⟩ := hpost hb' (fun _ _ _ => rfl)
    refine ⟨S.nextFrontier, hE, hR, hW, hO, ?_⟩
    rw [show decide (v10ColState C r 1 = .st2) = true by simp [htwo],
      show (if v10ColState C r 1 = .st2 then 1 else 2) = 1 by simp [htwo]]
    apply hlift_pool
    apply soundPool_paretoMap (leB := DP10.leBool)
      (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
    intro d hd
    exact init_pre_from_m1 S hd (fun _ h => h) Finset.subset_union_right hPX hactive hfresh
  · by_cases hc : ∃ u, firstLeftSlot C r = some u ∧ dist (ivQ C r 0) u = 1
    · obtain ⟨u, hu, hdu⟩ := hc
      have hb' : selected = true →
          (unitNbs M.X (ivQ C r 0) ∩ ((prepayM1Frontier Fm' P).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 1 := by
        intro hs
        have hh := m1_first_boundary_left_discount hS hend H hu hdu
        change (unitNbs M.X (ivQ C r 0) ∩ ((prepayM1Frontier Fm' P).charged \ insOpt (firstLeftSlot C r) ∅)).card + 1 ≤
          (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card at hh
        have hq : (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤ 2 := by
          have h0 := hqb hs
          change (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤
            if v10ColState C r 1 = .st2 then 1 else 2 at h0
          simpa only [htwo, ite_false] using h0
        omega
      let S := canonicalM1InitStep hS hend H selected true 1 hb' (fun _ _ _ => rfl)
      obtain ⟨hE, hR, hW, hO⟩ := hpost hb' (fun _ _ _ => rfl)
      refine ⟨S.nextFrontier, hE, hR, hW, hO, ?_⟩
      rw [show decide (v10ColState C r 1 = .st2) = false by simp [htwo],
        show (if v10ColState C r 1 = .st2 then 1 else 2) = 2 by simp [htwo]]
      apply hlift_pool
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_m1_paid_left S hd (fun _ h => h) Finset.subset_union_right hPX hactive hfresh
    · have hb' : selected = true →
          (unitNbs M.X (ivQ C r 0) ∩ ((prepayM1Frontier Fm' P).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 2 :=
        fun hs => (Finset.card_le_card (m1_first_boundary_charged_subset H)).trans (by simpa [htwo] using hqb hs)
      let S := canonicalM1InitStep hS hend H selected false 2 hb' (fun u hu hd => False.elim (hc ⟨u, hu, hd⟩))
      obtain ⟨hE, hR, hW, hO⟩ := hpost hb' (fun u hu hd => False.elim (hc ⟨u, hu, hd⟩))
      refine ⟨S.nextFrontier, hE, hR, hW, hO, ?_⟩
      rw [show decide (v10ColState C r 1 = .st2) = false by simp [htwo],
        show (if v10ColState C r 1 = .st2 then 1 else 2) = 2 by simp [htwo]]
      apply hlift_pool
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_m1 S hd (fun _ h => h) Finset.subset_union_right hPX hactive hfresh

private def shiftXqVal (k : State10) (v : Int) : Int :=
  v + if k.xq then W_N else 0

private def ShiftBound (d1 d0 : DP10) : Prop :=
  ∀ k w, (k, w) ∈ d1 → NEG < w → ∃ v0, (k, v0) ∈ d0 ∧ w ≤ shiftXqVal k v0

private lemma shiftXqVal_le (k : State10) (v : Int) : shiftXqVal k v ≤ v := by
  have hWN : W_N ≤ 0 := by decide
  unfold shiftXqVal; cases k.xq <;> simp [hWN]

private lemma shiftXqVal_mono (k : State10) {a b : Int} (h : a ≤ b) :
    shiftXqVal k a ≤ shiftXqVal k b := by
  unfold shiftXqVal; cases k.xq <;> simp <;> omega

private lemma mem_insertMax_ge (k : State10) (v : Int) (d : DP10) (hv : NEG < v) :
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

private lemma mem_insertMax_old (k : State10) (v : Int) (d : DP10) {k' : State10} {w : Int}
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

private lemma mem_insertMax_cases (k : State10) (v : Int) (d : DP10) {k' : State10} {w : Int}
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

private lemma shiftBound_insertMax (k : State10) (v : Int) {acc1 acc0 : DP10}
    (h : ShiftBound acc1 acc0) :
    ShiftBound (DP10.insertMax k (shiftXqVal k v) acc1) (DP10.insertMax k v acc0) := by
  intro k' w hmem hgt
  rcases mem_insertMax_cases k (shiftXqVal k v) acc1 hmem with ⟨rfl, rfl⟩ | hold | ⟨w0, hw0, rfl, rfl⟩
  · have hv : NEG < v := lt_of_lt_of_le hgt (shiftXqVal_le k' v)
    obtain ⟨v', hv', hle⟩ := mem_insertMax_ge k' v acc0 hv
    exact ⟨v', hv', shiftXqVal_mono k' hle⟩
  · obtain ⟨v0, hv0, hle⟩ := h k' w hold hgt
    obtain ⟨v', hv', hle'⟩ := mem_insertMax_old k v acc0 hv0
    exact ⟨v', hv', hle.trans (shiftXqVal_mono k' hle')⟩
  · by_cases hmx : shiftXqVal k' v ≥ w0
    · rw [max_eq_left hmx] at hgt ⊢
      have hv : NEG < v := lt_of_lt_of_le hgt (shiftXqVal_le k' v)
      obtain ⟨v', hv', hle⟩ := mem_insertMax_ge k' v acc0 hv
      exact ⟨v', hv', shiftXqVal_mono k' hle⟩
    · rw [max_eq_right (le_of_not_ge hmx)] at hgt ⊢
      obtain ⟨v0, hv0, hle⟩ := h k' w0 hw0 hgt
      obtain ⟨v', hv', hle'⟩ := mem_insertMax_old k' v acc0 hv0
      exact ⟨v', hv', hle.trans (shiftXqVal_mono k' hle')⟩

private lemma initRunFromFrontierEntry_qExt1 (a b hL : Bool) (s : State13) (sc0 : Int) (ch : Bool × Bool) :
    initRunFromFrontierEntry a b hL 1 s sc0 ch =
      (initRunFromFrontierEntry a b hL 0 s sc0 ch).map (fun kv => (kv.1, shiftXqVal kv.1 kv.2)) := by
  rcases ch with ⟨xp1, xq1⟩
  unfold initRunFromFrontierEntry
  by_cases hg : ((decide (sc0 ≤ NEG) || (s.xp && xp1) || (xp1 && xq1)) = true)
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    cases xq1 <;> simp [shiftXqVal]; linarith

private lemma initRunFromFrontier_shiftBound (a b hL : Bool) (d : DP13) :
    ShiftBound (initRunFromFrontier a b hL 1 d) (initRunFromFrontier a b hL 0 d) := by
  unfold initRunFromFrontier
  have hinner : ∀ (s : State13) (chs : List (Bool × Bool)) (acc1 acc0 : DP10),
      ShiftBound acc1 acc0 →
      ShiftBound
        (chs.foldl (fun a' ch =>
          match initRunFromFrontierEntry a b hL 1 s (d.get s) ch with
          | none => a'
          | some (k, sc) => DP10.insertMax k sc a') acc1)
        (chs.foldl (fun a' ch =>
          match initRunFromFrontierEntry a b hL 0 s (d.get s) ch with
          | none => a'
          | some (k, sc) => DP10.insertMax k sc a') acc0) := by
    intro s chs
    induction chs with
    | nil => intro _ _ h; exact h
    | cons ch tl ih =>
      intro acc1 acc0 h
      rw [List.foldl_cons, List.foldl_cons, initRunFromFrontierEntry_qExt1]
      cases initRunFromFrontierEntry a b hL 0 s (d.get s) ch with
      | none => simp only [Option.map_none]; exact ih acc1 acc0 h
      | some kv => simp only [Option.map_some]; exact ih _ _ (shiftBound_insertMax kv.1 kv.2 h)
  have houter : ∀ (ss : List State13) (acc1 acc0 : DP10),
      ShiftBound acc1 acc0 →
      ShiftBound
        (ss.foldl (fun acc' s =>
          step1Choices.foldl (fun a' ch =>
            match initRunFromFrontierEntry a b hL 1 s (d.get s) ch with
            | none => a'
            | some (k, sc) => DP10.insertMax k sc a') acc') acc1)
        (ss.foldl (fun acc' s =>
          step1Choices.foldl (fun a' ch =>
            match initRunFromFrontierEntry a b hL 0 s (d.get s) ch with
            | none => a'
            | some (k, sc) => DP10.insertMax k sc a') acc') acc0) := by
    intro ss
    induction ss with
    | nil => intro _ _ h; exact h
    | cons s tl ih =>
      intro acc1 acc0 h
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _ _ (hinner s step1Choices acc1 acc0 h)
  exact houter State13.all [] [] (fun _ _ h => by cases h)

private lemma initRunFromM1Entry_qExt1 (sel hL st2 : Bool) (qb : ℕ) (s : M1State) (sc0 : Int)
    (ch : Option (Bool × Bool)) :
    initRunFromM1Entry sel hL st2 1 qb s sc0 ch =
      (initRunFromM1Entry sel hL st2 0 qb s sc0 ch).map (fun kv => (kv.1, shiftXqVal kv.1 kv.2)) := by
  cases ch with
  | none =>
    unfold initRunFromM1Entry
    by_cases hg : ((decide (sc0 ≤ NEG) || !sel || s.cs || s.xp) = true)
    · simp [hg]
    · simp [hg, shiftXqVal]
  | some pq =>
    rcases pq with ⟨xp1, xq1⟩
    unfold initRunFromM1Entry
    by_cases hg : ((decide (sc0 ≤ NEG) || (s.xp && xp1) || (xp1 && xq1)) = true)
    · simp [hg]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      cases xq1 <;> simp [shiftXqVal]; linarith

private lemma initRunFromM1_shiftBound (sel hL st2 : Bool) (qb : ℕ) (d : DP14) :
    ShiftBound (initRunFromM1 sel hL st2 1 qb d) (initRunFromM1 sel hL st2 0 qb d) := by
  unfold initRunFromM1
  have hinner : ∀ (s : M1State) (chs : List (Option (Bool × Bool))) (acc1 acc0 : DP10),
      ShiftBound acc1 acc0 →
      ShiftBound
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
      rw [List.foldl_cons, List.foldl_cons, initRunFromM1Entry_qExt1]
      cases initRunFromM1Entry sel hL st2 0 qb s (d.get s) ch with
      | none => simp only [Option.map_none]; exact ih acc1 acc0 h
      | some kv => simp only [Option.map_some]; exact ih _ _ (shiftBound_insertMax kv.1 kv.2 h)
  have houter : ∀ (ss : List M1State) (acc1 acc0 : DP10),
      ShiftBound acc1 acc0 →
      ShiftBound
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

private lemma soundDP10Pre_chargePrepaid_singleRight_shift {M : MinimalCounterexample19_72}
    {C : OuterBoundary M.X} {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (hst : v10ColState C r 1 = .st1R) {anchor initialCharged base : Finset Plane} {F1 : RunFrontier M}
    (hR1 : RunReady C r anchor initialCharged base 1 F1)
    (hdef : Disjoint (v10Upper C r 1) (runDeferred F1))
    {d1 d0 : DP10} (hsh : ShiftBound d1 d0)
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
  have hv_gt : NEG < v := lt_of_lt_of_le hgt (hw_le.trans (shiftXqVal_le k v))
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
    have hw_v : w ≤ v := by simpa [shiftXqVal, hxq_val] using hw_le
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
    have hw_v : w ≤ v + W_N := by simpa [shiftXqVal, hxq_val] using hw_le
    linarith

/-- Unified end-of-run geometric layout covering both one-column (`m = 1`, `intLen = 3`)
and multi-column (`m ≥ 2`, `intLen ≥ 4`) clean runs, for both terminal (`std`/`m1In`)
and `Open6` mid-corner extraction. -/
structure RunEndLayout {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (anchor initialCharged : Finset Plane)
    (m : ℕ) (F : RunFrontier M) : Prop where
  hm : 1 ≤ m
  hp : F.pPrev = ivP C r m
  hq : F.qPrev = ivQ C r m
  hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x
  hcharged : ∀ u ∈ F.charged, ChargedAt C r initialCharged F.proc (m + 1) u
  ht : F.tPrev = if m = 1 ∨ v10ColState C r m = .st3 then none else columnMerged C r (m - 1)
  hs : F.sPrev = if m = 1 then none else columnRightOpen C r (m - 1)
  hr : F.rCur = if m = 1 then firstLeftSlot C r else columnLeftOpen C r (m - 1)
  hrn : F.rNext = none

theorem RunEndLayout.provenance {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunEndLayout C r anchor initialCharged m F) : MergedProvenance C r m F := by
  intro u hu
  rw [H.ht] at hu
  split at hu
  · cases hu
  · rename_i hne
    obtain ⟨hmrg, he⟩ := columnMerged_some.mp hu
    exact ⟨by have : m ≠ 1 := fun h => hne (Or.inl h); have := H.hm; omega, hmrg, he⟩

theorem runTerminal_to_endLayout {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunTerminal C r anchor initialCharged m F) :
    RunEndLayout C r anchor initialCharged m F :=
  ⟨by have := H.hm; omega, H.hp, H.hq, H.hproc, H.hcharged,
    by simpa only [show m ≠ 1 by have := H.hm; omega, false_or] using H.ht,
    by simpa only [show m ≠ 1 by have := H.hm; omega, ite_false] using H.hs,
    by simpa only [show m ≠ 1 by have := H.hm; omega, ite_false] using H.hr, H.hrn⟩

theorem runReady_to_endLayout {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {anchor initialCharged base : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (hm : 1 ≤ m) (H : RunReady C r anchor initialCharged base m F) (hrn : F.rNext = none) :
    RunEndLayout C r anchor initialCharged m F :=
  ⟨hm, H.hp, H.hq, H.hproc,
    fun _ hu => chargedAt_mono (fun _ h => h) (by omega) (H.hcharged _ hu),
    H.ht, H.hs, H.hr, hrn⟩

/-- **One-Column (`intLen = 3`) Normalized Standard Clean-Run Entry (`v10_init_fromFrontier_win_len3`):**
Handles `intLen C r = 3` (`M = 1`), normalizing `.st1R → .st1X` via `chargePrepaid` + `shiftXq`
and preserving `RunEntrySeparation`, `RunEndLayout`, `RunWinInv`, `OwnedBefore`, and exact `pending_done`. -/
theorem v10_init_fromFrontier_win_len3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hlen3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F)
    (U : Finset Plane) (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) 3 U)
    (hU_init : Disjoint F.proc U ∧ (∀ u ∈ U, u ∉ F.charged) ∧ (∀ u ∈ U, F.sCur ≠ some u)) :
    let r := cycShift (numIntervals_pos C) r0 t
    let c := effectiveLast (effectiveFirst (v10ColState C r 1))
    let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
    ∃ initialCharged : Finset Plane, ∃ F1 : RunFrontier M,
      RunEntrySeparation C r F.proc initialCharged ∧
      RunEndLayout C r F.proc initialCharged 1 F1 ∧
      RunWinInv C r 3 1 (cleanWx C nodeGeom r0 rule t) U F.proc F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      (entryPending C r ⊆ F1.charged ∪ runDeferred F1 ∪ insOpt sM ∅) ∧
      PrefixPrepay.SoundPool10Pre F1 F.proc (entryPending C r)
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome c.hasL c.qExt pool) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hend : 3 ≤ intLen C r := by omega
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU' : RunUSep C r (intLen C r) U := by simpa only [hlen3] using hU
  obtain ⟨F1, hE1, hR1, hW1, hO1, d1, hd1_mem, hs1⟩ :=
    v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hpool hS hend hshared U hU' hU_init
  have hW1_3 : RunWinInv C r 3 1 (cleanWx C nodeGeom r0 rule t) U F.proc F1 := by
    change RunWinInv C r (intLen C r) 1 (cleanWx C nodeGeom r0 rule t) U F.proc F1 at hW1
    rwa [hlen3] at hW1
  have hP1_pre : PrefixPrepay.SoundDP10Pre F1 F.proc (entryPending C r) d1 :=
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
    have hL2 : RunEndLayout C r F.proc F1.charged 1 G := by
      refine ⟨le_rfl, hR1.hp, hR1.hq, hR1.hproc, ?_, hR1.ht, hR1.hs, hR1.hr, hrn_none⟩
      intro u hu
      rcases Finset.mem_union.mp hu with hc | hU'
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨1, le_rfl, by omega, hU'⟩)
    have hpend_done : entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt none ∅ := by
      intro u hu
      have hne : u ∉ pendingFrom C r 1 := by
        have hemp := pendingFrom_end_empty hend; rw [hlen3] at hemp; simp [hemp]
      exact Finset.mem_union_left _ (hpend2 u hu hne)
    obtain ⟨d0, hd0_mem, hd1_eq⟩ := CertRuleBase.mem_paretoMap (by unfold poolInitRunFromFrontier at hd1_mem; exact hd1_mem)
    have hshift_sound : PrefixPrepay.SoundDP10Pre G F.proc (entryPending C r)
        (initRunFromFrontier F.qCur.isSome F.qCur.isSome false 1 d0) := by
      have hd1_eq' : d1 = initRunFromFrontier F.qCur.isSome F.qCur.isSome false 0 d0 := by
        change d1 = initRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt d0 at hd1_eq
        simpa [hst, effectiveFirst, V10ColState.hasL, V10ColState.qExt] using hd1_eq
      exact soundDP10Pre_chargePrepaid_singleRight_shift hS hend hst hR1 hdef
        (initRunFromFrontier_shiftBound F.qCur.isSome F.qCur.isSome false d0) (hd1_eq' ▸ hP1_pre)
    have hpool2 : PrefixPrepay.SoundPool10Pre G F.proc (entryPending C r)
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome false 1 pool) :=
      soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs)
        (f := initRunFromFrontier F.qCur.isSome F.qCur.isSome false 1)
        (SA := fun d => d = d0) (fun _ h => h ▸ hshift_sound) ⟨d0, hd0_mem, rfl⟩
    refine ⟨F1.charged, G, hE1, hL2, hW2, hO1, ?_, ?_⟩
    · simpa only [hst, ↓reduceIte] using hpend_done
    · simpa only [hst, effectiveFirst, effectiveLast, V10ColState.hasL, V10ColState.qExt] using hpool2
  · have hc_eq : effectiveLast (effectiveFirst (v10ColState C r 1)) = effectiveFirst (v10ColState C r 1) := by
      cases hs : v10ColState C r 1 <;> simp_all [effectiveFirst, effectiveLast]
    refine ⟨F1.charged, F1, hE1, runReady_to_endLayout le_rfl hR1 hrn_none, hW1_3, hO1, ?_, ?_⟩
    · intro u hu
      have hne : u ∉ pendingFrom C r 1 := by
        have hemp := pendingFrom_end_empty hend; rw [hlen3] at hemp; simp [hemp]
      simpa only [hst, ↓reduceIte] using hW1.hpending_cov u hu hne
    · rw [hc_eq]; exact ⟨d1, hd1_mem, hP1_pre⟩

/-- **One-Column (`intLen = 3`) Normalized M1 Clean-Run Entry (`v10_init_fromM1_win_len3`):**
Handles `intLen C r = 3` (`M = 1`) from an M1 junction, normalizing `.st1R → .st1X` via
`chargePrepaid` + `shiftXq` while preserving the anchored ledger (`anchor = insert (ivQ C r 0) Fm.proc`),
`RunEndLayout`, `RunWinInv`, `OwnedBefore`, and exact `pending_done`. -/
theorem v10_init_fromM1_win_len3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fm : M1OutFrontier M} {pool : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hpool : SoundPoolM1Out Fm pool)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hlen3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (U : Finset Plane) (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) 3 U)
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
    v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov hpool hinv hS hend selected hqb U hU' hU_init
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
      rcases Finset.mem_union.mp hu with hc | hU'
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨1, le_rfl, by omega, hU'⟩)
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
      exact soundDP10Pre_chargePrepaid_singleRight_shift hS hend hst hR1 hdef
        (initRunFromM1_shiftBound selected false false 2 d0) (hd1_eq' ▸ hP1_pre)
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

private lemma ownedBefore_colNextProc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : RunFrontier M}
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc) :
    OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1)
      (colNextProc F (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))
        (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1))
        (columnMerged C (cycShift (numIntervals_pos C) r0 t) m)) := by
  classical
  have hb := blockOf_lt_length nodeGeom ht
  have hown_t : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1)
      (insOpt (columnMerged C (cycShift (numIntervals_pos C) r0 t) m) F.proc) := by
    cases hcm : columnMerged C (cycShift (numIntervals_pos C) r0 t) m with
    | none => simpa [insOpt] using hown
    | some u =>
      obtain ⟨hmt, rfl⟩ := columnMerged_some.mp hcm
      simp only [insOpt]
      exact ownedBefore_insert C hown (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
        interval_tApex_leftDeep hg ht hnm1 hhasT (by omega)
          (hS.htri m (by omega)) (hS.htri (m + 1) (by omega))
          (merged_hang_le ht (hS.hdeg (m + 1) (by omega) (by omega))
            (hS.htri m (by omega)) (hS.htri (m + 1) (by omega)) hmt.1 hmt.2)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C hown_t (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
      interval_q_leftDeep hg ht hnm1 (by omega) (hS.htri (m + 1) (by omega))⟩))
    (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
      interval_p_leftDeep hg ht hnm1 (by omega)⟩)

private theorem geometric_prepaid_step_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    {p : RunColParams}
    (S : AnchoredPrepay.ColStep anchor (entryPending C r) F base (pendingFrom C r m)
      p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
      p.closeTNow p.te p.qExtK)
    (hP : S.pK = ivP C r (m + 1)) (hQ : S.qK = ivQ C r (m + 1))
    (hT : ∀ t, S.tCur = some t → MergedAt C r m ∧ t = mergedApex C r m)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hslots : ∀ u, F.sPrev = some u ∨ F.rCur = some u ∨ F.rNext = some u →
      ∃ i, 1 ≤ i ∧ i ≤ m + 1 ∧ u ∈ v10Upper C r i)
    (hs : ∀ u, S.sNext = some u → u ∈ v10Upper C r m)
    (hr : ∀ u, S.rCurNext = some u → u ∈ v10Upper C r (m + 1))
    (hrn : S.rNextNext = none)
    (hTE : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪
        pendingFrom C r (m + 1))).card ≤ p.te)
    (ha : anchor ⊆ base) (hb : base ⊆ F.proc) :
    ∃ G : RunFrontier M,
      G.proc = colNextProc F S.pK S.qK S.tCur ∧ G.pPrev = S.pK ∧ G.qPrev = S.qK ∧
      G.tPrev = (if p.closeTNow then none else S.tCur) ∧
      G.sPrev = S.sNext ∧ G.rCur = S.rCurNext ∧ G.rNext = none ∧
      G.charged ⊆ colNextCharged F S.tCur p.closeTNow ∧
      (∀ u ∈ colNextCharged F S.tCur p.closeTNow,
        u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ pendingFrom C r (m + 1) → u ∈ G.charged) ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt S.tCur base)
          (pendingFrom C r (m + 1)) (stepColP p dp)) := by
  classical
  let A := pendingFrom C r (m + 1)
  have hX : A ⊆ M.X := pendingFrom_subset_X _
  have hdef : Disjoint A (runDeferred F) := pendingFrom_disjoint_deferred hS hend hfresh hproc hslots
  have hnew := AnchoredPrepay.processedAt_next hm S hP hQ hT hproc
  have hn : Disjoint A (colNextProc F S.pK S.qK S.tCur) :=
    Finset.disjoint_left.mpr fun _ hu hx => pendingFrom_not_processed hS hend hfresh hu (hnew _ hx)
  have hpA : ∀ u ∈ A, dist S.pK u ≠ 1 := by rw [hP]; exact fun _ hu => pendingFrom_not_adj_p hS le_rfl hu
  have hqA : ∀ u ∈ A, dist S.qK u ≠ 1 := by rw [hQ]; exact fun _ hu => pendingFrom_not_adj_q hS (by omega) le_rfl hu
  have hfl : Disjoint A (colFlanks S.sNext S.rCurNext S.rNextNext) := by
    rw [hrn]; exact pendingFrom_disjoint_next_flanks hm hs hr
  have hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pendingFrom C r m) := fun x hx u hu hd =>
    Or.inr ⟨ha (pendingFrom_contact_base hS (hproc x hx) hu hd), pendingFrom_antitone (by omega : m ≤ m + 1) hu⟩
  let S' := AnchoredPrepay.colStep_charge_future S hX hdef hn hpA hqA hTE
  obtain ⟨hlp, hlpp, hlqp, hlt, hls, hlr, hlrn, hlc⟩ :=
    AnchoredPrepay.prepay_next_layout S hX hdef hn hpA hqA hTE
  refine ⟨eraseChargedRun S'.nextFrontier A,
    hlp, hlpp, hlqp, hlt, hls, hlr, hlrn.trans hrn,
    fun u hu => (Finset.mem_sdiff.mp (hlc hu)).1,
    fun u hu hnfl hnp => ?_,
    fun dp hd => AnchoredPrepay.stepCol_prepay_tCur S hX hdef hn hpA hqA hTE hfl hcontact hb (ha.trans hb) hd⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hnp⟩
  · change u ∈ colNextCharged (chargePrepaid F A hX hdef) S.tCur p.closeTNow
    unfold colNextCharged at hu ⊢
    by_cases hcl : p.closeTNow = true
    · simp only [hcl, ↓reduceIte, mem_insOpt_ew, Finset.mem_insert, Finset.mem_union, chargePrepaid] at hu ⊢
      rcases hu with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · have hclf : p.closeTNow = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte, mem_insOpt_ew, Finset.mem_insert,
        Finset.mem_union, chargePrepaid] at hu ⊢
      rcases hu with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rw [hls, hlr, hlrn] at hnfl; exact hnfl

/-- **Window-Preserving Non-Lookahead Column Step (`runReady_step_noLookahead_win`):**
Advances `RunReady`, `RunWinInv` (coverage, complement, `hWx_ch`, `U`-reservation, closed-vertex
charging, and `entryPending` closure), `OwnedBefore`, and `AnchoredPrepay.SoundDP10Pre` across
an interior column with `(v10RouteAt C r m).uR = false`. -/
theorem runReady_step_noLookahead_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged base Wx U : Finset Plane} {E m : ℕ} {F : RunFrontier M}
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base m F)
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E m Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hE : m + 3 ≤ E) (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hnoR : (v10RouteAt C (cycShift (numIntervals_pos C) r0 t) m).uR = false) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged (insOpt (columnMerged C r m) base) (m + 1) G ∧
      RunWinInv C r E (m + 1) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r m) base)
          (pendingFrom C r (m + 1)) (stepColP (readyParams C r m F) dp)) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hm : 1 ≤ m := W.hm_pos
  have hend : m + 3 ≤ intLen C r := by have := W.hE_le; omega
  obtain ⟨us, te, hroute, S, hp, hq, htS, hs, hr, hrn, hTE⟩ :=
    H.colStep_noLookahead hS Esep hm hend hreal hnoR
  let p : RunColParams :=
    ⟨(v10ColState C r m).is3, F.tPrev.isSome, (columnMerged C r m).isSome, us, false,
      F.sPrev.isSome, (columnRightOpen C r m).isSome, F.rCur.isSome, (columnLeftOpen C r m).isSome,
      (v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome, te, (v10ColState C r (m + 1)).qExt⟩
  have hOldSlots : ∀ u, F.sPrev = some u ∨ F.rCur = some u ∨ F.rNext = some u →
      ∃ i, 1 ≤ i ∧ i ≤ m + 1 ∧ u ∈ v10Upper C r i := by
    intro u hu
    rcases hu with hu | hu | hu
    · have hh := H.previous_right hS hm (by omega) hu
      exact ⟨m - 1, by omega, by omega, hh.2.2.1⟩
    · exact ⟨m, hm, by omega, v10LeftSlot_mem hS hm (by omega) (H.current_left hm hu)⟩
    · rw [H.hrn] at hu
      split at hu
      · cases hu
      · split at hu
        · exact ⟨m + 1, by omega, le_rfl, v10LeftSlot_mem hS (by omega) hend hu⟩
        · cases hu
  have hNewS : ∀ u, S.sNext = some u → u ∈ v10Upper C r m := by
    intro u hu; rw [hs] at hu; unfold columnRightOpen at hu
    split at hu
    · cases hu
    · exact v10RightSlot_mem hS hm (by omega) hu
  have hNewR : ∀ u, S.rCurNext = some u → u ∈ v10Upper C r (m + 1) := by
    intro u hu; rw [hr] at hu; unfold columnLeftOpen at hu
    split at hu
    · cases hu
    · exact v10LeftSlot_mem hS (by omega) hend hu
  obtain ⟨G, hgp, hpp, hqq, htt, hss, hrr, hrnn, hgc_sub, hgc_sup, hsound⟩ :=
    geometric_prepaid_step_win hS hm hend (p := p) S hp hq
      (fun t0 htc => columnMerged_some.mp (htS.symm.trans htc)) H.hproc
      (fun u hu => (Esep.pending u hu).1) hOldSlots hNewS hNewR hrn hTE H.hanchor H.hbase
  have hGproc : G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) := by
    simpa only [hp, hq, htS] using hgp
  have hGp : G.pPrev = ivP C r (m + 1) := hpp.trans hp
  have hGq : G.qPrev = ivQ C r (m + 1) := hqq.trans hq
  have hGt : G.tPrev = if p.closeTNow then none else columnMerged C r m := by simpa only [htS] using htt
  have hGs : G.sPrev = columnRightOpen C r m := hss.trans hs
  have hGr : G.rCur = columnLeftOpen C r m := hrr.trans hr
  have hGch_sub : G.charged ⊆ colNextCharged F (columnMerged C r m) p.closeTNow := by simpa only [htS] using hgc_sub
  have hGch_sup : ∀ u ∈ colNextCharged F (columnMerged C r m) p.closeTNow,
      u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ pendingFrom C r (m + 1) → u ∈ G.charged := by
    simpa only [htS] using hgc_sup
  have hready : RunReady C r anchor initialCharged (insOpt (columnMerged C r m) base) (m + 1) G :=
    H.advance_noLookahead hS hm hend hnoR hGp hGq hGproc hGt hGs hGr hrnn hGch_sub
  have hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u := by
    intro u hu
    rw [H.hrn] at hu
    split at hu
    · cases hu
    · split at hu
      · rename_i hstar
        have hnm : ¬ MergedAt C r m := by
          intro hmt
          have : (v10RightSlot C r m).isSome = true := by rw [v10RightSlot_merge hS hm hend hmt]; rfl
          have hsm : v10ColState C r m = .st1L := by
            simpa [show m - 1 + 1 = m by omega] using (v10RouteAt_left_star hstar).2.2.1
          rw [v10RightSlot_isSome, hsm] at this; cases this
        rw [hGr]; simp [columnLeftOpen, hnm, hu]
      · cases hu
  have hwin : RunWinInv C r E (m + 1) Wx U anchor G :=
    runWin_step_advance_core hS hE H Esep W hWx hU hGproc hGp hGq p.closeTNow hGt hGs hGr
      (fun _ hu => by rw [hrnn] at hu; cases hu) hrNext_carry
      (hGch_sub.trans Finset.subset_union_left) hGch_sup
  have hown' := hGproc.symm ▸ ownedBefore_colNextProc hg ht hnm1 hhasT hS hm hend hown
  refine ⟨G, hready, hwin, hown', ?_⟩
  have hsound' : ∀ dp,
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r m) base)
        (pendingFrom C r (m + 1)) (stepColP p dp) := by simpa only [htS] using hsound
  rcases hroute with ⟨hus, hte⟩ | ⟨_, hus, hte⟩
  · have hp_eq : p = readyParams C r m F := by simp [p, readyParams, hus, hte, hnoR]
    rwa [← hp_eq]
  · apply AnchoredPrepay.discounted_step_transport (readyParams C r m F) te hte.symm
    have hp_eq : p = { readyParams C r m F with uS := true, te := te } := by
      simp [p, readyParams, hus, hnoR]
    change ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r m) base)
        (pendingFrom C r (m + 1)) (stepColP { readyParams C r m F with uS := true, te := te } dp)
    rwa [← hp_eq]

/-- **Window-Preserving Lookahead Column Step (`runReady_step_lookahead_win`):**
Advances `RunReady`, `RunWinInv`, `OwnedBefore`, and `AnchoredPrepay.SoundDP10Pre` across
an interior left-star column with `(v10RouteAt C r m).uR = true`. -/
theorem runReady_step_lookahead_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged base Wx U : Finset Plane} {E m : ℕ} {F : RunFrontier M}
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base m F)
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E m Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hE : m + 4 ≤ E) (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hstar : (v10RouteAt C (cycShift (numIntervals_pos C) r0 t) m).uR = true) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged base (m + 1) G ∧
      RunWinInv C r E (m + 1) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base
          (pendingFrom C r (m + 1)) (stepColP (readyParams C r m F) dp)) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hm : 1 ≤ m := W.hm_pos
  have hend : m + 4 ≤ intLen C r := by have := W.hE_le; omega
  obtain ⟨us, te, hroute, S, hp, hq, htS, hs, hr, hrn⟩ :=
    H.colStep_lookahead hS Esep hm hend hreal hstar
  let p : RunColParams :=
    ⟨(v10ColState C r m).is3, F.tPrev.isSome, (columnMerged C r m).isSome, us,
      (v10LeftSlot C r (m + 2)).isSome, F.sPrev.isSome, (columnRightOpen C r m).isSome,
      F.rCur.isSome, (columnLeftOpen C r m).isSome,
      (v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome, te, (v10ColState C r (m + 1)).qExt⟩
  have hlook : (v10LeftSlot C r (m + 2)).isSome = true := by
    rw [v10LeftSlot_isSome]
    have hh := (v10RouteAt_left_star hstar).2.2.2.1
    cases hc : v10ColState C r (m + 2) <;> simp_all [frozenMulti, V10ColState.hasL]
  have hGproc : S.nextFrontier.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) := by
    change colNextProc F S.pK S.qK S.tCur = _; rw [hp, hq, htS]
  have hGt : S.nextFrontier.tPrev = if p.closeTNow then none else columnMerged C r m := by
    change (if p.closeTNow then none else S.tCur) = _; rw [htS]
  have hready : RunReady C r anchor initialCharged base (m + 1) S.nextFrontier := by
    apply H.advance_lookahead hS hm (by omega) hstar hp hq hGproc hGt hs hr hrn
    intro u hu; simpa only [htS] using (Finset.mem_sdiff.mp hu).1
  have hrNext_carry : ∀ u, F.rNext = some u → S.nextFrontier.rCur = some u := by
    intro u hu
    exfalso
    have h1 := H.hrn; rw [h1] at hu
    split at hu
    · cases hu
    · split at hu
      · rename_i hstar0
        have hsm : v10ColState C r m = .st1L := by
          simpa [show m - 1 + 1 = m by omega] using (v10RouteAt_left_star hstar0).2.2.1
        have hmt : MergedAt C r m := (v10RouteAt_left_star hstar).1
        have hR : (v10RightSlot C r m).isSome = true := by rw [v10RightSlot_merge hS hm (by omega) hmt]; rfl
        rw [v10RightSlot_isSome, hsm] at hR; cases hR
      · cases hu
  have hwin : RunWinInv C r E (m + 1) Wx U anchor S.nextFrontier :=
    runWin_step_advance_core hS (by omega) H Esep W hWx hU hGproc hp hq p.closeTNow hGt hs hr
      (fun u hu => ⟨v10LeftSlot_mem hS (by omega) hend (hrn.symm.trans hu), by omega⟩)
      hrNext_carry
      (fun u hu => Finset.mem_union_left _ (by simpa only [htS] using (Finset.mem_sdiff.mp hu).1))
      (fun u hu hnfl _ => Finset.mem_sdiff.mpr ⟨by simpa only [htS] using hu, hnfl⟩)
  have hown' := hGproc.symm ▸ ownedBefore_colNextProc hg ht hnm1 hhasT hS hm (by change m + 3 ≤ intLen C r; omega) hown
  have hsound : ∀ dp,
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) S.nextFrontier base
        (pendingFrom C r (m + 1)) (stepColP p dp) := fun dp hd kv hkv hgt =>
    AnchoredPrepay.RealizesPre.shrink (pendingFrom_antitone (by omega : m ≤ m + 1))
      ((AnchoredPrepay.SoundDP10Pre.stepCol S H.hbase (H.hanchor.trans H.hbase) hd) kv hkv hgt)
  refine ⟨S.nextFrontier, hready, hwin, hown', ?_⟩
  rcases hroute with ⟨hus, hte⟩ | ⟨_, hus, hte⟩
  · simpa only [stepColP, p, readyParams, hus, hte, hstar, hlook] using hsound
  · apply AnchoredPrepay.discounted_step_transport (readyParams C r m F) te hte.symm
    simpa only [stepColP, p, readyParams, hus, hstar, hlook] using hsound

/-- **Window-Preserving Frozen Interior Step (`runReady_step_frozen_win`):**
Executes one interior frozen column step while preserving `RunReady`, `RunWinInv`, `OwnedBefore`,
and `AnchoredPrepay.SoundDP10Pre`. -/
theorem runReady_step_frozen_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged base Wx U : Finset Plane} {E n : ℕ} {F : RunFrontier M}
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base (n + 1) F)
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E (n + 1) Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hE : n + 5 ≤ E) (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged (nextPaidBase C r (n + 1) base) (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (nextPaidBase C r (n + 1) base)
          (pendingFrom C r (n + 2))
          (stepColP ((v10RawBranch C r n).params (v10EffectiveRawState C r n)
            (v10ColState C r (n + 2))) dp)) := by
  set r := cycShift (numIntervals_pos C) r0 t
  have hend : n + 5 ≤ intLen C r := by have := W.hE_le; omega
  have hstep : ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged (nextPaidBase C r (n + 1) base) (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (nextPaidBase C r (n + 1) base)
          (pendingFrom C r (n + 2)) (stepColP (readyParams C r (n + 1) F) dp)) := by
    cases hr : (v10RouteAt C r (n + 1)).uR with
    | false =>
      simpa only [nextPaidBase, hr, Bool.false_eq_true, ite_false] using
        runReady_step_noLookahead_win hg ht hnm1 hhasT hS H Esep W hWx hU hown (by omega) hreal hr
    | true =>
      simpa only [nextPaidBase, hr, ite_true] using
        runReady_step_lookahead_win hg ht hnm1 hhasT hS H Esep W hWx hU hown hE hreal hr
  obtain ⟨G, hready, hwin, hown', hs⟩ := hstep
  refine ⟨G, hready, hwin, hown', ?_⟩
  apply AnchoredPrepay.physical_step_transport
  simpa only [H.params_eq hS (by omega)] using hs

/-- **Window-Preserving Interior Fixpoint Induction (`clean_v10_exact_interior_win`):**
Executes `L` interior columns against a closed `FixPoolTable`, propagating `RunReady`, `RunWinInv`,
`OwnedBefore`, and `AnchoredPrepay.SoundPool10Pre`. -/
theorem clean_v10_exact_interior_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap L E : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (hE : L + 4 ≤ E) (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {anchor initialCharged base Wx U : Finset Plane} {F : RunFrontier M}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base 1 F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E 1 Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C (cycShift (numIntervals_pos C) r0 t))
      F base (pendingFrom C (cycShift (numIntervals_pos C) r0 t) 1)
      (T.poolAt (ctrlOf (v10EffectiveState C (cycShift (numIntervals_pos C) r0 t) cap 0)))) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged nextBase (L + 1) G ∧
      RunWinInv C r E (L + 1) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (L + 1))
        (T.poolAt (ctrlOf (v10EffectiveState C r cap L))) := by
  set r := cycShift (numIntervals_pos C) r0 t
  induction L with
  | zero => exact ⟨base, F, H, W, hown, hpool⟩
  | succ L ih =>
    obtain ⟨base', G, hready, hwin, hown', d, hd, hsound⟩ := ih (by omega)
    obtain ⟨G', hready', hwin', hown'', hstep⟩ :=
      runReady_step_frozen_win hg ht hnm1 hhasT hS hready Esep hwin hWx hU hown' (by omega) hreal
    have hedge := v10_effective_table_edge hS T ctrlOf allowedFirst hcov hfirst (n := L)
      (by have := W.hE_le; omega) hcap
    have hc := T.edge_sound hT hedge
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    exact ⟨_, G', hready', hwin', hown'', w, hw,
      AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstep d hsound)⟩

private lemma effectiveLast_step_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged base Wx U : Finset Plane} {E m : ℕ} {F : RunFrontier M}
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base m F)
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E m Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hE : m + 3 ≤ E) (hlast : v10ColState C (cycShift (numIntervals_pos C) r0 t) (m + 1) = .st1R) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ G : RunFrontier M,
      RunTerminal C r anchor initialCharged (m + 1) G ∧
      RunWinInv C r E (m + 1) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (m + 3 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt none ∅) ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base (pendingFrom C r (m + 1))
          (stepColP { readyParams C r m F with qExtK := 1 } dp)) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hm : 1 ≤ m := W.hm_pos
  have hend : m + 3 ≤ intLen C r := by have := W.hE_le; omega
  have hnm : ¬ MergedAt C r m := by
    simpa only [Nat.add_sub_cancel] using singleRight_not_incoming hS (by omega) hend hlast
  have ht_none : columnMerged C r m = none := by simp [columnMerged, hnm]
  have hr_none : columnLeftOpen C r m = none := by
    simp [columnLeftOpen, hnm, v10LeftSlot, hlast, V10ColState.hasL]
  have hs_eq : columnRightOpen C r m = v10RightSlot C r m := by simp [columnRightOpen, hnm]
  have hrn_F : F.rNext = none := by
    rw [H.hrn]
    split
    · rfl
    · split
      · rename_i hstar
        have hh := (v10RouteAt_left_star hstar).2.2.2.1
        rw [show m - 1 + 2 = m + 1 by omega, hlast] at hh; cases hh
      · rfl
  have hproc_m : ∀ x ∈ F.proc, ProcessedAt C r anchor (m + 1 - 1) x := by
    simpa only [Nat.add_sub_cancel] using H.hproc
  have hdef := singleRight_upper_disjoint_deferred hS (by omega) hend hlast hproc_m
    (fun u hu => (Esep.pending u hu).1)
    (fun u hu => let hh := H.previous_right hS hm (by omega) hu; ⟨m - 1, by omega, by omega, hh.2.2.1⟩)
    (fun u hu => ⟨m, hm, by omega, v10LeftSlot_mem hS hm (by omega) (H.current_left hm hu)⟩)
    hrn_F
  let F' := chargePrepaid F (v10Upper C r (m + 1)) (fun _ hu => apexUpper_mem_X hu) hdef
  have hpCh : ivP C r (m + 1) ∉ F'.charged := fun hu => (Finset.mem_union.mp hu).elim
    (H.future_p hS Esep hm (by omega : m < m + 1) (by omega)).2
    (fun h => upper_ne_p hS (by omega) hend (by omega) h rfl)
  have hqCh : ivQ C r (m + 1) ∉ F'.charged := fun hu => (Finset.mem_union.mp hu).elim
    (H.future_q hS Esep hm (by omega : m < m + 1) (by omega)).2
    (fun h => upper_ne_q hS (by omega) hend (by omega) h rfl)
  have hp2Ch : ivP C r (m + 2) ∉ F'.charged := fun hu => (Finset.mem_union.mp hu).elim
    (H.future_p hS Esep hm (by omega : m < m + 2) (by omega)).2
    (fun h => upper_ne_p hS (by omega) hend (by omega) h rfl)
  have hq2Ch : ivQ C r (m + 2) ∉ F'.charged := fun hu => (Finset.mem_union.mp hu).elim
    (H.future_q hS Esep hm (by omega : m < m + 2) (by omega)).2
    (fun h => upper_ne_q hS (by omega) hend (by omega) h rfl)
  have hp0 := Esep.p (m + 1) (by omega) (by omega)
  have hq0 := Esep.q (m + 1) (by omega) (by omega)
  let S := geometricTerminalColStep hS (F := F') hm hend H.hproc (H.hanchor.trans H.hbase)
    (fun u hu => (Esep.pending u hu).1) H.hp H.hq (H.provenance hm) H.previous_active
    (fun u hu => let h := H.previous_right hS hm (by omega) hu; ⟨h.1, h.2.1⟩)
    (fun u hu => H.current_left hm hu) H.tracks_previous
    (fun x hx => ⟨hp0.2.2 x hx, fun he => hp0.1 (he ▸ hx)⟩)
    (fun x hx => ⟨hq0.2.2 x hx, fun he => hq0.1 (he ▸ hx)⟩)
    (fun h => False.elim (hnm h)) hpCh hqCh hp2Ch hq2Ch
    (fun h => False.elim (hnm h)) hlast none (fun _ hu => by cases hu) false false 0
    (fun _ _ _ h => False.elim (hnm h)) (fun h => False.elim (hnm h))
  let G := S.nextFrontier
  have hGproc : G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) := rfl
  have hF'ch_eq : F'.charged = F.charged ∪ v10Upper C r (m + 1) := rfl
  have hGch_eq : G.charged = colNextCharged F' (columnMerged C r m) false \
      colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) none := rfl
  have hGch_sub : G.charged ⊆ colNextCharged F (columnMerged C r m) false ∪ v10Upper C r (m + 1) := by
    intro u hu
    have hmem := (Finset.mem_sdiff.mp (hGch_eq ▸ hu)).1
    rw [ht_none] at hmem ⊢
    unfold colNextCharged at hmem ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, mem_insOpt_ew, Finset.mem_insert,
      hF'ch_eq, Finset.mem_union] at hmem ⊢
    rcases hmem with h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr h
  have hGch_sup : ∀ u ∈ colNextCharged F (columnMerged C r m) false,
      u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ pendingFrom C r (m + 1) → u ∈ G.charged := by
    intro u hu hnfl _
    rw [hGch_eq]
    refine Finset.mem_sdiff.mpr ⟨?_, hnfl⟩
    rw [ht_none] at hu ⊢
    unfold colNextCharged at hu ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, mem_insOpt_ew, Finset.mem_insert,
      hF'ch_eq, Finset.mem_union] at hu ⊢
    rcases hu with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hupper_in_G : v10Upper C r (m + 1) ⊆ G.charged := by
    intro u hu
    rw [hGch_eq]
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [ht_none]; unfold colNextCharged
      simp only [Bool.false_eq_true, ↓reduceIte, mem_insOpt_ew, Finset.mem_insert,
        hF'ch_eq, Finset.mem_union]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))
    · rw [hr_none, hs_eq]; unfold colFlanks; simp only [mem_insOpt_ew, Finset.notMem_empty, or_false]
      rintro (hs0 | h | h)
      · have hU_m := v10RightSlot_mem hS hm (by omega) hs0
        have hu' := hu; rw [v10Upper_eq (by omega)] at hu'
        have hd2 : dist (ivQ C r (m + 1)) u = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu').1).2
        have he : u = mergedApex C r m := (upper_adj_next_iff hS hm (by omega) hU_m).mp hd2
        exact hnm ⟨he ▸ apexUpper_mem_X hu, fun hn => upper_ne_p hS (by omega) hend (by omega) hu (he.trans hn)⟩
      · cases h
      · cases h
  have hterm : RunTerminal C r anchor initialCharged (m + 1) G :=
    H.terminal_layout hS hm hend hGproc rfl rfl
      (by change (if false then none else columnMerged C r m) = _; simp [hlast, ht_none])
      rfl rfl rfl hGch_sub
  have hwin : RunWinInv C r E (m + 1) Wx U anchor G :=
    runWin_step_advance_core hS hE H Esep W hWx hU hGproc rfl rfl false
      rfl rfl rfl (fun _ hu => by cases hu) (fun _ hu => by rw [hrn_F] at hu; cases hu)
      hGch_sub hGch_sup
  have hown' := hGproc.symm ▸ ownedBefore_colNextProc hg ht hnm1 hhasT hS hm (by change m + 3 ≤ intLen C r; omega) hown
  have hpend_done : m + 3 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt none ∅ := by
    intro heq u hu
    have hne : u ∉ pendingFrom C r (m + 1) := by
      have hemp := pendingFrom_end_empty (by omega : 3 ≤ intLen C r)
      rw [show intLen C r - 2 = m + 1 by omega] at hemp; simp [hemp]
    rcases Finset.mem_union.mp (hwin.hpending_cov u hu hne) with hcd | hR
    · exact Finset.mem_union_left _ hcd
    · rcases mem_insOpt_ew.mp hR with hR | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hupper_in_G (v10RightSlot_mem hS (by omega) hend hR)))
      · exact False.elim (Finset.notMem_empty _ h0)
  have hsound : ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base (pendingFrom C r (m + 1))
        (stepColP { readyParams C r m F with qExtK := 1 } dp) := by
    intro dp hd kv hkv hgt
    have hrest := AnchoredPrepay.SoundDP10Pre.restore_terminal_singleRight hS (by omega) hend hlast hproc_m hdef hd
    have hstep := AnchoredPrepay.SoundDP10Pre.stepCol S H.hbase (H.hanchor.trans H.hbase) hrest
    have hsimp : stepColP { readyParams C r m F with qExtK := 1 } dp =
        DP10.stepCol (v10ColState C r m).is3 F'.tPrev.isSome (columnMerged C r m).isSome false false
          F'.sPrev.isSome (columnRightOpen C r m).isSome F'.rCur.isSome (columnLeftOpen C r m).isSome
          false 0 (effectiveLast (v10ColState C r (m + 1))).qExt dp := by
      unfold stepColP
      have h1 : ({ readyParams C r m F with qExtK := 1 }).uS = false := by simp [readyParams, v10RouteAt, hnm]
      have h2 : ({ readyParams C r m F with qExtK := 1 }).uR = false := by simp [readyParams, v10RouteAt, hnm]
      have h3 : ({ readyParams C r m F with qExtK := 1 }).closeTNow = false := by simp [readyParams, hlast, V10ColState.is3]
      have h4 : ({ readyParams C r m F with qExtK := 1 }).te = 0 := by simp [readyParams, v10RouteAt, hnm, FrozenBudget.value]
      have h5 : (effectiveLast (v10ColState C r (m + 1))).qExt = 1 := by simp [hlast, effectiveLast, V10ColState.qExt]
      rw [h1, h2, h3, h4, h5]; rfl
    rw [hsimp] at hkv
    exact AnchoredPrepay.RealizesPre.shrink (pendingFrom_antitone (by omega : m ≤ m + 1)) (hstep kv hkv hgt)
  exact ⟨G, hterm, hwin, hown', hpend_done, hsound⟩

/-- **Window-Preserving Final Normalized Column Step (`runReady_finish_frozen_win`):**
Executes the final column `n + 2` with `effectiveLast` normalization across all 3 physical cases
(`.st1R` restoration, `uR = false`, `uR = true`), preserving `RunTerminal`, `RunWinInv`,
`OwnedBefore`, exact `entryPending` closure (`sM = none` when `.st1R`, else `v10RightSlot`),
and `AnchoredPrepay.SoundDP10Pre`. -/
theorem runReady_finish_frozen_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged base Wx U : Finset Plane} {cap E n : ℕ} {F : RunFrontier M}
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base (n + 1) F)
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E (n + 1) Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hE : n + 4 ≤ E) (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3) :
    let r := cycShift (numIntervals_pos C) r0 t
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunTerminal C r anchor initialCharged (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (n + 4 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt sM ∅) ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.params s c) dp)) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hend : n + 4 ≤ intLen C r := by have := W.hE_le; omega
  let s := v10EffectiveState C r cap n
  let c := effectiveLast (v10ColState C r (n + 2))
  let b := frozenFinishBranch s (v10RawBranch C r n)
  have hroute := (v10RawBranch_spec hS hend).2
  have hbu : (v10RawBranch C r n).uR = (v10RouteAt C r (n + 1)).uR := congrArg V10Route.uR hroute
  have transport : ∀ {G : RunFrontier M} {nextBase : Finset Plane},
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.physicalParams (v10EffectiveRawState C r n) c) dp)) →
      ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.params s c) dp) := fun hphys => by
    simpa only [s, v10EffectiveState, frozenNormalize_params] using
      AnchoredPrepay.physical_step_transport (v10EffectiveRawState C r n) c b hphys
  by_cases hlast : v10ColState C r (n + 2) = .st1R
  · have hnm : ¬ MergedAt C r (n + 1) := by
      simpa only [show n + 2 - 1 = n + 1 by omega] using singleRight_not_incoming hS (by omega) hend hlast
    have hbr : (v10RawBranch C r n).uR = false := by rw [hbu]; simp [v10RouteAt, hnm]
    have hb_eq : b = v10RawBranch C r n := by simp [b, frozenFinishBranch, hbr]
    obtain ⟨G, hterm, hwin, hown', hpend_done, hsound⟩ :=
      effectiveLast_step_win hg ht hnm1 hhasT hS H Esep W hWx hU hown hE hlast
    refine ⟨base, G, hterm, hwin, hown', by simpa only [hlast, ↓reduceIte] using hpend_done, transport ?_⟩
    have hpe : { readyParams C r (n + 1) F with qExtK := 1 } =
        b.physicalParams (v10EffectiveRawState C r n) c := by
      rw [H.params_eq hS hend, hlast, ← effectiveLast_physicalParams, hb_eq]
      simp only [c, hlast]
    have hsound' : ∀ dp,
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base (pendingFrom C r (n + 2))
          (stepColP { readyParams C r (n + 1) F with qExtK := 1 } dp) := hsound
    rwa [hpe] at hsound'
  · have hc_eq : c = v10ColState C r (n + 2) := effectiveLast_eq_self hlast
    cases hstar : (v10RouteAt C r (n + 1)).uR with
    | false =>
      have hb_eq : b = v10RawBranch C r n := by simp [b, frozenFinishBranch, hbu, hstar]
      obtain ⟨G, hready, hwin, hown', hsound⟩ :=
        runReady_step_noLookahead_win hg ht hnm1 hhasT hS H Esep W hWx hU hown hE hreal hstar
      have hpend_done : n + 4 = intLen C r →
          entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅ := by
        intro heq u hu
        have hne : u ∉ pendingFrom C r (n + 2) := by
          have hemp := pendingFrom_end_empty (by omega : 3 ≤ intLen C r)
          rw [show intLen C r - 2 = n + 2 by omega] at hemp; simp [hemp]
        exact hwin.hpending_cov u hu hne
      have hrnG : G.rNext = none := by
        have hrn : G.rNext = if n + 2 = 1 then none else if (v10RouteAt C r (n + 2 - 1)).uR = true then v10LeftSlot C r (n + 3) else none := hready.hrn
        rw [hrn, show n + 2 - 1 = n + 1 by omega]
        simp [hstar]
      refine ⟨insOpt (columnMerged C r (n + 1)) base, G,
        hready.to_terminal (by omega) hrnG,
        hwin, hown', by simpa only [hlast, ↓reduceIte] using hpend_done, transport ?_⟩
      have hpe : readyParams C r (n + 1) F = b.physicalParams (v10EffectiveRawState C r n) c := by
        rw [H.params_eq hS hend, hb_eq, hc_eq]
      have hsound' : ∀ dp,
          AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
          AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r (n + 1)) base)
            (pendingFrom C r (n + 2)) (stepColP (readyParams C r (n + 1) F) dp) := hsound
      rwa [hpe] at hsound'
    | true =>
      have hh := v10RouteAt_left_star hstar
      have hnext : v10ColState C r (n + 2) = .st1L := hh.2.2.1
      have hbe : (v10RawBranch C r n).budget.exists = true :=
        (congrArg (fun x : V10Route => x.budget.exists) hroute).trans ((v10RouteAt_exists_iff (n + 1)).mpr hh.1)
      have hbp := frozenFinishBranch_physicalParams s (v10EffectiveRawState C r n) c
        (v10RawBranch C r n) (hbu.trans hstar) hbe
      obtain ⟨G, hgp, hp, hq, hgt, hgr, hgrn, hgs, hch, hsound⟩ :=
        H.finish_leftStar hS Esep (by omega) hend hreal hstar
      have hterm : RunTerminal C r anchor initialCharged (n + 2) G :=
        H.terminal_layout hS (by omega) hend hgp hp hq
          (by simpa only [show n + 1 + 1 = n + 2 by omega, hnext, reduceCtorEq, ite_false] using hgt)
          (by simpa [columnRightOpen, hh.1] using hgs)
          (by simpa [columnLeftOpen, hh.1] using hgr) hgrn (by rw [hch]; exact Finset.subset_union_left)
      have hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u := by
        intro u hu; exfalso
        have h1 := H.hrn; rw [h1] at hu
        split at hu
        · cases hu
        · split at hu
          · rename_i hstar0
            have hsm : v10ColState C r (n + 1) = .st1L := by
              simpa [show n + 1 - 1 + 1 = n + 1 by omega] using (v10RouteAt_left_star hstar0).2.2.1
            have hR : (v10RightSlot C r (n + 1)).isSome = true := by
              rw [v10RightSlot_merge hS (by omega) hend hh.1]; rfl
            rw [v10RightSlot_isSome, hsm] at hR; cases hR
          · cases hu
      have hwin : RunWinInv C r E (n + 2) Wx U anchor G :=
        runWin_step_advance_core hS hE H Esep W hWx hU hgp hp hq false
          hgt (by simpa [columnRightOpen, hh.1] using hgs) (by simpa [columnLeftOpen, hh.1] using hgr)
          (fun _ hu => by rw [hgrn] at hu; cases hu) hrNext_carry
          (by rw [hch]; exact Finset.subset_union_left) (fun u hu _ _ => hch ▸ hu)
      have hown' := hgp.symm ▸ ownedBefore_colNextProc hg ht hnm1 hhasT hS (by omega) hend hown
      have hpend_done : n + 4 = intLen C r →
          entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅ := by
        intro heq u hu
        have hne : u ∉ pendingFrom C r (n + 2) := by
          have hemp := pendingFrom_end_empty (by omega : 3 ≤ intLen C r)
          rw [show intLen C r - 2 = n + 2 by omega] at hemp; simp [hemp]
        exact hwin.hpending_cov u hu hne
      refine ⟨base, G, hterm, hwin, hown', by simpa only [hlast, ↓reduceIte] using hpend_done, transport ?_⟩
      rw [show b.physicalParams (v10EffectiveRawState C r n) c =
        { (v10RawBranch C r n).physicalParams (v10EffectiveRawState C r n) c with uR := false, te := 3 } from hbp]
      simpa only [H.params_eq hS hend, hc_eq, Nat.add_assoc] using hsound

/-- **Window-Preserving Final Open6 Column Step (`runReady_finish_open6_win`) — NO `effectiveLast`!**
Executes the final column `n + 2` before an `Open6` exit WITHOUT `effectiveLast` normalization
(preserving `.st1R`'s uncharged right flank `v10RightSlot C r (n + 2)` for `extractRunToOpen6`). -/
theorem runReady_finish_open6_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged base Wx U : Finset Plane} {cap E n : ℕ} {F : RunFrontier M}
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base (n + 1) F)
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E (n + 1) Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hE : n + 4 ≤ E) (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3) :
    let r := cycShift (numIntervals_pos C) r0 t
    let s := v10EffectiveState C r cap n
    let c := v10ColState C r (n + 2)
    let b := frozenFinishBranch s (v10RawBranch C r n)
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunTerminal C r anchor initialCharged (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (n + 4 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅) ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.params s c) dp)) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hend : n + 4 ≤ intLen C r := by have := W.hE_le; omega
  let s := v10EffectiveState C r cap n
  let c := v10ColState C r (n + 2)
  let b := frozenFinishBranch s (v10RawBranch C r n)
  have hroute := (v10RawBranch_spec hS hend).2
  have hbu : (v10RawBranch C r n).uR = (v10RouteAt C r (n + 1)).uR := congrArg V10Route.uR hroute
  have transport : ∀ {G : RunFrontier M} {nextBase : Finset Plane},
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.physicalParams (v10EffectiveRawState C r n) c) dp)) →
      ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.params s c) dp) := fun hphys => by
    simpa only [s, v10EffectiveState, frozenNormalize_params] using
      AnchoredPrepay.physical_step_transport (v10EffectiveRawState C r n) c b hphys
  cases hstar : (v10RouteAt C r (n + 1)).uR with
  | false =>
    have hb_eq : b = v10RawBranch C r n := by simp [b, frozenFinishBranch, hbu, hstar]
    obtain ⟨G, hready, hwin, hown', hsound⟩ :=
      runReady_step_noLookahead_win hg ht hnm1 hhasT hS H Esep W hWx hU hown hE hreal hstar
    have hpend_done : n + 4 = intLen C r →
        entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅ := by
      intro heq u hu
      have hne : u ∉ pendingFrom C r (n + 2) := by
        have hemp := pendingFrom_end_empty (by omega : 3 ≤ intLen C r)
        rw [show intLen C r - 2 = n + 2 by omega] at hemp; simp [hemp]
      exact hwin.hpending_cov u hu hne
    have hrnG : G.rNext = none := by
      have hrn : G.rNext = if n + 2 = 1 then none else if (v10RouteAt C r (n + 2 - 1)).uR = true then v10LeftSlot C r (n + 3) else none := hready.hrn
      rw [hrn, show n + 2 - 1 = n + 1 by omega]
      simp [hstar]
    refine ⟨insOpt (columnMerged C r (n + 1)) base, G,
      hready.to_terminal (by omega) hrnG,
      hwin, hown', hpend_done, transport ?_⟩
    have hpe : readyParams C r (n + 1) F = b.physicalParams (v10EffectiveRawState C r n) c := by
      rw [H.params_eq hS hend, hb_eq]
    have hsound' : ∀ dp,
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r (n + 1)) base)
          (pendingFrom C r (n + 2)) (stepColP (readyParams C r (n + 1) F) dp) := hsound
    rwa [hpe] at hsound'
  | true =>
    have hh := v10RouteAt_left_star hstar
    have hnext : v10ColState C r (n + 2) = .st1L := hh.2.2.1
    have hbe : (v10RawBranch C r n).budget.exists = true :=
      (congrArg (fun x : V10Route => x.budget.exists) hroute).trans ((v10RouteAt_exists_iff (n + 1)).mpr hh.1)
    have hbp := frozenFinishBranch_physicalParams s (v10EffectiveRawState C r n) c
      (v10RawBranch C r n) (hbu.trans hstar) hbe
    obtain ⟨G, hgp, hp, hq, hgt, hgr, hgrn, hgs, hch, hsound⟩ :=
      H.finish_leftStar hS Esep (by omega) hend hreal hstar
    have hterm : RunTerminal C r anchor initialCharged (n + 2) G :=
      H.terminal_layout hS (by omega) hend hgp hp hq
        (by simpa only [show n + 1 + 1 = n + 2 by omega, hnext, reduceCtorEq, ite_false] using hgt)
        (by simpa [columnRightOpen, hh.1] using hgs)
        (by simpa [columnLeftOpen, hh.1] using hgr) hgrn (by rw [hch]; exact Finset.subset_union_left)
    have hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u := by
      intro u hu; exfalso
      have h1 := H.hrn; rw [h1] at hu
      split at hu
      · cases hu
      · split at hu
        · rename_i hstar0
          have hsm : v10ColState C r (n + 1) = .st1L := by
            simpa [show n + 1 - 1 + 1 = n + 1 by omega] using (v10RouteAt_left_star hstar0).2.2.1
          have hR : (v10RightSlot C r (n + 1)).isSome = true := by
            rw [v10RightSlot_merge hS (by omega) hend hh.1]; rfl
          rw [v10RightSlot_isSome, hsm] at hR; cases hR
        · cases hu
    have hwin : RunWinInv C r E (n + 2) Wx U anchor G :=
      runWin_step_advance_core hS hE H Esep W hWx hU hgp hp hq false
        hgt (by simpa [columnRightOpen, hh.1] using hgs) (by simpa [columnLeftOpen, hh.1] using hgr)
        (fun _ hu => by rw [hgrn] at hu; cases hu) hrNext_carry
        (by rw [hch]; exact Finset.subset_union_left) (fun u hu _ _ => hch ▸ hu)
    have hown' := hgp.symm ▸ ownedBefore_colNextProc hg ht hnm1 hhasT hS (by omega) hend hown
    have hpend_done : n + 4 = intLen C r →
        entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅ := by
      intro heq u hu
      have hne : u ∉ pendingFrom C r (n + 2) := by
        have hemp := pendingFrom_end_empty (by omega : 3 ≤ intLen C r)
        rw [show intLen C r - 2 = n + 2 by omega] at hemp; simp [hemp]
      exact hwin.hpending_cov u hu hne
    refine ⟨base, G, hterm, hwin, hown', hpend_done, transport ?_⟩
    rw [show b.physicalParams (v10EffectiveRawState C r n) c =
      { (v10RawBranch C r n).physicalParams (v10EffectiveRawState C r n) c with uR := false, te := 3 } from hbp]
    simpa only [H.params_eq hS hend, c, Nat.add_assoc] using hsound

/-- **Complete Multi-Column Window Table Execution (`clean_v10_exact_table_run_win`):**
Runs `clean_v10_exact_interior_win` + `runReady_finish_frozen_win` against a closed `FixPoolTable`,
producing `RunEndLayout`, `RunWinInv`, `OwnedBefore`, exact `entryPending` closure, and
`PrefixPrepay.SoundPool10Pre` at the normalized final control state. -/
theorem clean_v10_exact_table_run_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap E n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (hE : n + 4 ≤ E) (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {anchor initialCharged base Wx U : Finset Plane} {F : RunFrontier M}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base 1 F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E 1 Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C (cycShift (numIntervals_pos C) r0 t))
      F base (pendingFrom C (cycShift (numIntervals_pos C) r0 t) 1)
      (T.poolAt (ctrlOf (v10EffectiveState C (cycShift (numIntervals_pos C) r0 t) cap 0)))) :
    let r := cycShift (numIntervals_pos C) r0 t
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let finalState := frozenNormalize cap (frozenAdvance s (n + 2) c b)
    let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
    ∃ G : RunFrontier M,
      RunEndLayout C r anchor initialCharged (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (n + 4 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt sM ∅) ∧
      PrefixPrepay.SoundPool10Pre G anchor (entryPending C r) (T.poolAt (ctrlOf finalState)) := by
  have hend : n + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by
    have := W.hE_le; omega
  obtain ⟨base', F', hr, hw, ho, hpool'⟩ :=
    clean_v10_exact_interior_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hcov hfirst
      hE hcap hreal Esep H W hWx hU hown hpool
  obtain ⟨nextBase, G, hterm, hwin, hown', hpend, hstep⟩ :=
    runReady_finish_frozen_win hg ht hnm1 hhasT hS hr Esep hw hWx hU ho hE hreal (cap := cap)
  have hedge := v10_effectiveLast_table_edge hS T ctrlOf allowedFirst hcov hfirst hend hcap
  have hchk := T.edge_sound hT hedge
  obtain ⟨d, hd, hs⟩ := hpool'
  obtain ⟨w, hw', hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  have hsound := AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstep d hs)
  exact ⟨G, runTerminal_to_endLayout hterm, hwin, hown', hpend, w, hw',
    fun kv hk hv => (hsound kv hk hv).to_anchor⟩

/-- **Complete Multi-Column Window Open6 Table Execution (`clean_v10_exact_open6_run_win`):**
Same as `clean_v10_exact_table_run_win` but WITHOUT `effectiveLast` normalization on the final
column (using `v10_effective_terminal_table_edge`), ready for `extractRunToOpen6`. -/
theorem clean_v10_exact_open6_run_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap E n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (hE : n + 4 ≤ E) (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {anchor initialCharged base Wx U : Finset Plane} {F : RunFrontier M}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base 1 F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E 1 Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C (cycShift (numIntervals_pos C) r0 t))
      F base (pendingFrom C (cycShift (numIntervals_pos C) r0 t) 1)
      (T.poolAt (ctrlOf (v10EffectiveState C (cycShift (numIntervals_pos C) r0 t) cap 0)))) :
    let r := cycShift (numIntervals_pos C) r0 t
    let s := v10EffectiveState C r cap n
    let c := v10ColState C r (n + 2)
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let finalState := frozenNormalize cap (frozenAdvance s (n + 2) c b)
    ∃ G : RunFrontier M,
      RunEndLayout C r anchor initialCharged (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (n + 4 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅) ∧
      PrefixPrepay.SoundPool10Pre G anchor (entryPending C r) (T.poolAt (ctrlOf finalState)) := by
  have hend : n + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by
    have := W.hE_le; omega
  obtain ⟨base', F', hr, hw, ho, hpool'⟩ :=
    clean_v10_exact_interior_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hcov hfirst
      hE hcap hreal Esep H W hWx hU hown hpool
  obtain ⟨nextBase, G, hterm, hwin, hown', hpend, hstep⟩ :=
    runReady_finish_open6_win hg ht hnm1 hhasT hS hr Esep hw hWx hU ho hE hreal (cap := cap)
  have hedge := v10_effective_terminal_table_edge hS T ctrlOf allowedFirst hcov hfirst hend hcap
  have hchk := T.edge_sound hT hedge
  obtain ⟨d, hd, hs⟩ := hpool'
  obtain ⟨w, hw', hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  have hsound := AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstep d hs)
  exact ⟨G, runTerminal_to_endLayout hterm, hwin, hown', hpend, w, hw',
    fun kv hk hv => (hsound kv hk hv).to_anchor⟩

private lemma v10RightSlot_far_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r) {i m : ℕ}
    (him : i + 2 ≤ m) (hend : m + 2 ≤ intLen C r) (hmt : MergedAt C r i)
    {u : Plane} (hR : v10RightSlot C r m = some u) :
    dist (mergedApex C r i) u ≠ 1 ∧ mergedApex C r i ≠ u := by
  classical
  have hhasR : (v10ColState C r m).hasR = true := by rw [← v10RightSlot_isSome, hR]; rfl
  have hU := v10RightSlot_mem hS (by omega) hend hR
  by_cases hcard : 2 ≤ (v10Upper C r m).card
  · obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega) hend (v10_positive_of_slot (Or.inr hhasR))
    have he : A.s = u := by simpa [v10RightSlot, hhasR, v10RightPoint, hA] using hR
    have hgt := OuterV10ExecRun.SpanUpperAngles.right_far_merged hS him hend A hcard hmt
    rw [he] at hgt
    exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩
  · have hc1 : (v10Upper C r m).card = 1 := by
      have hpos := Finset.Nonempty.card_pos ⟨u, hU⟩; omega
    have h1 : mergedApex C r m ∈ v10Upper C r m := by
      unfold v10ColState at hhasR
      split_ifs at hhasR <;> simp_all [V10ColState.hasR]
    have heu : u = mergedApex C r m := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      rw [hw, Finset.mem_singleton] at hU
      have hm_eq := Finset.mem_singleton.mp (hw ▸ h1)
      exact hU.trans hm_eq.symm
    rw [heu]
    have hmt_m : MergedAt C r m :=
      ⟨apexUpper_mem_X h1, upper_ne_p hS (by omega) hend (by omega) h1⟩
    exact merged_far_merged hS him hend hmt hmt_m

private lemma v10LeftSlot_not_next_end {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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

/-- Build a `PrepayExtractPbStep` uniformly from any `RunEndLayout` + `RunEntrySeparation`
at `m = intLen C r - 2` (`1 ≤ m`, covering both `intLen = 3` and `intLen ≥ 4`). -/
theorem runWin_build_extractStep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r)
    {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (Esep : RunEntrySeparation C r anchor initialCharged)
    (H : RunEndLayout C r anchor initialCharged m F) (hmE : m + 2 = intLen C r)
    (sM : Option Plane)
    (hsM_sub : ∀ sm, sM = some sm → v10RightSlot C r m = some sm)
    (M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex))
    (hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex))
    (ht_eq : F.tPrev.isSome = true → t_Mm1_ex = true)
    (hst3 : sM.isSome = true → st_M_is_3 = (v10ColState C r m).is3) :
    Nonempty { S : PrepayExtractPbStep F anchor (entryPending C r)
      M_ge_2 has_R_Mm1 sM.isSome has_L_M t_Mm1_ex st_M_is_3 leave_s //
      S.pB = ivP C r (m + 1) ∧ S.qB = ivQ C r (m + 1) ∧ S.sM = sM } := by
  classical
  have hm : 1 ≤ m := H.hm
  have hend : 3 ≤ intLen C r := by omega
  have htriM : isTriEdge M.X C (intVert C r m) := hS.htri m (by omega)
  have htriB : isTriEdge M.X C (intVert C r (m + 1)) := hS.htri (m + 1) (by omega)
  have hp_not_proc : ∀ j, m < j → j ≤ intLen C r → ivP C r j ∉ F.proc := by
    intro j hj hjD hx
    rcases H.hproc _ hx with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
    · exact (Esep.p j (by omega) hjD).1 hxA
    · by_cases hij : i + 1 = j
      · have hd := C.edge_dist_one (intVert C r i)
        rw [next_intVert, hij] at hd
        change dist (ivP C r i) (ivP C r j) = 1 at hd
        rw [he, dist_self] at hd; norm_num at hd
      · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := j) (by omega) hjD).2.2 he.symm
    · by_cases hij : i + 1 = j
      · have hd := (ivQ_dists C r i).2
        rw [hij, he, dist_self] at hd; norm_num at hd
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := j) (by omega) hjD).2.2 he.symm
    · exact upper_ne_p hS hi1 (by omega) hjD (v10RightSlot_mem hS hi1 (by omega)
        (v10RightSlot_merge hS hi1 (by omega) hmt)) he.symm
  have hp_not_ch : ∀ j, m < j → j ≤ intLen C r → ivP C r j ∉ F.charged := by
    intro j hj hjD hc
    rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU⟩
    · exact (Esep.p j (by omega) hjD).2.1 hc0
    · exact hp_not_proc j hj hjD hx
    · exact upper_ne_p hS hi1 (by omega) hjD hU rfl
  have hqB_not_proc : ivQ C r (m + 1) ∉ F.proc := by
    intro hx
    rcases H.hproc _ hx with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
    · exact (Esep.q (m + 1) (by omega) (by omega)).1 hxA
    · exact (interval_p_q_dist_gt_one_right C r hS.hT (j₁ := i) (j₂ := m + 1) (by omega) (by omega)).2.2 he.symm
    · by_cases him : i = m
      · rw [him] at he
        have hd := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
          (by rw [prev_intVert_succ]; exact htriM) htriB).1
        rw [prev_intVert_succ, next_intVert] at hd; exact hd he.symm
      · exact (interval_q_q_dist_gt_one C r hS.hT (j₁ := i) (j₂ := m + 1) (by omega) (by omega)).2.2 he.symm
    · exact upper_ne_q hS hi1 (by omega) (by omega)
        (v10RightSlot_mem hS hi1 (by omega) (v10RightSlot_merge hS hi1 (by omega) hmt)) he.symm
  have hqB_not_ch : ivQ C r (m + 1) ∉ F.charged := by
    intro hc
    rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU⟩
    · exact (Esep.q (m + 1) (by omega) (by omega)).2.1 hc0
    · exact hqB_not_proc hx
    · exact upper_ne_q hS hi1 (by omega) (by omega) hU rfl
  have hfl_upper : (∀ u, F.sPrev = some u → 2 ≤ m ∧ u ∈ v10Upper C r (m - 1)) ∧
      (∀ u, F.rCur = some u → u ∈ v10Upper C r m) ∧
      (∀ u, F.tPrev = some u → 2 ≤ m ∧ MergedAt C r (m - 1) ∧ u = mergedApex C r (m - 1)) ∧
      (∀ u, sM = some u → u ∈ v10Upper C r m) := by
    refine ⟨?_, ?_, H.provenance, fun u hu => v10RightSlot_mem hS hm (by omega) (hsM_sub u hu)⟩
    · intro u hu; rw [H.hs] at hu
      split at hu
      · cases hu
      · rename_i hmne
        unfold columnRightOpen at hu
        split at hu
        · cases hu
        · exact ⟨by omega, v10RightSlot_mem hS (by omega) (by omega) hu⟩
    · intro u hu; rw [H.hr] at hu
      split at hu
      · rename_i hm1; subst hm1; exact firstLeftSlot_mem hS hend hu
      · rename_i hmne
        unfold columnLeftOpen at hu
        split at hu
        · cases hu
        · rw [show m - 1 + 1 = m by omega] at hu
          exact v10LeftSlot_mem hS hm (by omega) hu
  have hpB_not_extract : ivP C r (m + 1) ∉ extractPbCharged F sM leave_s := by
    unfold extractPbCharged
    simp only [Finset.mem_insert, mem_insOpt_ew, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [H.hp]; intro h
      have hd := C.edge_dist_one (intVert C r m); rw [next_intVert] at hd
      change dist (ivP C r m) (ivP C r (m + 1)) = 1 at hd
      rw [← h, dist_self] at hd; norm_num at hd
    · rw [H.hq]; intro h
      have hd := (ivQ_dists C r m).2; rw [← h, dist_self] at hd; norm_num at hd
    · intro ht0; obtain ⟨hm2, hmt, he⟩ := hfl_upper.2.2.1 _ ht0
      exact upper_ne_p hS (by omega) (by omega) (by omega)
        (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) he.symm
    · intro hs0; obtain ⟨hm2, hU⟩ := hfl_upper.1 _ hs0
      exact upper_ne_p hS (by omega) (by omega) (by omega) hU rfl
    · intro hr0; exact upper_ne_p hS hm (by omega) (by omega) (hfl_upper.2.1 _ hr0) rfl
    · cases leave_s <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, mem_insOpt_ew]
      · rintro (hsm | hc)
        · exact upper_ne_p hS hm (by omega) (by omega) (hfl_upper.2.2.2 _ hsm) rfl
        · exact hp_not_ch (m + 1) (by omega) (by omega) hc
      · exact hp_not_ch (m + 1) (by omega) (by omega)
  have hqB_not_extract : ivQ C r (m + 1) ∉ extractPbCharged F sM leave_s := by
    unfold extractPbCharged
    simp only [Finset.mem_insert, mem_insOpt_ew, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [H.hp]; exact (interval_p_q_dist_gt_one_right C r hS.hT (j₁ := m) (j₂ := m + 1) le_rfl (by omega)).2.2.symm
    · rw [H.hq]
      have hd := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
        (by rw [prev_intVert_succ]; exact htriM) htriB).1
      rw [prev_intVert_succ, next_intVert] at hd; exact hd.symm
    · intro ht0; obtain ⟨hm2, hmt, he⟩ := hfl_upper.2.2.1 _ ht0
      exact upper_ne_q hS (by omega) (by omega) (by omega)
        (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) he.symm
    · intro hs0; obtain ⟨hm2, hU⟩ := hfl_upper.1 _ hs0
      exact upper_ne_q hS (by omega) (by omega) (by omega) hU rfl
    · intro hr0; exact upper_ne_q hS hm (by omega) (by omega) (hfl_upper.2.1 _ hr0) rfl
    · cases leave_s <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, mem_insOpt_ew]
      · rintro (hsm | hc)
        · exact upper_ne_q hS hm (by omega) (by omega) (hfl_upper.2.2.2 _ hsm) rfl
        · exact hqB_not_ch hc
      · exact hqB_not_ch
  have hnbB : unitNbs M.X (ivP C r (m + 1)) = {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
    have hh := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
      (by rw [prev_intVert_succ]; exact htriM) htriB).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh; exact hh
  refine ⟨⟨
    { pB := ivP C r (m + 1)
      qB := ivQ C r (m + 1)
      sM := sM
      hpB_X := C.mem_X _
      hqB_X := ivQ_mem_X C r htriB
      hs_eq := hs_eq
      hr_eq := hr_eq
      ht_eq := ht_eq
      hsM_eq := rfl
      hpB_fresh := ⟨hp_not_proc (m + 1) (by omega) (by omega), hpB_not_extract⟩
      hpB_only_pq := fun x hx hd => by
        have hmem : x ∈ unitNbs M.X (ivP C r (m + 1)) :=
          Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rw [dist_comm]; exact hd⟩
        rw [hnbB] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact Or.inl H.hp.symm
        · exact False.elim (hp_not_proc (m + 2) (by omega) (by omega) hx)
        · exact Or.inr H.hq.symm
        · exact False.elim (hqB_not_proc hx)
      hpB_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        have hc := (Finset.mem_sdiff.mp hch).1
        rw [hnbB] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F.hp_not_ch (H.hp.symm ▸ hc)
        · exact hp_not_ch (m + 2) (by omega) (by omega) hc
        · exact F.hq_not_ch (H.hq.symm ▸ hc)
        · exact hqB_not_ch hc
      hpB_no_closed :=
        ⟨fun s hs0 => by
           obtain ⟨hm2, hU⟩ := hfl_upper.1 s hs0
           exact upper_not_adj_interior_p hS (by omega) (by omega) (by omega) (by omega) hU,
         fun r0 hr0 => upper_not_adj_interior_p hS hm (by omega) (by omega) (by omega) (hfl_upper.2.1 r0 hr0),
         fun t0 ht0 => by
           obtain ⟨hm2, hmt, rfl⟩ := hfl_upper.2.2.1 t0 ht0
           exact upper_not_adj_interior_p hS (by omega) (by omega) (by omega) (by omega)
             (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)),
         fun sm hsm => upper_not_adj_interior_p hS hm (by omega) (by omega) (by omega) (hfl_upper.2.2.2 sm hsm)⟩
      hqB_fresh := ⟨fun h => (Finset.mem_insert.mp h).elim
        (fun he => by have hd := (ivQ_dists C r (m + 1)).1; rw [he, dist_self] at hd; norm_num at hd)
        hqB_not_proc, hqB_not_extract⟩
      hqB_only_qMpB := fun x hx hd => by
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact Or.inr rfl
        · rcases H.hproc x hxF with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, hmt, rfl⟩
          · exact False.elim ((Esep.q (m + 1) (by omega) (by omega)).2.2 x hxA hd)
          · exact False.elim ((interval_p_q_dist_gt_one_right C r hS.hT (j₁ := i) (j₂ := m + 1) (by omega) (by omega)).2.1 hd)
          · by_cases him : i = m
            · subst him; exact Or.inl H.hq.symm
            · exact False.elim ((interval_q_q_dist_gt_one C r hS.hT (j₁ := i) (j₂ := m + 1) (by omega) (by omega)).2.1 hd)
          · exact False.elim ((merged_far_q hS (j := i) (i := m + 1) (by omega) (by omega) hmt).1 hd)
      hsM_spec := fun sm hsm => by
        have hR := hsM_sub sm hsm
        have hU := v10RightSlot_mem hS hm (by omega) hR
        have hpend : sm ∈ entryPending C r := v10RightSlot_mem_entryPending hS hm (by omega) hR
        refine ⟨apexUpper_mem_X hU, fun hx => ?_, upper_ne_q hS hm (by omega) (by omega) hU, fun x hx hd => ?_⟩
        · rcases Finset.mem_insert.mp hx with he | hxF
          · exact upper_ne_p hS hm (by omega) (by omega) hU he
          · rcases H.hproc sm hxF with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
            · exact (Esep.pending sm hpend).1 hxA
            · exact upper_ne_p hS hm (by omega) (by omega) hU he
            · exact upper_ne_q hS hm (by omega) (by omega) hU he
            · by_cases him1 : i + 1 = m
              · have hi_eq : i = m - 1 := by omega
                rw [hi_eq] at he
                exact v10RightSlot_not_prev hS hm (by omega) hR
                  (by rw [he]; exact OuterV10Geom.mergedApex_dist_left C r (m - 1))
              · exact (v10RightSlot_far_merged hS (by omega) (by omega) hmt hR).2 he.symm
        · rcases H.hproc x hx with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, hmt, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hxA, hpend⟩))
          · exact False.elim (upper_not_adj_interior_p hS hm (by omega) hi1 (by omega) hU hd)
          · by_cases him : i = m
            · subst him; exact Or.inl H.hq.symm
            · by_cases him1 : i + 1 = m
              · have hsub : i = m - 1 := by omega
                rw [hsub] at hd
                exact False.elim (v10RightSlot_not_prev hS hm (by omega) hR hd)
              · exact False.elim ((upper_far_q_left hS hm (by omega) (by omega) hU).2.1 hd)
          · by_cases him1 : i + 1 = m
            · have hi_eq : i = m - 1 := by omega
              subst hi_eq
              by_cases hst3_m : v10ColState C r m = .st3
              · exfalso
                have hL : v10LeftSlot C r m = some (mergedApex C r (m - 1)) := by
                  simpa only [show m - 1 + 1 = m by omega] using v10LeftSlot_merge hS (by omega) hmt
                exact st3_slots_not_adj hS hm (by omega) hst3_m hL hR hd
              · have hst3_f : st_M_is_3 = false := by
                  rw [hst3 (by rw [hsm]; rfl)]
                  cases hc : v10ColState C r m <;> simp_all [V10ColState.is3]
                have ht_some : F.tPrev = some (mergedApex C r (m - 1)) := by
                  rw [H.ht]; simp [show m ≠ 1 by omega, hst3_m, columnMerged_some.mpr ⟨hmt, rfl⟩]
                exact Or.inr (Or.inl ⟨hst3_f, ht_some⟩)
            · exact False.elim ((v10RightSlot_far_merged hS (by omega) (by omega) hmt hR).1 hd) },
    rfl, rfl, rfl⟩⟩

private lemma frozenNormalize_prevPrev_ew (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).prevPrev = s.prevPrev := by
  unfold frozenNormalize; dsimp only; split_ifs <;> rfl

private lemma frozenNormalize_merged_ew (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).merged = s.merged := by
  unfold frozenNormalize; dsimp only; split_ifs <;> rfl

private lemma v10EffectiveState_prev_hasR_ew {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {cap n : ℕ} :
    (v10EffectiveState C r cap n).prev.hasR = (v10ColState C r (n + 1)).hasR := by
  have hp : (v10EffectiveState C r cap n).prev = v10EffectiveColumn C r n := by
    rw [v10EffectiveState, frozenNormalize_prev]
    cases n with
    | zero =>
      simp [v10EffectiveRawState, v10RawState, effectivePrefix, frozenInit, v10EffectiveColumn]
    | succ k =>
      cases k with
      | zero => simp [v10EffectiveRawState, v10RawState, effectivePrefix, frozenAdvance, v10EffectiveColumn]
      | succ j => simp [v10EffectiveRawState, v10RawState, effectivePrefix, frozenAdvance, v10EffectiveColumn]
  rw [hp]
  cases n with
  | zero =>
    simp only [v10EffectiveColumn]; cases v10ColState C r 1 <;> rfl
  | succ k =>
    rfl

/-- Helper: extract the `5` frozen exit flags `(M_ge_2, has_R_Mm1, has_R_M, has_L_M, t_Mm1_ex, st_M_is_3)`
and their exact equations on `RunEndLayout` from a `FrozenState` reached by `clean_v10_exact_table_run_win`. -/
theorem frozenFinal_extract_flags {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r)
    {cap n : ℕ} (hend : n + 4 ≤ intLen C r)
    {anchor initialCharged : Finset Plane} {G : RunFrontier M}
    (H : RunEndLayout C r anchor initialCharged (n + 2) G) :
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
    let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
    sM.isSome = fS.prev.hasR ∧
    G.sPrev.isSome = (true && fS.prevPrev.hasR && !fS.merged) ∧
    G.rCur.isSome = (fS.prev.hasL && !fS.merged) ∧
    (G.tPrev.isSome = true → fS.merged = true) ∧
    fS.prev.is3 = (v10ColState C r (n + 2)).is3 := by
  classical
  set s := v10EffectiveState C r cap n
  set c := effectiveLast (v10ColState C r (n + 2))
  set b := frozenFinishBranch s (v10RawBranch C r n)
  set fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
  have hfS_prev : fS.prev = c := by rw [frozenNormalize_prev]; rfl
  have hfS_prevPrev : fS.prevPrev = s.prev := by rw [frozenNormalize_prevPrev_ew]; rfl
  have hfS_merged : fS.merged = (columnMerged C r (n + 1)).isSome := by
    have h1 : fS.merged = b.budget.exists := by rw [frozenNormalize_merged_ew]; rfl
    have h3 : (v10RawBranch C r n).budget.exists = (v10RouteAt C r (n + 1)).budget.exists :=
      congrArg (fun x : V10Route => x.budget.exists) (v10RawBranch_spec hS hend).2
    have h2 : b.budget.exists = (v10RawBranch C r n).budget.exists := by
      cases hu : (v10RawBranch C r n).uR with
      | false => simp [b, frozenFinishBranch, hu]
      | true =>
        have hstar : (v10RouteAt C r (n + 1)).uR = true := by
          rw [← congrArg V10Route.uR (v10RawBranch_spec hS hend).2]; exact hu
        have hbe : (v10RawBranch C r n).budget.exists = true :=
          h3.trans ((v10RouteAt_exists_iff (n + 1)).mpr (v10RouteAt_left_star hstar).1)
        simp only [b, frozenFinishBranch, hu, ite_true]
        exact hbe.symm
    rw [h1, h2, h3, columnMerged_isSome]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfS_prev]
    by_cases h1 : v10ColState C r (n + 2) = .st1R
    · simp [c, h1, effectiveLast, V10ColState.hasR]
    · simp [c, h1, effectiveLast_eq_self h1, v10RightSlot_isSome]
  · rw [H.hs, hfS_prevPrev, v10EffectiveState_prev_hasR_ew, hfS_merged]
    simp only [show n + 2 ≠ 1 by omega, ite_false, show n + 2 - 1 = n + 1 by omega, Bool.true_and]
    exact columnRightOpen_isSome (n + 1)
  · rw [H.hr, hfS_prev, hfS_merged]
    have hl : c.hasL = (v10ColState C r (n + 2)).hasL := by
      cases hc : v10ColState C r (n + 2) <;> simp [c, hc, effectiveLast, V10ColState.hasL]
    rw [hl]
    simp only [show n + 2 ≠ 1 by omega, ite_false, show n + 2 - 1 = n + 1 by omega]
    exact columnLeftOpen_isSome (n + 1)
  · intro ht; rw [H.ht] at ht; rw [hfS_merged]
    split at ht
    · cases ht
    · simpa only [show n + 2 - 1 = n + 1 by omega] using ht
  · rw [hfS_prev]; cases hc : v10ColState C r (n + 2) <;> simp [c, hc, effectiveLast, V10ColState.is3]

/-- Unnormalized `Open6` flag-extraction helper for `clean_v10_exact_open6_run_win` (NO `effectiveLast`!). -/
theorem frozenOpen6_extract_flags {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r)
    {cap n : ℕ} (hend : n + 4 ≤ intLen C r)
    {anchor initialCharged : Finset Plane} {G : RunFrontier M}
    (H : RunEndLayout C r anchor initialCharged (n + 2) G) :
    let s := v10EffectiveState C r cap n
    let c := v10ColState C r (n + 2)
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
    (v10RightSlot C r (n + 2)).isSome = fS.prev.hasR ∧
    G.sPrev.isSome = (true && fS.prevPrev.hasR && !fS.merged) ∧
    G.rCur.isSome = (fS.prev.hasL && !fS.merged) ∧
    (G.tPrev.isSome = true → fS.merged = true) := by
  classical
  set s := v10EffectiveState C r cap n
  set c := v10ColState C r (n + 2)
  set b := frozenFinishBranch s (v10RawBranch C r n)
  set fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
  have hfS_prev : fS.prev = c := by rw [frozenNormalize_prev]; rfl
  have hfS_prevPrev : fS.prevPrev = s.prev := by rw [frozenNormalize_prevPrev_ew]; rfl
  have hfS_merged : fS.merged = (columnMerged C r (n + 1)).isSome := by
    have h1 : fS.merged = b.budget.exists := by rw [frozenNormalize_merged_ew]; rfl
    have h3 : (v10RawBranch C r n).budget.exists = (v10RouteAt C r (n + 1)).budget.exists :=
      congrArg (fun x : V10Route => x.budget.exists) (v10RawBranch_spec hS hend).2
    have h2 : b.budget.exists = (v10RawBranch C r n).budget.exists := by
      cases hu : (v10RawBranch C r n).uR with
      | false => simp [b, frozenFinishBranch, hu]
      | true =>
        have hstar : (v10RouteAt C r (n + 1)).uR = true := by
          rw [← congrArg V10Route.uR (v10RawBranch_spec hS hend).2]; exact hu
        have hbe : (v10RawBranch C r n).budget.exists = true :=
          h3.trans ((v10RouteAt_exists_iff (n + 1)).mpr (v10RouteAt_left_star hstar).1)
        simp only [b, frozenFinishBranch, hu, ite_true]
        exact hbe.symm
    rw [h1, h2, h3, columnMerged_isSome]
  refine ⟨by rw [hfS_prev, v10RightSlot_isSome], ?_, ?_, ?_⟩
  · rw [H.hs, hfS_prevPrev, v10EffectiveState_prev_hasR_ew, hfS_merged]
    simp only [show n + 2 ≠ 1 by omega, ite_false, show n + 2 - 1 = n + 1 by omega, Bool.true_and]
    exact columnRightOpen_isSome (n + 1)
  · rw [H.hr, hfS_prev, hfS_merged]
    simp only [show n + 2 ≠ 1 by omega, ite_false, show n + 2 - 1 = n + 1 by omega]
    exact columnLeftOpen_isSome (n + 1)
  · intro ht; rw [H.ht] at ht; rw [hfS_merged]
    split at ht
    · cases ht
    · simpa only [show n + 2 - 1 = n + 1 by omega] using ht

/-- Shared active-neighborhood coverage lemma for clean-run extraction (`std`, `m1In`, and `Open6`). -/
private lemma runWin_active_nbs {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      · exact (mem_deferred (F := F)).mpr (Or.inl rfl)
      · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl rfl))
      · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl ht0)))))
  rcases hx with (rfl | rfl | ht0) | rfl | rfl
  · -- `x = F.pPrev = ivP C r m`
    have hm_sub : m = m - 1 + 1 := by omega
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
            rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hF).2 with ⟨k, hk1, hk2, he⟩ | ⟨k, hk1, hk2, he⟩
            · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m - 1) (j₂ := k) (by omega) hk2).2.2 he
            · exact (interval_q_q_dist_gt_one C r hS.hT (j₁ := m - 1) (j₂ := k) (by omega) hk2).2.2 he
          · intro hE'; obtain ⟨j, hj, hjD, hU'⟩ := entryPending_upper _ hE'
            exact upper_ne_q hS hj hjD (by omega) hU' rfl
    · exact Or.inl (hact_mem _ (Or.inr (Or.inl H.hq.symm)))
  · -- `x = F.qPrev = ivQ C r m`
    rw [H.hq] at hdv
    by_cases hvE : v ∈ entryPending C r
    · exact Or.inl (hpend_done hvE)
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.hq v hvW m (by omega)).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim (hU.hq_adj v hvU m (by omega) hdv)
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) m
    · rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hvF).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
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
  · -- `x = F.tPrev = some (mergedApex C r (m - 1))`
    obtain ⟨hm2, hmt, rfl⟩ := H.provenance x ht0
    by_cases hvE : v ∈ entryPending C r
    · exact Or.inl (hpend_done hvE)
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.ht v hvW (m - 1) (by omega) (by omega) hmt).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim ((hU.ht v hvU (m - 1) (by omega) (by omega) hmt).2 hdv)
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) m
    · rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hvF).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
      · exact False.elim ((merged_far_p hS (j := m - 1) (i := k) (by omega) hk2 hmt).1 hdv)
      · exact False.elim ((merged_far_q hS (j := m - 1) (i := k) (by omega) hk2 hmt).1 hdv)
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact Or.inl (hact_mem v hact)
      · by_cases hvA : v ∈ anchor
        · exact False.elim ((Esep.t (m - 1) (by omega) (by omega) hmt).2.2 v hvA (by rw [dist_comm]; exact hdv))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA)))
    · exact Or.inl (hcompl_or v hvX hvW hvF hvU hvE hvP)
  · -- `x = ivP C r (m + 1)`
    have hnbB : unitNbs M.X (ivP C r (m + 1)) = {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
        (by rw [prev_intVert_succ]; exact htriM) htriB).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh; exact hh
    rw [hnbB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl (hact_mem _ (Or.inl H.hp.symm))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (hact_mem _ (Or.inr (Or.inl H.hq.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · -- `x = ivQ C r (m + 1)`
    by_cases hvE : v ∈ entryPending C r
    · exact Or.inl (hpend_done hvE)
    by_cases hvW : v ∈ Wx
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hvW⟩)))
    by_cases hvU : v ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr hvU⟩)))
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) m
    · rcases ((mem_runFutureSet_iff C r (intLen C r) m).mp hvF).2 with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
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

/-- **Unified Clean-Run Extraction into `WinInv3` (`std` exit, `em_out ∈ {0, 1}`):**
Extracts ANY `(RunEntrySeparation, RunEndLayout, RunWinInv, OwnedBefore, PrefixPrepay.SoundPool10Pre)`
at `m = intLen C r - 2` (unifying `intLen = 3` and `intLen ≥ 4`) into `JuncCov`,
`SoundJuncPool (.std (poolExtractRunToFrontier ...))`, and `WinInv3 ... em_out (t + 1) (.std F')`
(closing `SharedEntryPayload` via `winInv3_finish_nonM1_std_of_triJunction`). -/
theorem runWin_extract_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged U : Finset Plane} {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunEndLayout C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged m F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) m
      (cleanWx C nodeGeom r0 rule t) U anchor F)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hmE : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (sM : Option Plane)
    (hsM_sub : ∀ sm, sM = some sm → v10RightSlot C (cycShift (numIntervals_pos C) r0 t) m = some sm)
    (hpend_done : entryPending C (cycShift (numIntervals_pos C) r0 t) ⊆
      F.charged ∪ runDeferred F ∪ insOpt sM ∅)
    (hP : PrefixPrepay.SoundPool10Pre F anchor (entryPending C (cycShift (numIntervals_pos C) r0 t)) P)
    (M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex))
    (hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex))
    (ht_eq : F.tPrev.isSome = true → t_Mm1_ex = true)
    (hst3 : sM.isSome = true → st_M_is_3 = (v10ColState C (cycShift (numIntervals_pos C) r0 t) m).is3)
    {em_out : ℕ} (hem2 : em_out ≠ 2) (hleave : em_out ≠ 1 → leave_s = false)
    (hshared_out : em_out = 1 → t + 1 < rule.nodes.length →
      ∀ u, (if leave_s then sM else none) = some u →
        let r := cycShift (numIntervals_pos C) r0 t
        let r' := cycNext (numIntervals_pos C) r
        TriJunction C r ∧
        (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C r' 0) ∧
        CleanStrip C r' ∧ 3 ≤ intLen C r' ∧ v10ColState C r' 1 = .st2) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M t_Mm1_ex st_M_is_3 leave_s 0 P)) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set Wx := cleanWx C nodeGeom r0 rule t
  have hm : 1 ≤ m := H.hm
  have hend : 3 ≤ intLen C r := by omega
  have hWx : RunWxSep C r (intLen C r) Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hlast : intVert C r (m + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [cycShift_succ_ew, hmE]; exact intVert_last C r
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
    rw [← cycShift_succ_ew, ← hlast]; exact htriE
  obtain ⟨⟨S, hSpB, hSqB, hSsM⟩⟩ := runWin_build_extractStep hS Esep H hmE sM hsM_sub M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex
    st_M_is_3 leave_s hs_eq hr_eq ht_eq hst3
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
    intro hc; rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU'⟩
    · exact (Esep.p (m + 2) (by omega) (by omega)).2.1 hc0
    · exact hpE_not_proc (Finset.mem_insert_of_mem hx)
    · exact upper_ne_p hS hi1 (by omega) (by omega) hU' rfl
  have hpE_not_chS : ivP C r (m + 2) ∉ S.nextFrontier.charged := by
    intro hc
    have h1 : ivP C r (m + 2) ∈ extractPbCharged F sM leave_s := by
      cases hL : leave_s <;> simp only [PrepayExtractPbStep.nextFrontier, hL, ↓reduceIte, Bool.false_eq_true, hSsM] at hc
      · exact hc
      · exact (Finset.mem_sdiff.mp hc).1
    unfold extractPbCharged at h1; simp only [Finset.mem_insert, mem_insOpt_ew] at h1
    rcases h1 with he | he | ht0 | hs0 | hr0 | hrest
    · exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hp.symm.trans he.symm)
    · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hq.symm.trans he.symm)
    · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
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
    · cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ↓reduceIte, mem_insOpt_ew] at hrest
        rcases hrest with hsm | hcF
        · exact upper_ne_p hS hm (by omega) (by omega) (v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)) rfl
        · exact hpE_not_ch_F hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        exact hpE_not_ch_F hrest
  have hpE_ne_qB : ivP C r (m + 2) ≠ ivQ C r (m + 1) := fun h => by
    have hd := (ivQ_dists C r (m + 1)).2; rw [h, dist_self] at hd; norm_num at hd
  have hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (ivP C r (m + 2)) = 1 → x = S.pB := by
    intro x hx hd
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · rfl
    · exfalso
      rcases H.hproc x hxF with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, hmt, rfl⟩
      · exact (Esep.p (m + 2) (by omega) (by omega)).2.2 x hxA hd
      · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.1 hd
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.1 hd
      · exact (merged_far_p hS (j := i) (i := m + 2) (by omega) (by omega) hmt).1 hd
  have hsm_E : ∀ u, S.nextFrontier.sCur = some u → dist (ivP C r (m + 2)) u ≠ 1 ∧ ivP C r (m + 2) ≠ u := by
    intro u hu
    have hsm : sM = some u := by
      change (if leave_s then S.sM else none) = some u at hu
      rw [hSsM] at hu; split at hu
      · exact hu
      · cases hu
    have hU' := v10RightSlot_mem hS hm (by omega) (hsM_sub u hsm)
    exact ⟨fun hd => (upper_far_p_right hS hm (k := m + 2) (by omega) (by omega) (by omega) hU').2.1 (by rw [dist_comm]; exact hd),
      fun h => upper_ne_p hS hm (by omega) (by omega) hU' h.symm⟩
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C r (m + 2)) (insert S.qB (insOpt (if leave_s then S.sM else none)
        (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    have hin : v ∈ insOpt (if leave_s then S.sM else none) S.nextFrontier.charged := by
      have h1 : v ∈ extractPbCharged F sM false := by
        unfold extractPbCharged; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew]
        rcases Finset.mem_union.mp hv with hcd | hsm
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
          · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl ht0))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
            · rw [H.hrn] at hrn0; cases hrn0
        · rcases mem_insOpt_ew.mp hsm with hsm | h0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
          · exact False.elim (Finset.notMem_empty _ h0)
      by_cases hL : leave_s = true
      · by_cases hvs : sM = some v
        · simp [hL, mem_insOpt_ew, hSsM, hvs]
        · refine mem_insOpt_ew.mpr (Or.inr ?_)
          simp only [PrepayExtractPbStep.nextFrontier, hL, ↓reduceIte, hSsM]
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · unfold extractPbCharged at h1 ⊢
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew] at h1 ⊢
            rcases h1 with rfl | rfl | h1 | h1 | h1 | h1 | h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · exact absurd h1 hvs
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
          · intro h; rcases mem_insOpt_ew.mp h with h | h0
            · exact hvs h
            · exact Finset.notMem_empty _ h0
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simp only [hLf, Bool.false_eq_true, ↓reduceIte, mem_insOpt_ew, PrepayExtractPbStep.nextFrontier, hSsM]
        exact Or.inr h1
    simp only [Finset.mem_insert, mem_insOpt_ew] at hin ⊢
    rcases hin with hs | hc
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
  have hnn : C.poly.next (C.poly.next (intVert C r m)) = intVert C r (m + 2) := by
    rw [next_intVert, next_intVert]
  let Sw : Finset Plane := unitNbs M.X (ivP C r (m + 2)) ∩ S.nextFrontier.charged
  obtain ⟨F1, hproc1, hch1, hp1, hq1, hs1, hpre1, hcov1, hP1⟩ :=
    outer_extractRunToFrontier_prepay_cov (end_ext := 0) C W.hcov hP S (hSsM.symm ▸ hpend_done) Sw
      Finset.inter_subset_right
      (by rw [hnn]; exact Finset.inter_subset_left)
      (by rw [next_intVert, hSpB])
      (by rw [next_intVert]; exact htriB)
      (by rw [next_intVert, next_intVert, hSqB])
      (by rw [hnn]; exact hpE_not_proc)
      (by rw [hnn]; exact hpE_not_chS)
      (by rw [hnn, hSqB]; exact hpE_ne_qB)
      (by rw [hnn]; exact fun u hu => (hsm_E u hu).2.symm)
      (by rw [hnn]; exact hpE_only_pB)
      (by
        rw [hnn]
        refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hch).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hch).1⟩))
      (by rw [hnn]; exact fun u hu => (hsm_E u hu).1)
      H.hrn
      (by
        rw [hnn]
        intro x hx v hv
        rcases runWin_active_nbs hS Esep H W hWx hU hmE sM hpend_done
          (hx.elim Or.inl (fun h => Or.inr (Or.inl (h.trans hSpB)))) hv with hcd | rfl | rfl | rfl | ⟨hxq, _⟩
        · exact htarget_of_cd v hcd
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_ew.mpr (Or.inr (hSpB ▸ Finset.mem_insert_self _ _))))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _)
        · exfalso
          rcases hx with (rfl | rfl | ht0) | rfl
          · exact (interval_p_q_dist_gt_one_right C r hS.hT (j₁ := m) (j₂ := m + 1) le_rfl (by omega)).2.2 (H.hp.symm.trans hxq)
          · have hd := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
              (by rw [prev_intVert_succ]; exact hS.htri m (by omega)) htriB).1
            rw [prev_intVert_succ, next_intVert] at hd; exact hd (H.hq.symm.trans hxq)
          · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
            exact upper_ne_q hS (by omega) (by omega) (by omega)
              (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) (he.symm.trans hxq)
          · rw [hSpB] at hxq
            have hd := (ivQ_dists C r (m + 1)).1; rw [← hxq, dist_self] at hd; norm_num at hd)
  rw [hnn] at hproc1 hp1 hcov1
  have hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro y hy
    have hmem : y ∈ Sw := hpre1 ▸ hy
    obtain ⟨hnb, hchS⟩ := Finset.mem_inter.mp hmem
    refine Finset.mem_sdiff.mpr ⟨hp1.symm ▸ hnb, fun hcd => ?_⟩
    rcases Finset.mem_union.mp hcd with hc | hd
    · rw [hch1] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact S.nextFrontier.hp_not_ch hchS
      · exact (Finset.mem_sdiff.mp hc').2 hmem
    · rcases (mem_frontierDeferred_ew F1 y).mp hd with rfl | hq' | hs'
      · rw [hp1] at hchS; exact hpE_not_chS hchS
      · rw [hq1] at hq'; cases hq'; exact (S.nextFrontier.hq_sub S.qB rfl).2.2 hchS
      · exact (S.nextFrontier.hs_sub y (hs1.symm.trans hs')).2.2 hchS
  have hWx_not_chS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have h1 : y ∈ extractPbCharged F sM leave_s := by
      cases hL : leave_s <;> simp only [PrepayExtractPbStep.nextFrontier, hL, ↓reduceIte, Bool.false_eq_true, hSsM] at hc
      · exact hc
      · exact (Finset.mem_sdiff.mp hc).1
    unfold extractPbCharged at h1; simp only [Finset.mem_insert, mem_insOpt_ew] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hrest
    · exact hWx.hp _ hy m (by omega) H.hp.symm
    · exact (hWx.hq _ hy m (by omega)).2 H.hq.symm
    · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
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
    · cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ↓reduceIte, mem_insOpt_ew] at hrest
        rcases hrest with hsm | hcF
        · exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep hm
            (fun z hz => (hWx.hq z hz m (by omega)).1)) (v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)) hy
        · exact W.hWx_ch y hy hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        exact W.hWx_ch y hy hrest
  have hpre_disj : Disjoint F1.preSet (futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1))) := by
    refine Finset.disjoint_left.mpr fun y hy hfut => ?_
    obtain ⟨hnb, hchS⟩ := Finset.mem_inter.mp (hpre1 ▸ hy)
    have hy_eq : y = ivP C r (m + 3) := by
      rw [hnbE] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · exact False.elim (S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact hchS))
      · rfl
      · exact False.elim ((S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact hchS))
    obtain ⟨_, j, hj, _, hbj, _⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hfut
    have hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
      rw [blockOf_succ] at hbj; omega
    have hy_Wx : y ∈ Wx := by
      rw [hy_eq, mem_cleanWx_iff]
      refine ⟨hnext, ?_⟩
      show C.poly.v (intVert C r (m + 3)) = _
      rw [show m + 3 = intLen C r + 1 by omega]
    exact hWx_not_chS y hy_Wx hchS
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [hproc1, blockOf_succ]
    change OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1)
      (insert (ivP C r (m + 2)) (insert S.pB F.proc))
    rw [hSpB]
    refine ownedBefore_insert C (ownedBefore_insert C hown (Or.inr ?_)) (Or.inl ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .p1, ?_⟩
      rw [show m + 1 = intLen C r - 1 by omega]
      exact interval_p_leftP1 ht
    · show C.poly.v (intVert C r (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hmE,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
  have hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
    rw [← hlast]; exact hcov1
  exact winInv3_finish_nonM1_std_of_triJunction hg hcf ht hnm1 (tL_out := true) htL.symm hem2
    (fun hne => by rw [hs1]; simp [hleave hne]) hown1 hFcov1
    (by rw [hq1]; rfl)
    (fun u hu => ⟨ivQ C r m,
      by rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (H.hq ▸ F.hq_mem)),
      by rw [hp1]; exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2,
      by
        have hsm : sM = some u := by rw [hs1, hSsM] at hu; split at hu <;> [exact hu; cases hu]
        have hU' := v10RightSlot_mem hS hm (by omega) (hsM_sub u hsm)
        rw [v10Upper_eq hm] at hU'
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU').1).2⟩)
    hpre_sub hpre_disj hS hend
    (fun u hu => by
      have hsm : sM = some u := by rw [hs1, hSsM] at hu; split at hu <;> [exact hu; cases hu]
      have hR := hsM_sub u hsm
      have hsub : intLen C r - 2 = m := by omega
      rw [hsub]
      unfold v10RightSlot at hR; split at hR
      · exact (Option.some.inj hR).symm
      · cases hR)
    (fun hem1 ht1 u hu => hshared_out hem1 ht1 u (by rwa [hs1, hSsM] at hu)) hP1

/-- **Unified Clean-Run Extraction into `WinInv3` (`m1In` exit, `em_out = 2`):**
Extracts ANY `(RunEntrySeparation, RunEndLayout, RunWinInv, OwnedBefore, PrefixPrepay.SoundPool10Pre)`
at `m = intLen C r - 2` (unifying `intLen = 3` and `intLen ≥ 4`) into `JuncCov`,
`SoundJuncPool (.std (poolExtractRunToM1In ...))`, and `WinInv3 ... 2 (t + 1) (.m1In Fmi')`. -/
theorem runWin_extract_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M} {P : List DP10}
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
    (hqB_ext : st_M_is_3 = false →
      ((unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩ insOpt sM F.charged) ∪
        (sM.elim ∅ fun sm =>
          if dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨
              (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M t_Mm1_ex st_M_is_3 P)) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set Wx := cleanWx C nodeGeom r0 rule t
  have hm : 1 ≤ m := H.hm
  have hend : 3 ≤ intLen C r := by omega
  have hWx : RunWxSep C r (intLen C r) Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hlast : intVert C r (m + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [cycShift_succ_ew, hmE]; exact intVert_last C r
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
    rw [← cycShift_succ_ew, ← hlast]; exact htriE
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
    intro hc; rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU'⟩
    · exact (Esep.p (m + 2) (by omega) (by omega)).2.1 hc0
    · exact hpE_not_proc (Finset.mem_insert_of_mem hx)
    · exact upper_ne_p hS hi1 (by omega) (by omega) hU' rfl
  have hpE_not_chS : ivP C r (m + 2) ∉ S.nextFrontier.charged := by
    intro hc
    have h1 : ivP C r (m + 2) ∈ extractPbCharged F sM false := by
      simpa only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ↓reduceIte, hSsM] using hc
    unfold extractPbCharged at h1; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew] at h1
    rcases h1 with he | he | ht0 | hs0 | hr0 | hsm | hcF
    · exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hp.symm.trans he.symm)
    · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hq.symm.trans he.symm)
    · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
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
    unfold extractPbCharged at h1; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact hWx.hp _ hy m (by omega) H.hp.symm
    · exact (hWx.hq _ hy m (by omega)).2 H.hq.symm
    · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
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
    show C.poly.v (intVert C r (m + 3)) = _
    rw [show m + 3 = intLen C r + 1 by omega]
  have hE_eq : C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) = ivP C r (m + 2) := by
    rw [← hlast]
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C r (m + 2)) (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪
        unitNbs M.X (ivP C r (m + 2)) := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)))
    simp only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ↓reduceIte, hSsM]
    unfold extractPbCharged; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew]
    rcases Finset.mem_union.mp hv with hcd | hsm
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
      · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ht0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
        · rw [H.hrn] at hrn0; cases hrn0
    · rcases mem_insOpt_ew.mp hsm with hsm | h0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
      · exact False.elim (Finset.notMem_empty _ h0)
  obtain ⟨FM, hprocM, _, _, _, hcovM, hPM⟩ :=
    outer_extractRunToM1In_prepay_cov C (cycShift (numIntervals_pos C) r0 (t + 1))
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
          rcases H.hproc x hxF with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, hmt, rfl⟩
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
       fun r0 hr0 hd => by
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
              rcases hst23 with h2 | h3
              · simp [h2, V10ColState.hasL]
              · simp [h3, V10ColState.hasL]
            have hslot1 : v10LeftSlot C r 1 = some r0 := by
              simpa only [v10LeftSlot, hhasL1, ite_true] using hr0
            exact v10LeftSlot_not_next_end hS le_rfl (by omega) hslot1 (fun _ => hcard2) hd
        · rename_i hmne
          unfold columnLeftOpen at hr0; split at hr0
          · cases hr0
          · rw [show m - 1 + 1 = m by omega] at hr0
            exact v10LeftSlot_not_next_end hS hm (by omega) hr0 (fun h => absurd h hmne) hd,
       fun t0 ht0 hd => by
        rw [hSqB] at hd
        obtain ⟨hm2, hmt, he⟩ := H.provenance t0 ht0
        rw [he] at hd
        exact (merged_far_q hS (j := m - 1) (i := m + 1) (by omega) (by omega) hmt).1 (by rw [dist_comm]; exact hd)⟩
      (by rw [hSqB, hSsM]; exact hqB_ext) H.hrn
      (by
        rw [hE_eq]
        intro x hx v hv
        have hx' : runIsActive F x ∨ x = ivP C r (m + 1) ∨ x = ivQ C r (m + 1) := by
          rcases hx with ha | h1 | h2
          · exact Or.inl ha
          · exact Or.inr (Or.inl (h1.trans hSpB))
          · exact Or.inr (Or.inr (h2.trans hSqB))
        rcases runWin_active_nbs hS Esep H W hWx (runUSep_empty C r (intLen C r)) hmE sM hpend_done hx' hv with
          hcd | rfl | rfl | rfl | ⟨_, hvW | hvU⟩
        · exact htarget_of_cd v hcd
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
        · obtain ⟨_, he⟩ := mem_cleanWx_iff.mp hvW
          have hv_eq : v = ivP C r (m + 3) := by
            rw [he]
            show C.poly.v _ = C.poly.v (intVert C r (m + 3))
            rw [show m + 3 = intLen C r + 1 by omega,
              intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (intLen C r + 1),
              ← Nat.add_assoc, ← winOffExt_blockOf_succ C r0 ht]
          exact Finset.mem_union_right _ (by rw [hv_eq, hnbE]; simp)
        · exact False.elim (Finset.notMem_empty _ hvU))
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) FM.proc := by
    rw [hprocM, hE_eq, blockOf_succ]
    change OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1)
      (insert S.qB (insert (ivP C r (m + 2)) (insert S.pB F.proc)))
    rw [hSpB, hSqB]
    refine ownedBefore_insert C
      (ownedBefore_insert C (ownedBefore_insert C hown (Or.inr ?_)) (Or.inl ?_)) (Or.inr ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .p1, ?_⟩
      rw [show m + 1 = intLen C r - 1 by omega]; exact interval_p_leftP1 ht
    · show C.poly.v (intVert C r (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hmE,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .q0, ?_⟩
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
          show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (m + 2) =
            winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + intLen C r by omega]
      rw [hq_eq]
      exact LeftEndpoint.q0 hpos (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact htL))
  exact winInv3_finish_nonM1_m1In ht ht1 hm1_next htL hown1 hcovM hPM

/-- **Unified Clean-Run Extraction into `Open6Frontier M false` (`runWin_extract_open6`, NO `effectiveLast`!):**
Extracts ANY unnormalized `(RunEntrySeparation, RunEndLayout, RunWinInv, OwnedBefore,
PrefixPrepay.SoundPool10Pre)` at `m = intLen C r - 2` (with `sM = v10RightSlot C r m` preserved!)
into `Open6Frontier M false`, `Open6Cov`, `SoundPool6`, `OwnedBefore`, and `Disjoint F'.proc U`. -/
theorem runWin_extract_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hS : CleanStrip C r)
    {anchor initialCharged Wx U : Finset Plane} {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (Esep : RunEntrySeparation C r anchor initialCharged)
    (H : RunEndLayout C r anchor initialCharged m F)
    (W : RunWinInv C r (intLen C r) m Wx U anchor F)
    (hWx : RunWxSep C r (intLen C r) Wx) (hU : RunUSep C r (intLen C r) U)
    (hmE : m + 2 = intLen C r)
    (hpend_done : entryPending C r ⊆ F.charged ∪ runDeferred F ∪ insOpt (v10RightSlot C r m) ∅)
    (hP : PrefixPrepay.SoundPool10Pre F anchor (entryPending C r) P)
    (L4_ge_2 has_R_km2 has_L_km1 t_km2_ex : Bool)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = true → t_km2_ex = true) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧
      F'.sM = v10RightSlot C r m ∧ Disjoint F'.proc U ∧
      Open6Cov C F' (intVert C r m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 has_R_km2 (v10RightSlot C r m).isSome has_L_km1 t_km2_ex P) := by
  classical
  have hm : 1 ≤ m := H.hm
  have hsM_spec : ∀ u, v10RightSlot C r m = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 →
        x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged ∨ (x ∈ anchor ∧ u ∈ entryPending C r)) := by
    intro u hR
    have hU' := v10RightSlot_mem hS hm (by omega) hR
    have hpend := v10RightSlot_mem_entryPending hS hm (by omega) hR
    refine ⟨apexUpper_mem_X hU', ?_, ?_⟩
    · intro hxF
      rcases H.hproc u hxF with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
      · exact (Esep.pending u hpend).1 hxA
      · exact upper_ne_p hS hm (by omega) (by omega) hU' he
      · exact upper_ne_q hS hm (by omega) (by omega) hU' he
      · by_cases him1 : i + 1 = m
        · have hi_eq : i = m - 1 := by omega
          rw [hi_eq] at he
          exact v10RightSlot_not_prev hS hm (by omega) hR
            (by rw [he]; exact OuterV10Geom.mergedApex_dist_left C r (m - 1))
        · exact (v10RightSlot_far_merged hS (by omega) (by omega) hmt hR).2 he.symm
    · intro x hx hd
      rcases H.hproc x hx with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, hmt, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hxA, hpend⟩))
      · exact False.elim (upper_not_adj_interior_p hS hm (by omega) hi1 (by omega) hU' hd)
      · by_cases him : i = m
        · subst him; exact Or.inl H.hq.symm
        · by_cases him1 : i + 1 = m
          · have hsub : i = m - 1 := by omega
            rw [hsub] at hd
            exact False.elim (v10RightSlot_not_prev hS hm (by omega) hR hd)
          · exact False.elim ((upper_far_q_left hS hm (by omega) (by omega) hU').2.1 hd)
      · by_cases him1 : i + 1 = m
        · have hi_eq : i = m - 1 := by omega
          subst hi_eq
          by_cases hst3_m : v10ColState C r m = .st3
          · exfalso
            have hL : v10LeftSlot C r m = some (mergedApex C r (m - 1)) := by
              simpa only [show m - 1 + 1 = m by omega] using v10LeftSlot_merge hS (by omega) hmt
            exact st3_slots_not_adj hS hm (by omega) hst3_m hL hR hd
          · exact Or.inr (Or.inl (by rw [H.ht]; simp [show m ≠ 1 by omega, hst3_m, columnMerged_some.mpr ⟨hmt, rfl⟩]))
        · exact False.elim ((v10RightSlot_far_merged hS (by omega) (by omega) hmt hR).1 hd)
  obtain ⟨F', hp', hpm, hqm, hsm, _, hcov', hP'⟩ :=
    outer_extractRunToOpen6_prepay_cov C W.hcov hP (v10RightSlot C r m) hpend_done
      hs_eq hr_eq ht_eq rfl hsM_spec H.hrn
      (fun t0 ht0 v hv => by
        obtain ⟨hm2, hmt, rfl⟩ := H.provenance t0 ht0
        rcases runWin_active_nbs hS Esep H W hWx hU hmE (v10RightSlot C r m) hpend_done
          (Or.inl (Or.inr (Or.inr ht0))) hv with hcd | rfl | rfl | rfl | ⟨habs, _⟩
        · simp only [Finset.mem_insert, mem_insOpt_ew]
          rcases Finset.mem_union.mp hcd with hcd' | hsm
          · rcases Finset.mem_union.mp hcd' with hc | hd
            · tauto
            · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | h1 | h1 | h1 | h1
              · tauto
              · tauto
              · tauto
              · tauto
              · tauto
              · rw [H.hrn] at h1; cases h1
          · rcases mem_insOpt_ew.mp hsm with h1 | h0
            · tauto
            · exact False.elim (Finset.notMem_empty _ h0)
        · exact False.elim ((merged_far_p hS (j := m - 1) (i := m + 1) (by omega) (by omega) hmt).1 (Finset.mem_filter.mp hv).2)
        · exact False.elim ((merged_far_p hS (j := m - 1) (i := m + 2) (by omega) (by omega) hmt).1 (Finset.mem_filter.mp hv).2)
        · exact False.elim ((merged_far_q hS (j := m - 1) (i := m + 1) (by omega) (by omega) hmt).1 (Finset.mem_filter.mp hv).2)
        · exact False.elim (upper_ne_q hS (by omega) (by omega) (by omega)
            (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) habs))
  exact ⟨F', hp', hpm.trans H.hp, by rw [hqm, H.hq], hsm, hp'.symm ▸ W.hU_disj, hcov', hP'⟩

/-- **Unified Clean-Interval Execution (`JuncFrontier` → `WinInv3`, `std` exit):**
Accepts EITHER a `.std` or `.m1` `JuncFrontier` with `WinInv3`, handles BOTH `intLen = 3` (`M = 1`)
and `intLen ≥ 4` (`M ≥ 2`) via a checked `FixPoolTable`, and produces `JuncCov`, `SoundJuncPool`,
and `WinInv3 ... em_out (t + 1) (.std F')` (`em_out ∈ {0, 1}`). -/
theorem clean_v10_exec_junc_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ} (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    (allowedFirst : V10ColState → Prop)
    (hTcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hleave : em_out ≠ 1 → leave_s = false)
    (hshared_out : em_out = 1 → t + 1 < rule.nodes.length →
      ∀ u, (if leave_s then
        (if v10ColState C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) = .st1R
          then none else v10RightSlot C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2))
        else none) = some u →
        let r := cycShift (numIntervals_pos C) r0 t
        let r' := cycNext (numIntervals_pos C) r
        TriJunction C r ∧
        (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C r' 0) ∧
        CleanStrip C r' ∧ 3 ≤ intLen C r' ∧ v10ColState C r' 1 = .st2)
    -- Pool domination hypotheses at entry and exit (checked by kernel / CertRule):
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0
            (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13')) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0
            (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14)) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
      poolLeBool DP13.leBool P_out
        (poolExtractRunToFrontier true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3
          leave_s 0 (T.poolAt (ctrlOf fS))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU0 : RunUSep C r (intLen C r) ∅ := runUSep_empty C r (intLen C r)
  have hmono13 : ∀ {F' : Frontier M} {Q : List DP13},
      SoundPool13 F' Q → poolLeBool DP13.leBool P_out Q = true → SoundPool13 F' P_out := fun hQ hle =>
    let ⟨d, hd, hs⟩ := hQ
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundDP13.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0))) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrlOf (v10EffectiveState C r cap 0))) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, _, _, hq0, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool hinv
      have hU_init : Disjoint F0.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ F0.charged) ∧ (∀ u ∈ (∅ : Finset Plane), F0.sCur ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hq_eq : F0.qCur.isSome = tL_in := hq_tL
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromFrontier_win_len3 hg hcf ht hnm1 hhasT hpb hP0 hS hlen3 hsh0 ∅
            (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        have hdom := (hinit_std Fs P13 rfl rfl).1 hlen3
        rw [hsM_eq, hq_eq]; exact hdom
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hP0 hS hend hsh0 ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 (by rw [hq_eq]; exact (hinit_std Fs P13 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_exact_table_run_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hTcov hfirst
            (E := intLen C r) (n := n) hn_eq.le hcap hreal hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hLG hWG hU0 hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ leave_s hs_eq hr_eq ht_eq (fun _ => hist3)
          hem2 hleave (by simpa only [show intLen C r - 2 = n + 2 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hU_init : Disjoint Fm.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ Fm.charged) ∧ (∀ u ∈ (∅ : Finset Plane), Fm.qLeft ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hcov_m1 : JuncCov C (deg3Idx C r) false (.m1 Fm) := by
        cases tL_in with
        | false => exact hcov
        | true => exact absurd hcov.2 (by decide)
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromM1_win_len3 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hlen3
            selected (hqb Fm rfl) ∅ (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hend
            selected (hqb Fm rfl) ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_exact_table_run_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hTcov hfirst
            (E := intLen C r) (n := n) hn_eq.le hcap hreal hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hLG hWG hU0 hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ leave_s hs_eq hr_eq ht_eq (fun _ => hist3)
          hem2 hleave (by simpa only [show intLen C r - 2 = n + 2 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-- **Unified Clean-Interval Execution (`JuncFrontier` → `WinInv3`, `m1In` exit):**
Accepts EITHER a `.std` or `.m1` `JuncFrontier` with `WinInv3`, handles BOTH `intLen = 3` and
`intLen ≥ 4` via a checked `FixPoolTable`, and produces `WinInv3 ... 2 (t + 1) (.m1In Fmi')`. -/
theorem clean_v10_exec_junc_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ} (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    (allowedFirst : V10ColState → Prop)
    (hTcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (P_out : List DP13)
    (hqB_ext :
      let r := cycShift (numIntervals_pos C) r0 t
      let m := intLen C r - 2
      v10ColState C r m ≠ .st3 →
        (unitNbs M.X (ivQ C r (m + 1)) \ {ivP C r (m + 1), ivP C r (m + 2), ivQ C r m}).card ≤ 2 ∧
        (∀ sm, (if v10ColState C r m = .st1R then none else v10RightSlot C r m) = some sm →
          dist (ivQ C r (m + 1)) sm = 1 ∨ m = 1 ∨ ¬ MergedAt C r (m - 1) ∨
          dist (mergedApex C r (m - 1)) sm ≠ 1))
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3
            (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13')) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3
            (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14)) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
      poolLeBool DP13.leBool P_out
        (poolExtractRunToM1In true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3
          (T.poolAt (ctrlOf fS))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU0 : RunUSep C r (intLen C r) ∅ := runUSep_empty C r (intLen C r)
  have hmonoM1 : ∀ {Fmi' : M1InFrontier M} {Q : List DP13},
      SoundPoolM1In Fmi' Q → poolLeBool DP13.leBool P_out Q = true → SoundPoolM1In Fmi' P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundM1In.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0))) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrlOf (v10EffectiveState C r cap 0))) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  have hqB_helper : ∀ {anchor ic : Finset Plane} {m : ℕ} {F : RunFrontier M}
      (Esep : RunEntrySeparation C r anchor ic) (H : RunEndLayout C r anchor ic m F)
      (hmE : m + 2 = intLen C r),
      let sM := if v10ColState C r m = .st1R then none else v10RightSlot C r m
      (v10ColState C r m).is3 = false →
      ((unitNbs M.X (ivQ C r (m + 1)) ∩ insOpt sM F.charged) ∪
        (sM.elim ∅ fun sm =>
          if dist (ivQ C r (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2 := by
    intro anchor ic m F Esep H hmE sM his3
    have hne3 : v10ColState C r m ≠ .st3 := by intro h; rw [h] at his3; cases his3
    have hm_eq : intLen C r - 2 = m := by omega
    obtain ⟨hcard, hsm_ok⟩ := hqB_ext (by rwa [hm_eq])
    rw [hm_eq] at hcard hsm_ok
    have hempty : (sM.elim (∅ : Finset Plane) fun sm =>
        if dist (ivQ C r (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
        then ∅ else {sm}) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      cases hs : sM with
      | none => rw [hs] at hu; exact Finset.notMem_empty _ hu
      | some sm =>
        rw [hs] at hu; simp only [Option.elim_some] at hu
        split_ifs at hu with hcond
        · exact Finset.notMem_empty _ hu
        · push Not at hcond
          obtain ⟨hnd, _, t0, ht0, hdt⟩ := hcond
          obtain ⟨hm2, hmt, rfl⟩ := H.provenance t0 ht0
          rcases hsm_ok sm hs with h1 | h2 | h3 | h4
          · exact hnd h1
          · omega
          · exact h3 hmt
          · exact h4 hdt
    rw [hempty, Finset.union_empty]
    refine (Finset.card_le_card ?_).trans hcard
    intro u hu
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hu
    refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hnsm : ∀ p, sM = some p → p ∈ v10Upper C r m := fun p hp => by
      have hR : v10RightSlot C r m = some p := by dsimp [sM] at hp; split at hp <;> [cases hp; exact hp]
      exact v10RightSlot_mem hS H.hm (by omega) hR
    have hnp_ch : ∀ j, m < j → j ≤ intLen C r → ivP C r j ∉ F.charged := fun j hj hjD hc => by
      rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU'⟩
      · exact (Esep.p j (by omega) hjD).2.1 hc0
      · rcases H.hproc _ hx with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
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
    rcases mem_insOpt_ew.mp hch with hsm | hcF
    · exact ⟨fun h => upper_ne_p hS H.hm (by omega) (by omega) (hnsm _ hsm) h,
        fun h => upper_ne_p hS H.hm (by omega) (by omega) (hnsm _ hsm) h,
        fun h => upper_ne_q hS H.hm (by omega) (by omega) (hnsm _ hsm) h⟩
    · exact ⟨fun h => hnp_ch (m + 1) (by omega) (by omega) (h ▸ hcF),
        fun h => hnp_ch (m + 2) (by omega) (by omega) (h ▸ hcF),
        fun h => F.hq_not_ch (H.hq.symm ▸ h ▸ hcF)⟩
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, _, _, _, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool hinv
      have hU_init : Disjoint F0.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ F0.charged) ∧ (∀ u ∈ (∅ : Finset Plane), F0.sCur ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromFrontier_win_len3 hg hcf ht hnm1 hhasT hpb hP0 hS hlen3 hsh0 ∅
            (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        have his3 : c1L.is3 = (v10ColState C r 1).is3 := by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper hE1 hL1 (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq, hq_tL]; exact (hinit_std Fs P13 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hP0 hS hend hsh0 ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 (by rw [hq_tL]; exact (hinit_std Fs P13 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_exact_table_run_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hTcov hfirst
            (E := intLen C r) (n := n) hn_eq.le hcap hreal hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hLG hWG hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ hs_eq hr_eq ht_eq (fun _ => hist3)
          (fun h => hqB_helper hE1 hLG (by omega) (hist3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hU_init : Disjoint Fm.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ Fm.charged) ∧ (∀ u ∈ (∅ : Finset Plane), Fm.qLeft ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hcov_m1 : JuncCov C (deg3Idx C r) false (.m1 Fm) := by
        cases tL_in with
        | false => exact hcov
        | true => exact absurd hcov.2 (by decide)
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromM1_win_len3 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hlen3
            selected (hqb Fm rfl) ∅ (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        have his3 : c1L.is3 = (v10ColState C r 1).is3 := by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper hE1 hL1 (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hend
            selected (hqb Fm rfl) ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_exact_table_run_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hTcov hfirst
            (E := intLen C r) (n := n) hn_eq.le hcap hreal hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hLG hWG hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ hs_eq hr_eq ht_eq (fun _ => hist3)
          (fun h => hqB_helper hE1 hLG (by omega) (hist3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-- **Unified Clean-Interval Execution (`JuncFrontier` → `Open6Frontier M false`, NO `effectiveLast`!):**
Accepts EITHER a `.std` or `.m1` `JuncFrontier` with `WinInv3`, arbitrary external reserved set `U`
with `RunUSep C r (intLen C r) U`, handles BOTH `intLen = 3` and `intLen ≥ 4` WITHOUT `effectiveLast`
normalization on the final column, and produces `Open6Frontier M false`, `Open6Cov`, `OwnedBefore`,
`Disjoint F'.proc U`, and `SoundPool6 F' P_out`. -/
theorem clean_v10_exec_junc_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ} (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (U : Finset Plane) (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
    (hU_fut : U ⊆ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t))
    (hU_std : ∀ Fs, Jf = .std Fs → Disjoint Fs.proc U)
    (hU_m1 : ∀ Fm, Jf = .m1 Fm → Disjoint Fm.proc U ∧ (∀ u ∈ U, Fm.qLeft ≠ some u))
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    (allowedFirst : V10ColState → Prop)
    (hTcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (P_out : List DP6)
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
      (intLen C r = 3 →
        poolLeBool DP6.leBool P_out
          (poolExtractRunToOpen6 false false (v10ColState C r 1).hasR c1.hasL false
            (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13')) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 →
        poolLeBool DP6.leBool P_out
          (poolExtractRunToOpen6 false false (v10ColState C r 1).hasR c1.hasL false
            (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14)) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := v10ColState C r (n + 2)
      let b := frozenFinishBranch s (v10RawBranch C r n)
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
      poolLeBool DP6.leBool P_out
        (poolExtractRunToOpen6 true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged
          (T.poolAt (ctrlOf fS))) = true) :
    let r := cycShift (numIntervals_pos C) r0 t
    let m := intLen C r - 2
    ∃ F' : Open6Frontier M false,
      F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = v10RightSlot C r m ∧
      Disjoint F'.proc U ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc ∧
      Open6Cov C F' (intVert C r m) ∧
      SoundPool6 F' P_out := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hmono6 : ∀ {F' : Open6Frontier M false} {Q : List DP6},
      SoundPool6 F' Q → poolLeBool DP6.leBool P_out Q = true → SoundPool6 F' P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundDP6.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0))) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrlOf (v10EffectiveState C r cap 0))) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  have hprefix_of_len3 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      intLen C r = 3 →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      PrefixPrepay.SoundPool10Pre F1 anchor (entryPending C r) Q := fun hlen3 ⟨d, hd, hs⟩ =>
    ⟨d, hd, fun kv hkv hgt => (hs kv hkv hgt).to_anchor⟩
  have hpend_of_len3 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M},
      intLen C r = 3 → RunWinInv C r (intLen C r) 1 (cleanWx C nodeGeom r0 rule t) U anchor F1 →
      entryPending C r ⊆ F1.charged ∪ runDeferred F1 ∪ insOpt (v10RightSlot C r 1) ∅ := fun hlen3 W1 u hu => by
    have hemp : pendingFrom C r 1 = ∅ := by
      simpa only [show intLen C r - 2 = 1 by omega] using pendingFrom_end_empty hend
    exact W1.hpending_cov u hu (by simp [hemp])
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, hF0p, _, _, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool hinv
      have hU_init : Disjoint F0.proc U ∧ (∀ u ∈ U, u ∉ F0.charged) ∧ (∀ u ∈ U, F0.sCur ≠ some u) :=
        ⟨hF0p.symm ▸ hU_std Fs rfl,
         fun u hu hc => Finset.disjoint_left.mp hpb.hdisj hc (hU_fut hu),
         fun u hu hs => hpb.hs_not_fut u hs (hU_fut hu)⟩
      obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
        v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hP0 hS hend hsh0 U hU hU_init
      by_cases hlen3 : intLen C r = 3
      · have hm_eq : intLen C r - 2 = 1 := by omega
        let c1 := effectiveFirst (v10ColState C r 1)
        have hL1 := runReady_to_endLayout le_rfl hR1 (by rw [hR1.hrn]; rfl)
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hL1 hW1 hWx hU (by omega)
            (hpend_of_len3 hlen3 hW1) (hprefix_of_len3 hlen3 hP1)
            false false c1.hasL false
            (by rw [hL1.hs]; rfl)
            (by rw [hL1.hr]; simp [firstLeftSlot, c1]; cases v10ColState C r 1 <;> rfl)
            (fun h => by rw [hL1.ht] at h; simp at h)
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hO1, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [v10RightSlot_isSome, hq_tL]; exact (hinit_std Fs P13 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        have hm_eq : intLen C r - 2 = n + 2 := by omega
        have hP1_T := hmono10 hP1 (by rw [hq_tL]; exact (hinit_std Fs P13 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_exact_open6_run_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hTcov hfirst
            (E := intLen C r) (n := n) hn_eq.le hcap hreal hE1 hR1 hW1 hWx hU hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq⟩ := frozenOpen6_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hLG hWG hWx hU (by omega) (hpendG hn_eq) hPG
            true _ _ _ hs_eq hr_eq ht_eq
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hOG, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hcov_m1 : JuncCov C (deg3Idx C r) false (.m1 Fm) := by
        cases tL_in with
        | false => exact hcov
        | true => exact absurd hcov.2 (by decide)
      have hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u) :=
        ⟨(hU_m1 Fm rfl).1,
         fun u hu hc => Finset.disjoint_left.mp (hinv.h2.hinv.hch_disj (fun _ h => nomatch h)) hc (hU_fut hu),
         (hU_m1 Fm rfl).2⟩
      obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
        v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hend
          selected (hqb Fm rfl) U hU hU_init
      by_cases hlen3 : intLen C r = 3
      · have hm_eq : intLen C r - 2 = 1 := by omega
        let c1 := effectiveFirst (v10ColState C r 1)
        have hL1 := runReady_to_endLayout le_rfl hR1 (by rw [hR1.hrn]; rfl)
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hL1 hW1 hWx hU (by omega)
            (hpend_of_len3 hlen3 hW1) (hprefix_of_len3 hlen3 hP1)
            false false c1.hasL false
            (by rw [hL1.hs]; rfl)
            (by rw [hL1.hr]; simp [firstLeftSlot, c1]; cases v10ColState C r 1 <;> rfl)
            (fun h => by rw [hL1.ht] at h; simp at h)
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hO1, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [v10RightSlot_isSome]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        have hm_eq : intLen C r - 2 = n + 2 := by omega
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_exact_open6_run_win hg ht hnm1 hhasT hS T hT ctrlOf allowedFirst hTcov hfirst
            (E := intLen C r) (n := n) hn_eq.le hcap hreal hE1 hR1 hW1 hWx hU hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq⟩ := frozenOpen6_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hLG hWG hWx hU (by omega) (hpendG hn_eq) hPG
            true _ _ _ hs_eq hr_eq ht_eq
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hOG, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-! ## Section 4: Sub-Strip `MergedTCore` Runners & `WinInv3` Extraction Bridges -/

/-- Left-endpoint ownership predicate for merged apices entering block `t`. -/
abbrev BlockOwnedApex {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : ℕ)
    (t' : Plane) : Prop :=
  ∃ (i : ℕ) (_hi : i < blockOf rule.la t + 1)
    (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length i)
      (winOffExt C r0 rule.la rule.nodes.length (i + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t'

/-- Protected exclusion set `insert p_{m+3} (insert q_{m+2} (cleanWx ...))` used by
end-defect (`m5e`/`mnte`) and double-defect (`E5`/`Ent`) bridges. -/
noncomputable abbrev ProtectedWx {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t m : ℕ) :
    Finset Plane :=
  insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3))
    (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) (cleanWx C nodeGeom r0 rule t))

/-- Final endpoint defect condition at column `k`: either `deg(p_k) ≤ 4` or triangular `deg(p_k) ≤ 5`. -/
abbrev EndDefectAt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (k : ℕ) : Prop :=
  (unitNbs M.X (ivP C r k)).card ≤ 4 ∨
    isTriEdge M.X C (intVert C r k) ∧ (unitNbs M.X (ivP C r k)).card ≤ 5

/-- Generalization of `OuterV10Corners.single_col_apex_charged_le_three` to any interior column
`k` (`1 ≤ k`, `k + 1 ≤ intLen C r`): a degree-4 tri-tri vertex `p_k` forces at most `3` charged
neighbors of `q_k` whenever `p_k, p_{k+1}, q_{k-1} ∉ A`. -/
theorem substrip_apex_charged_le_three {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hT : intTEff C r ≤ 5 * Real.pi / 6) {k : ℕ} (hk1 : 1 ≤ k) (hkD : k + 1 ≤ intLen C r)
    (hdeg : (unitNbs M.X (ivP C r k)).card = 4)
    (ht0 : isTriEdge M.X C (intVert C r (k - 1)))
    (ht1 : isTriEdge M.X C (intVert C r k))
    {A : Finset Plane} (hp0 : ivP C r k ∉ A) (hp1 : ivP C r (k + 1) ∉ A)
    (hq0 : ivQ C r (k - 1) ∉ A) : (unitNbs M.X (ivQ C r k) ∩ A).card ≤ 3 := by
  classical
  have hkm : k - 1 + 1 = k := by omega
  have hprev : C.poly.prev (intVert C r k) = intVert C r (k - 1) := by
    conv_lhs => rw [← hkm]
    exact prev_intVert_succ C r (k - 1)
  have hf := deg4_tri_tri_unitNbs C (intVert C r k) hdeg (by rw [hprev]; exact ht0) ht1
  rw [hprev, next_intVert] at hf
  have hnb : unitNbs M.X (ivP C r k) = {ivP C r (k - 1), ivP C r (k + 1), ivQ C r (k - 1), ivQ C r k} := by
    have h := hf.2.2.2.2.2.2.2
    have hq_eq : qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r k)) = ivQ C r (k - 1) := by
      show qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r k)) =
        qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r (k - 1 + 1)))
      rw [hkm]
    rw [hq_eq] at h
    exact h
  have hed : dist (ivP C r k) (ivP C r (k + 1)) = 1 := by
    have h := C.edge_dist_one (intVert C r k); rwa [intVert_next] at h
  have hpd := qInt_dists hed
  have hp01 : ivP C r k ≠ ivP C r (k + 1) :=
    ne_of_apply_ne (dist (ivP C r k)) (by rw [hed, dist_self]; norm_num)
  have hn1 : ivP C r k ∈ unitNbs M.X (ivQ C r k) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hpd.1⟩
  have hn2 : ivP C r (k + 1) ∈ unitNbs M.X (ivQ C r k) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hpd.2⟩
  have h6 := M.deg_le_six (ivQ_mem_X C r ht1)
  let B := unitNbs M.X (ivQ C r k) ∩ A
  have hB : B ⊆ unitNbs M.X (ivQ C r k) := Finset.inter_subset_left
  have hp0B : ivP C r k ∉ B := fun h => hp0 (Finset.mem_inter.mp h).2
  have hp1B : ivP C r (k + 1) ∉ B := fun h => hp1 (Finset.mem_inter.mp h).2
  have hc := Finset.card_le_card (Finset.insert_subset hn1 (Finset.insert_subset hn2 hB))
  rw [Finset.card_insert_of_notMem (by simp [hp01, hp0B]), Finset.card_insert_of_notMem hp1B] at hc
  by_cases hd6 : (unitNbs M.X (ivQ C r k)).card = 6
  · have hsub : unitNbs M.X (ivP C r k) ⊆ {ivQ C r k, ivP C r (k - 1), ivQ C r (k - 1), ivP C r (k + 1)} := by
      rw [hnb]; intro x hx
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc] using hx
    have hneq : dist (ivQ C r k) (ivP C r (k - 1)) ≠ 1 := by
      rw [dist_comm]
      exact (interval_p_q_dist_gt_one_right C r hT (j₁ := k - 1) (j₂ := k) (by omega) (by omega)).2.1
    have hdq := GeomPentagon.apex_deg6_forces_adj_q M.hX hn1 hsub hneq hd6
    have hnq : ivQ C r (k - 1) ∈ unitNbs M.X (ivQ C r k) :=
      Finset.mem_filter.mpr ⟨ivQ_mem_X C r ht0, hdq⟩
    have hqB : ivQ C r (k - 1) ∉ B := fun h => hq0 (Finset.mem_inter.mp h).2
    have hq_ne_p0 : ivQ C r (k - 1) ≠ ivP C r k := by
      have hq_eq : ivQ C r (k - 1) = qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r k)) := by
        show qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r (k - 1 + 1))) = _
        rw [hkm]
      rw [hq_eq]; exact hf.2.2.1
    have hq_ne_p1 : ivQ C r (k - 1) ≠ ivP C r (k + 1) := by
      have hq_eq : ivQ C r (k - 1) = qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r k)) := by
        show qInt (C.poly.v (intVert C r (k - 1))) (C.poly.v (intVert C r (k - 1 + 1))) = _
        rw [hkm]
      rw [hq_eq]; exact hf.2.2.2.1
    have hc3 := Finset.card_le_card
      (Finset.insert_subset hnq (Finset.insert_subset hn1 (Finset.insert_subset hn2 hB)))
    rw [Finset.card_insert_of_notMem (by simp [hq_ne_p0, hq_ne_p1, hqB]),
      Finset.card_insert_of_notMem (by simp [hp01, hp0B]),
      Finset.card_insert_of_notMem hp1B] at hc3
    change B.card ≤ 3
    omega
  · change B.card ≤ 3
    omega

/-- **Arbitrary-Substrip `MergedTCore` Fixed-Point Runner (`mergedTCore_fixpoint_run`):**
Generalizes `OuterMergedT.mergedT_fixpoint_run` to an arbitrary external exclusion set `Wx`
(such as `insert (ivP C r (m + 3)) (insert (ivQ C r (m + 2)) (cleanWx ...))` for protected
endpoint/double-defect bridges), propagating `MergedTCore`, `OwnedBefore`, `∀ y ∈ Wx, y ∉ H.proc`,
exact `(tPrev, sPrev, rCur)` trajectory flags, and `SoundPool10` against any closed `FixPoolTable`. -/
theorem mergedTCore_fixpoint_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {Wx : Finset Plane} {F₀ : RunFrontier M}
    (hcore₀ : MergedTCore C (cycShift (numIntervals_pos C) r0 t) E m₀ Wx (τ.U 0) F₀)
    (hown₀ : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F₀.proc)
    (htP₀ : F₀.tPrev = τ.tP 0) (hsP₀ : F₀.sPrev = τ.sP 0) (hrC₀ : F₀.rCur = τ.rC 0)
    (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hLE : m₀ + L + 2 ≤ E)
    (hdeg : ∀ k < L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M,
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) E (m₀ + k) Wx (τ.U k) F →
      F.tPrev = τ.tP k → F.sPrev = τ.sP k → F.rCur = τ.rC k →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F
        (τ.cl k) (τ.te k) (τ.qe k) (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' → BlockOwnedApex C nodeGeom r0 rule t t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges) :
    ∃ H : RunFrontier M,
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) E (m₀ + L) Wx (τ.U L) H ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) H.proc ∧
      (∀ y ∈ Wx, y ∉ F₀.proc → y ∉ H.proc) ∧
      H.tPrev = τ.tP L ∧ H.sPrev = τ.sP L ∧ H.rCur = τ.rC L ∧
      SoundPool10 H (T.poolAt (τ.ctrl L)) := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have hT_ang := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom ht
  have key : ∀ k, k ≤ L → ∃ H : RunFrontier M,
      MergedTCore C r E (m₀ + k) Wx (τ.U k) H ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) H.proc ∧
      (∀ y ∈ Wx, y ∉ F₀.proc → y ∉ H.proc) ∧
      H.tPrev = τ.tP k ∧ H.sPrev = τ.sP k ∧ H.rCur = τ.rC k ∧
      SoundPool10 H (T.poolAt (τ.ctrl k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨F₀, hcore₀, hown₀, fun _ _ h => h, htP₀, hsP₀, hrC₀, hP₀⟩
    | succ k ih =>
      intro hk
      have hk' : k < L := by omega
      obtain ⟨F, hcore, hown, hWx, htP, hsP, hrC, hP⟩ := ih (by omega)
      have hD := hdata k hk' F hcore htP hsP hrC
      have hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := hcore.hend
      obtain ⟨S, hSp, hSq, hSt, hSs, hSr, hcore', _⟩ :=
        mergedTCore_step C r hT_ang hcore hP (by omega) (hdeg k hk')
          (htri k (by omega)) (htri (k + 1) (by omega))
          (τ.st3 k) (τ.cl k) (τ.te k) (τ.qe k) (τ.tC k) (τ.sN k) (τ.rN k) hD
      have hP' : SoundPool10 S.nextFrontier (T.poolAt (τ.ctrl (k + 1))) :=
        soundPool10_of_checkFixEdge_eq S
          (by simp only [MergedTTraj.params, htP, hsP, hrC]) hP (T.edge_sound hT (hedge k hk'))
      have hown' : OwnedBefore C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length)
          (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
          (blockOf rule.la t + 1) S.nextFrontier.proc := by
        change OwnedBefore _ _ _ _ _ (colNextProc F S.pK S.qK S.tCur)
        rw [colNextProc, hSp, hSq, hSt]
        have hown_t : OwnedBefore C (winBaseIdx C r0 rule.la)
            (winOffExt C r0 rule.la rule.nodes.length)
            (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
            (blockOf rule.la t + 1) (insOpt (τ.tC k) F.proc) := by
          cases htc : τ.tC k with
          | none => simpa [insOpt] using hown
          | some t' =>
            simp only [insOpt]
            exact ownedBefore_insert C hown (Or.inr (htown k hk' t' htc))
        exact ownedBefore_insert C
          (ownedBefore_insert C hown_t (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
            interval_q_leftDeep hg ht hnm1 (by omega) (htri (k + 1) (by omega))⟩))
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, hb, .deep,
            interval_p_leftDeep hg ht hnm1 (by omega)⟩)
      have hWx' : ∀ y ∈ Wx, y ∉ F₀.proc → y ∉ S.nextFrontier.proc := by
        intro y hy hy0 hyP
        change y ∈ colNextProc F S.pK S.qK S.tCur at hyP
        rw [colNextProc, hSp, hSq, hSt] at hyP
        rcases Finset.mem_insert.mp hyP with rfl | hyP
        · exact (hcore.hWx_sep _ hy).2 (m₀ + k + 1) (by omega) rfl
        · rcases Finset.mem_insert.mp hyP with rfl | hyP
          · exact ((hcore.hWx_sep _ hy).1 (m₀ + k + 1) (by omega)).2 rfl
          · rcases mem_insOpt_ew.mp hyP with htc | hyF
            · exact (hcore.hU y (hD.htCur y htc).1).2.2.2.2.1 hy
            · exact hWx y hy hy0 hyF
      have htP' : S.nextFrontier.tPrev = τ.tP (k + 1) := by
        change (if τ.cl k = true then none else S.tCur) = τ.tP (k + 1)
        rw [hSt, hlink.htP k hk']
      have hsP' : S.nextFrontier.sPrev = τ.sP (k + 1) := by
        change S.sNext = τ.sP (k + 1); rw [hSs, hlink.hsP k hk']
      have hrC' : S.nextFrontier.rCur = τ.rC (k + 1) := by
        change S.rCurNext = τ.rC (k + 1); rw [hSr, hlink.hrC k hk']
      refine ⟨S.nextFrontier, ?_, hown', hWx', htP', hsP', hrC', hP'⟩
      simpa only [Nat.add_assoc] using hcore'
  exact key L le_rfl

/-- **Oracle-Free Conservative Sub-Strip Runner (`substrip_conservative_run`):**
Executes `L` consecutive degree-4 tri-tri columns (`tCur = sNext = rCurNext = none`, `te = 0`,
`qe = 3` proved via `substrip_apex_charged_le_three`) over an arbitrary `(E, m₀, Wx, U)` against
any closed `FixPoolTable`, propagating `MergedTCore`, `OwnedBefore`, `∀ y ∈ Wx, y ∉ H.proc`,
and exact cleared deferred flags. -/
theorem substrip_conservative_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ) (L : ℕ)
    {E m₀ : ℕ} {Wx U : Finset Plane} {F₀ : RunFrontier M} {r₀ : Option Plane}
    (hcore₀ : MergedTCore C (cycShift (numIntervals_pos C) r0 t) E m₀ Wx U F₀)
    (hown₀ : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F₀.proc)
    (htP₀ : F₀.tPrev = none) (hsP₀ : F₀.sPrev = none) (hrC₀ : F₀.rCur = r₀)
    (hP₀ : SoundPool10 F₀ (T.poolAt (ctrl 0)))
    (hLE : m₀ + L + 2 ≤ E)
    (hdeg : ∀ k < L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hq_U : ∀ k < L, ∀ u ∈ U, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)) u ≠ 1)
    (hedge0 : 0 < L → (ctrl 0, ctrl 1,
      ⟨false, false, false, false, false, false, false, r₀.isSome, false, false, 0, 3⟩) ∈ T.edges)
    (hedgeS : ∀ k, 1 ≤ k → k < L → (ctrl k, ctrl (k + 1),
      ⟨false, false, false, false, false, false, false, false, false, false, 0, 3⟩) ∈ T.edges) :
    ∃ H : RunFrontier M,
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) E (m₀ + L) Wx U H ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) H.proc ∧
      (∀ y ∈ Wx, y ∉ F₀.proc → y ∉ H.proc) ∧
      H.tPrev = none ∧ H.sPrev = none ∧ H.rCur = (if L = 0 then r₀ else none) ∧
      SoundPool10 H (T.poolAt (ctrl L)) := by
  let r := cycShift (numIntervals_pos C) r0 t
  let τ : MergedTTraj :=
    { U := fun _ => U
      ctrl := ctrl
      st3 := fun _ => false
      cl := fun _ => false
      te := fun _ => 0
      qe := fun _ => 3
      tC := fun _ => none
      sN := fun _ => none
      rN := fun _ => none
      tP := fun _ => none
      sP := fun _ => none
      rC := fun k => if k = 0 then r₀ else none }
  have hlink : τ.Linked L := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hT_ang := hg.hT_bound t ht hnm1
  have hdata : ∀ k < L, ∀ F : RunFrontier M,
      MergedTCore C r E (m₀ + k) Wx U F → F.tPrev = none → F.sPrev = none →
      F.rCur = (if k = 0 then r₀ else none) →
      MergedTColData C r (m₀ + k) U U F false 0 3 none none none := by
    intro k hk F hcore htP _ _
    have hE := hcore.hend
    refine
      { hU'_sub := Finset.Subset.refl _
        hU_split := fun u hu => Or.inl hu
        htCur := fun _ h => nomatch h
        htCur_nbs := fun _ h => nomatch h
        htCur_ext := fun _ h => nomatch h
        hsNext := fun _ h => nomatch h
        hrNext := fun _ h => nomatch h
        hqPrev_U' := hq_U k hk
        htPrev_U' := fun _ h => by rw [htP] at h; cases h
        hqK_ext := ?_ }
    have hkm : m₀ + k + 1 - 1 = m₀ + k := by omega
    refine substrip_apex_charged_le_three C r hT_ang (k := m₀ + k + 1) (by omega) (by omega)
      (hdeg k hk) (by rw [hkm]; exact htri k (by omega)) (htri (k + 1) (by omega)) ?_ ?_ ?_
    · exact (hcore.hfresh _ (ivP_mem_runFutureSet C r le_rfl (by omega))).2
    · exact (hcore.hfresh _ (ivP_mem_runFutureSet C r (by omega) (by omega))).2
    · rw [hkm, ← hcore.hqPrev]; exact F.hq_not_ch
  have hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges := by
    intro k hk
    cases k with
    | zero => simpa [τ, MergedTTraj.params] using hedge0 hk
    | succ k' => simpa [τ, MergedTTraj.params] using hedgeS (k' + 1) (by omega) hk
  exact mergedTCore_fixpoint_run hg ht hnm1 T hT τ L hcore₀ hown₀ htP₀ hsP₀
    (by simpa [τ] using hrC₀) hP₀ hLE hdeg htri hlink hdata (fun _ _ _ h => nomatch h) hedge

/-- **`WinInv3` Upgrade of `OuterMergedTExec.mergedT_extract_std_gen` (`mergedTRunInv_extract_std_winInv3`):**
Extracts any `MergedTRunInv` at the final column `m = intLen C r - 2` (with flushed `U = ∅`) into
`JuncCov`, `SoundJuncPool`, and `WinInv3` for BOTH `em_out = 0` (`leave_s = false`) AND
`em_out = 1` (`leave_s = true` with realized `SharedEntryPayload` on `sM`). -/
theorem mergedTRunInv_extract_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧
      sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) sm = 1)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome))
    {em_out : ℕ} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (hshared : em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
      ∀ u, sM = some u →
        let r' := cycShift (numIntervals_pos C) r0 (t + 1)
        v10ColState C r' 1 = .st2 ∧ u = v10LeftPoint C r' 1 ∧ dist (ivQ C r' 2) u ≠ 1) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3
          leave_s 0 P)) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  subst hE
  set r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hlast : intVert C r (m + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hED, intVert_last, cycShift_succ_ew]
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C r (m + 2))) := by
    show isTriEdge M.X C (C.poly.prev (intVert C r (m + 1 + 1)))
    rw [prev_intVert_succ]; exact htri1
  have hdegE : (unitNbs M.X (C.poly.v (intVert C r (m + 2)))).card = 3 := by
    rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)} := by
    have h := (deg3_unitNbs_of_tri_in C (intVert C r (m + 2)) hdegE htriE).2.2.2.2
    have hp : C.poly.prev (intVert C r (m + 2)) = intVert C r (m + 1) :=
      prev_intVert_succ C r (m + 1)
    rw [hp, next_intVert] at h
    exact h
  obtain ⟨F1, hproc1, hpCur1, hqCur1, hsCur1, hpre_sub, hpre_char, hcov1, hP1⟩ :=
    mergedTCore_extract_std_gen C r hT hinv.core hP hdeg1 htri0 htri1 hnbE sM leave_s
      (fun sm h => ⟨(hsM sm h).1, (hsM sm h).2.1, (hsM sm h).2.2.1⟩) M_ge_2 has_R_Mm1 has_L_M
      st3 hs_eq hr_eq
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← cycShift_succ_ew, ← hlast]; exact htriE
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [hproc1, blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C hinv.hown (Or.inr ?_)) (Or.inl ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .p1, ?_⟩
      rw [show m + 1 = intLen C r - 1 from by omega]
      exact interval_p_leftP1 ht
    · show C.poly.v (intVert C r (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hED,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
  have hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
    rw [← hlast]; exact hcov1
  have hsCur_some : ∀ u, F1.sCur = some u → leave_s = true ∧ sM = some u := by
    intro u h
    rw [hsCur1] at h
    by_cases hl : leave_s = true
    · simp only [hl, ↓reduceIte] at h; exact ⟨hl, h⟩
    · simp [hl] at h
  have hs1 : em_out ≠ 1 → F1.sCur = none := by
    intro hne
    rw [hsCur1]
    rcases hem1 hne with h | h <;> simp [h]
  refine winInv3_finish_nonM1_std_shared hg hcf ht hnm1 (tL_out := true) htL.symm hem2 hs1
    hown1 hFcov1 (by rw [hqCur1]; rfl) ?_ hpre_sub ?_ ?_ hP1
  · intro u hu
    have hsm := hsM u (hsCur_some u hu).2
    refine ⟨ivQ C r m, ?_, ?_, hsm.2.2.2⟩
    · rw [hproc1]
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← hinv.core.hqPrev]; exact F.hq_mem
    · rw [hpCur1]
      exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2
  · rw [Finset.disjoint_left]
    intro y hy hf
    obtain ⟨hy3, hyW⟩ := hpre_char y hy
    obtain ⟨-, j, hj, kR, hjge, -⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hf
    rw [blockOf_succ] at hjge
    refine hyW (mem_cleanWx_iff.mpr ⟨by omega, ?_⟩)
    rw [hy3, ← hED]
  · intro ht1 u hu
    by_cases hem1_eq : em_out = 1
    · obtain ⟨hl, hsu⟩ := hsCur_some u hu
      exact hshared hem1_eq ht1 hl u hsu
    · rw [hs1 hem1_eq] at hu; cases hu

/-- **`WinInv3` Upgrade of `OuterMergedTExec.mergedT_fixpoint_exit_std_gen`:**
Runs an arbitrary `MergedTTraj` against a closed `FixPoolTable` and extracts into `WinInv3` for
BOTH `em_out = 0` and `em_out = 1`. -/
theorem mergedT_fixpoint_exit_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hE : E = m₀ + L + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F
        (τ.cl k) (τ.te k) (τ.qe k) (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' → BlockOwnedApex C nodeGeom r0 rule t t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅)
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧
      sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 3) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) sm = 1)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : (τ.sP L).isSome = (M_ge_2 && has_R_Mm1 && !(τ.tP L).isSome))
    (hr_eq : (τ.rC L).isSome = (has_L_M && !(τ.tP L).isSome))
    {em_out : ℕ} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (hshared : em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
      ∀ u, sM = some u →
        let r' := cycShift (numIntervals_pos C) r0 (t + 1)
        v10ColState C r' 1 = .st2 ∧ u = v10LeftPoint C r' 1 ∧ dist (ivQ C r' 2) u ≠ 1)
    (P_exit : List DP13)
    (hexit : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M (τ.tP L).isSome st3 leave_s 0
        (T.poolAt (τ.ctrl L))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F, hst, hP⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ (by omega)
      (fun k hk => hdeg k (by omega)) (fun k hk => htri k (by omega)) hlink hdata htown hedge
  have hsMF := hsM F hst
  obtain ⟨hinv, h1, h2, h3⟩ := hst
  rw [hflushU] at hinv
  obtain ⟨F', hcov, hsound, hwin⟩ :=
    mergedTRunInv_extract_std_winInv3 hg hcf ht hnm1 hinv hP hE hED
      (hdeg L le_rfl) (htri L (by omega)) (htri (L + 1) le_rfl) sM leave_s hsMF M_ge_2
      has_R_Mm1 has_L_M st3 (by rw [h2, h1]; exact hs_eq) (by rw [h3, h1]; exact hr_eq)
      hem2 hem1 hshared
  rw [h1] at hsound
  exact ⟨F', hcov, SoundPool13.of_poolLeBool hexit hsound, hwin⟩

/-- **`WinInv3` Upgrade of `OuterMergedTExec.mergedT_fixpoint_exit_m1In_gen` (`em_out = 2`).** -/
theorem mergedT_fixpoint_exit_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hE : E = m₀ + L + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F
        (τ.cl k) (τ.te k) (τ.qe k) (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' → BlockOwnedApex C nodeGeom r0 rule t t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅)
    (sM : Option Plane)
    (hsM : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : (τ.sP L).isSome = (M_ge_2 && has_R_Mm1 && !(τ.tP L).isSome))
    (hr_eq : (τ.rC L).isSome = (has_L_M && !(τ.tP L).isSome))
    (hst3 : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → st3 = false →
      (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 1)) ∩ insOpt sM F.charged).card ≤ 2)
    (P_exit : List DP13)
    (hexit : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M (τ.tP L).isSome st3
        (T.poolAt (τ.ctrl L))) = true) :
    ∃ F' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In F') ∧
      SoundJuncPool (.m1In F') (.std P_exit) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In F') := by
  obtain ⟨F', hcov, hP, hwin2⟩ :=
    mergedT_fixpoint_exit_m1In_gen hg ht hnm1 ht1 hm1_next T hT τ L h₀ hP₀ hE hED
      hdeg htri hlink hdata htown hedge hflushU sM hsM M_ge_2 has_R_Mm1 has_L_M st3
      hs_eq hr_eq hst3 P_exit hexit
  exact ⟨F', hcov, hP, winInv3_of_winInv2_m1In hwin2⟩

/-- Bundled closed-table trajectory witness for a `MergedTCore` sub-strip run from column `m₀`
over `L` columns (`m₀ → m₀ + L`) with exclusion set `Wx`, initial deferred flags `(none, none, r₀)`,
and flushed reserved sets `τ.U 0 = ∅` and `τ.U L = ∅`. -/
structure SubstripTrajCert {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t E m₀ L : ℕ) (Wx : Finset Plane) (r₀ : Option Plane)
    (T : FixPoolTable) (τ : MergedTTraj) : Prop where
  hT : T.closedOK = true
  hU0 : τ.U 0 = ∅
  htP0 : τ.tP 0 = none
  hsP0 : τ.sP 0 = none
  hrC0 : τ.rC 0 = r₀
  hUL : τ.U L = ∅
  hlink : τ.Linked L
  hdata : ∀ k < L, ∀ F : RunFrontier M,
    MergedTCore C (cycShift (numIntervals_pos C) r0 t) E (m₀ + k) Wx (τ.U k) F →
    F.tPrev = τ.tP k → F.sPrev = τ.sP k → F.rCur = τ.rC k →
    MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F
      (τ.cl k) (τ.te k) (τ.qe k) (τ.tC k) (τ.sN k) (τ.rN k)
  htown : ∀ k < L, ∀ t', τ.tC k = some t' → BlockOwnedApex C nodeGeom r0 rule t t'
  hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges

/-- Exit flag consistency for a sub-strip trajectory `τ` at step `L`. -/
structure SubstripExitFlags (τ : MergedTTraj) (L : ℕ) (M_ge_2 has_R has_L : Bool) : Prop where
  hs_eq : (τ.sP L).isSome = (M_ge_2 && has_R && !(τ.tP L).isSome)
  hr_eq : (τ.rC L).isSome = (has_L && !(τ.tP L).isSome)

/-- Bundled reserved left-run frontier witness arriving at a mid-corner (`m5i` or `mnti`) at column `m`. -/
structure ReservedCornerLeft {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t m : ℕ) (R : Finset Plane) (F : RunFrontier M) (P : List DP10)
    (sLeft : Option Plane) (L4_ge_2 left_R left_L : Bool) : Prop where
  hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m R F
  hP : SoundPool10 F P
  hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1)
  htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
    OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
    x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1)
  hsLeft : ∀ s, sLeft = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) m ∧
    s ∈ insOpt F.sPrev (insOpt F.rCur F.charged) ∧ s ∉ F.proc
  hsFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome)
  hrFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome)

/-! ## Section 5: Corner-Composed Interval Execution → `WinInv3` -/

/-! ### Section 5a: Endpoint-Defect Families (`A5`, `Ant`, `m5e`, `mnte`) -/

/-- **`A5`/`Ant` Standard-Entry Execution into `WinInv3` (`a5_ant_std_winInv3`).** -/
theorem a5_ant_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) (cleanWx C nodeGeom r0 rule t) r1 T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 tL_in (tL_in && et0) (poolPrepNonM1 tL_in et0 (t == 0) em_in P))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
        v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)) v = 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3 false 0
        (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := a5_ant_std_clean_bridge hg hcf ht hnm1 et0 ht0 hD hdeg1
    (hdeg_clean 2 le_rfl (by omega)) htri hpre hPF hsF r1 sM hr
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 2) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 1) (by omega) (by omega))
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hPG0 => by
      have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ 0 G0 :=
        ⟨by rw [hcert.hU0]; exact hI0, htG0.trans hcert.htP0.symm, hsG0.trans hcert.hsP0.symm, hrG0.trans hcert.hrC0.symm⟩
      have hPG0' := SoundPool10.of_poolLeBool (by simpa only [hqF] using hinit_dom qe hqe) hPG0
      obtain ⟨H, hstH, hPH⟩ := mergedT_fixpoint_run hg ht hnm1 T hcert.hT τ
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) hst0 hPG0' (by omega)
        (fun k hk => hdeg_clean (2 + k + 1) (by omega) (by omega))
        (fun k hk => htri (2 + k) (by omega) (by omega))
        hcert.hlink (fun k hk F' hst => hcert.hdata k hk F' hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
        hcert.htown hcert.hedge
      have hsMH := hsM H hstH
      obtain ⟨hIH, htH, hsH, hrH⟩ := hstH
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 2 by omega] at hIH
      exact ⟨H, hIH, hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq, hsMH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **`A5`/`Ant` `M1`-Entry Execution into `WinInv3` (`a5_ant_m1_winInv3`).** -/
theorem a5_ant_m1_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) (cleanWx C nodeGeom r0 rule t) r1 T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromFrontier et0 false r1.isSome qe
        (if et0 then poolStepA5FromM1 P else
          poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
        v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)) v = 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3 false 0
        (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := a5_ant_m1_clean_bridge hg hcf ht hnm1 et0 ht0 hD hdeg1
    (hdeg_clean 2 le_rfl (by omega)) htri hcov hP hinv.h2 r1 sM hr
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 2) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 1) (by omega) (by omega))
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hPG0 => by
      have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ 0 G0 :=
        ⟨by rw [hcert.hU0]; exact hI0, htG0.trans hcert.htP0.symm, hsG0.trans hcert.hsP0.symm, hrG0.trans hcert.hrC0.symm⟩
      obtain ⟨H, hstH, hPH⟩ := mergedT_fixpoint_run hg ht hnm1 T hcert.hT τ
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) hst0
        (SoundPool10.of_poolLeBool (hinit_dom qe hqe) hPG0) (by omega)
        (fun k hk => hdeg_clean (2 + k + 1) (by omega) (by omega))
        (fun k hk => htri (2 + k) (by omega) (by omega))
        hcert.hlink (fun k hk F' hst => hcert.hdata k hk F' hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
        hcert.htown hcert.hedge
      have hsMH := hsM H hstH
      obtain ⟨hIH, htH, hsH, hrH⟩ := hstH
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 2 by omega] at hIH
      exact ⟨H, hIH, hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq, hsMH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **`m5e`/`mnte` Standard-Entry Execution into `WinInv3` (`end_defect_std_winInv3`):**
Handles BOTH `em_in = 0` and `em_in = 1` automatically via `SharedEntry` from `winInv3_prep_nonM1_std`. -/
theorem end_defect_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg_clean : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    {Fs : Frontier M} {P : List DP13} {tL_in t0_cur : Bool} {em_in : ℕ}
    (ht0_eq : t0_cur = (nodeGeom (rule.nodes[t]'ht)).t0)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (sM : Option Plane) (T : FixPoolTable) (τ : Option Plane → MergedTTraj)
    (hcert : ∀ r1, (r1.isSome = true → em_in = 1 ∧ t ≠ 0) →
      SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) 1
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)
        (ProtectedWx C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) r1 T (τ r1))
    (hinit_dom : ∀ r1, (r1.isSome = true → em_in = 1 ∧ t ≠ 0) → ∀ qe ≤ 3,
      poolLeBool DP10.leBool (T.poolAt ((τ r1).ctrl 0))
        (poolInitRunFromFrontier tL_in tL_in r1.isSome qe (poolPrepNonM1 tL_in t0_cur (t == 0) em_in P)) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : ∀ r1, (r1.isSome = true → em_in = 1 ∧ t ≠ 0) →
      SubstripExitFlags (τ r1) (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ r1, (r1.isSome = true → em_in = 1 ∧ t ≠ 0) → ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 t) - 4
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m (ProtectedWx C nodeGeom r0 rule t m) ∅ H →
      H.tPrev = (τ r1).tP L → H.sPrev = (τ r1).sP L → H.rCur = (τ r1).rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : ∀ r1, (r1.isSome = true → em_in = 1 ∧ t ≠ 0) →
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
          (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
            ((τ r1).tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3 false 1
            (T.poolAt ((τ r1).ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, hshF, hPF, hpre⟩ :=
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0_eq rfl hcov hP hinv
  let r1 : Option Plane := F.sCur
  have hr1_ok : r1.isSome = true → em_in = 1 ∧ t ≠ 0 := fun hs =>
    ⟨by by_contra hne; simp [r1, hs_ne1 hne] at hs, by intro ht0; simp [r1, hs_t0 ht0] at hs⟩
  have hct := hcert r1 hr1_ok
  have hdef' : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) := by
    simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2 =
      intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega] using hdefect
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := end_defect_std_clean_bridge hg hcf ht hnm1 hD
    (hdeg_clean 1 le_rfl (by omega)) (hdeg_clean 2 (by omega) (by omega)) htri hpre hPF r1 sM
    (fun v hv => ⟨hv, (hshF v hv).2.2⟩) (fun hn v hv => by change F.sCur = none at hn; rw [hn] at hv; cases hv)
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) (by omega) (by omega)) hdef'
    (T.poolAt ((τ r1).ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))
    M_ge_2 has_R has_L ((τ r1).tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hoG0 hpG0 hqG0 hPG0 => by
      obtain ⟨H, hIH, hoH, hWxH, htH, hsH, hrH, hPH⟩ :=
        mergedTCore_fixpoint_run hg ht hnm1 T hct.hT (τ r1)
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)
          (by rw [hct.hU0]; exact hI0) (by simpa only [blockOf_succ] using hoG0)
          (htG0.trans hct.htP0.symm) (hsG0.trans hct.hsP0.symm) (hrG0.trans hct.hrC0.symm)
          (SoundPool10.of_poolLeBool (by simpa only [hqF] using hinit_dom r1 hr1_ok qe hqe) hPG0)
          (by omega) (fun k hk => hdeg_clean (1 + k + 1) (by omega) (by omega))
          (fun k hk => htri (1 + k) (by omega)) hct.hlink hct.hdata hct.htown hct.hedge
      rw [hct.hUL, show 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 3 by omega] at hIH
      exact ⟨H, hIH, by simpa only [blockOf_succ] using hoH,
        hWxH _ (Finset.mem_insert_self _ _) hpG0,
        hWxH _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hqG0,
        hPH, by rw [htH], by rw [hsH]; exact (hfl r1 hr1_ok).hs_eq,
        by rw [hrH]; exact (hfl r1 hr1_ok).hr_eq, hsM r1 hr1_ok H hIH htH hsH hrH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool (hexit r1 hr1_ok) hGP,
    winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **`m5e`/`mnte` `M1`-Entry Execution into `WinInv3` (`end_defect_m1_winInv3`).** -/
theorem end_defect_m1_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg_clean : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true → (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
      {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1,
       ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (sM : Option Plane) (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) 1
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)
      (ProtectedWx C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) none T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromM1 in_m1_sel false st1_is_2 qe qb_ext P) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 t) - 4
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m (ProtectedWx C nodeGeom r0 rule t m) ∅ H →
      H.tPrev = τ.tP L → H.sPrev = τ.sP L → H.rCur = τ.rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  have hdef' : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) := by
    simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2 =
      intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega] using hdefect
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := end_defect_m1_clean_bridge hg hcf ht hnm1 hD
    (hdeg_clean 1 le_rfl (by omega)) (hdeg_clean 2 (by omega) (by omega)) htri
    hcov hP hinv.h2 in_m1_sel st1_is_2 qb_ext hqb sM
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) (by omega) (by omega)) hdef'
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hoG0 hpG0 hqG0 hPG0 => by
      obtain ⟨H, hIH, hoH, hWxH, htH, hsH, hrH, hPH⟩ :=
        mergedTCore_fixpoint_run hg ht hnm1 T hcert.hT τ
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)
          (by rw [hcert.hU0]; exact hI0) (by simpa only [blockOf_succ] using hoG0)
          (htG0.trans hcert.htP0.symm) (hsG0.trans hcert.hsP0.symm) (hrG0.trans hcert.hrC0.symm)
          (SoundPool10.of_poolLeBool (hinit_dom qe hqe) hPG0) (by omega)
          (fun k hk => hdeg_clean (1 + k + 1) (by omega) (by omega))
          (fun k hk => htri (1 + k) (by omega)) hcert.hlink hcert.hdata hcert.htown hcert.hedge
      rw [hcert.hUL, show 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 3 by omega] at hIH
      exact ⟨H, hIH, by simpa only [blockOf_succ] using hoH,
        hWxH _ (Finset.mem_insert_self _ _) hpG0,
        hWxH _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hqG0,
        hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq,
        hsM H hIH htH hsH hrH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-! ### Section 5b: Double-Defect Families (`E5`, `Ent`, Triangular & Non-Triangular) -/

/-- **Triangular-End Double-Defect Standard-Entry Execution into `WinInv3`.** -/
theorem tri_end_double_defect_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (hdegLast : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))).card ≤ 5)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) (cleanWx C nodeGeom r0 rule t) r1 T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 tL_in (tL_in && et0) (poolPrepNonM1 tL_in et0 (t == 0) em_in P))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := tri_end_double_defect_std_clean_bridge hg hcf ht hnm1 et0 ht0
    (by omega) hdeg1 (hdeg_clean 2 le_rfl (by omega)) htri hpre hPF hsF r1 sM hr
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) (by omega) (by omega))
    (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2 =
      intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega] using hdegLast)
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hPG0 => by
      have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ 0 G0 :=
        ⟨by rw [hcert.hU0]; exact hI0, htG0.trans hcert.htP0.symm, hsG0.trans hcert.hsP0.symm, hrG0.trans hcert.hrC0.symm⟩
      obtain ⟨H, hstH, hPH⟩ := mergedT_fixpoint_run hg ht hnm1 T hcert.hT τ
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) hst0
        (SoundPool10.of_poolLeBool (by simpa only [hqF] using hinit_dom qe hqe) hPG0) (by omega)
        (fun k hk => hdeg_clean (2 + k + 1) (by omega) (by omega))
        (fun k hk => htri (2 + k) (by omega) (by omega))
        hcert.hlink (fun k hk F' hst => hcert.hdata k hk F' hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
        hcert.htown hcert.hedge
      have hsMH := hsM H hstH
      obtain ⟨hIH, htH, hsH, hrH⟩ := hstH
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 3 by omega] at hIH
      exact ⟨H, hIH, hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq, hsMH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **General Double-Defect Standard-Entry Execution into `WinInv3` (`E5`/`Ent`).** -/
theorem double_defect_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)
      (ProtectedWx C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) r1 T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 tL_in (tL_in && et0) (poolPrepNonM1 tL_in et0 (t == 0) em_in P))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 t) - 5
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m (ProtectedWx C nodeGeom r0 rule t m) ∅ H →
      H.tPrev = τ.tP L → H.sPrev = τ.sP L → H.rCur = τ.rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
  have hdef' : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) := by
    simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2 =
      intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega] using hdefect
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := double_defect_std_clean_bridge hg hcf ht hnm1 et0 ht0 hD hdeg1
    (hdeg_clean 2 le_rfl (by omega)) htri hpre hPF hsF r1 sM hr
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) (by omega) (by omega)) hdef'
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hoG0 hpG0 hqG0 hPG0 => by
      obtain ⟨H, hIH, hoH, hWxH, htH, hsH, hrH, hPH⟩ :=
        mergedTCore_fixpoint_run hg ht hnm1 T hcert.hT τ
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)
          (by rw [hcert.hU0]; exact hI0) (by simpa only [blockOf_succ] using hoG0)
          (htG0.trans hcert.htP0.symm) (hsG0.trans hcert.hsP0.symm) (hrG0.trans hcert.hrC0.symm)
          (SoundPool10.of_poolLeBool (by simpa only [hqF] using hinit_dom qe hqe) hPG0) (by omega)
          (fun k hk => hdeg_clean (2 + k + 1) (by omega) (by omega))
          (fun k hk => htri (2 + k) (by omega) (by omega)) hcert.hlink hcert.hdata hcert.htown hcert.hedge
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 3 by omega] at hIH
      exact ⟨H, hIH, by simpa only [blockOf_succ] using hoH,
        hWxH _ (Finset.mem_insert_self _ _) hpG0,
        hWxH _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hqG0,
        hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq,
        hsM H hIH htH hsH hrH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **Non-Triangular-Start Double-Defect `M1`-Entry Execution into `WinInv3`.** -/
theorem double_defect_m1_nt_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4)
    (hdeg_clean : ∀ k, 2 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)
      (ProtectedWx C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) r1 T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromFrontier false false r1.isSome qe
        (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 t) - 5
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m (ProtectedWx C nodeGeom r0 rule t m) ∅ H →
      H.tPrev = τ.tP L → H.sPrev = τ.sP L → H.rCur = τ.rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  have hdef' : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) := by
    simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2 =
      intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega] using hdefect
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := double_defect_m1_nt_clean_bridge hg hcf ht hnm1 ht0 hD hdeg1
    (hdeg_clean 2 le_rfl (by omega)) htri hcov hP hinv.h2 r1 sM hr
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) (by omega) (by omega)) hdef'
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hoG0 hpG0 hqG0 hPG0 => by
      obtain ⟨H, hIH, hoH, hWxH, htH, hsH, hrH, hPH⟩ :=
        mergedTCore_fixpoint_run hg ht hnm1 T hcert.hT τ
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)
          (by rw [hcert.hU0]; exact hI0) (by simpa only [blockOf_succ] using hoG0)
          (htG0.trans hcert.htP0.symm) (hsG0.trans hcert.hsP0.symm) (hrG0.trans hcert.hrC0.symm)
          (SoundPool10.of_poolLeBool (hinit_dom qe hqe) hPG0) (by omega)
          (fun k hk => hdeg_clean (2 + k + 1) (by omega) (by omega))
          (fun k hk => htri (2 + k) (by omega) (by omega)) hcert.hlink hcert.hdata hcert.htown hcert.hedge
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 3 by omega] at hIH
      exact ⟨H, hIH, by simpa only [blockOf_succ] using hoH,
        hWxH _ (Finset.mem_insert_self _ _) hpG0,
        hWxH _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hqG0,
        hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq,
        hsM H hIH htH hsH hrH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **Triangular-Start Double-Defect `M1`-Entry Execution into `WinInv3`.** -/
theorem double_defect_m1_tri_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (hdeg_clean : ∀ k, 2 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)
      (ProtectedWx C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) r1 T τ)
    (hinit_dom : ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
      (poolInitRunFromFrontier true false r1.isSome qe
        (poolStepPlain13 1 true false false (poolCloseM1NonTri P))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 t) - 5
      MergedTCore C (cycShift (numIntervals_pos C) r0 t) (m + 2) m (ProtectedWx C nodeGeom r0 rule t m) ∅ H →
      H.tPrev = τ.tP L → H.sPrev = τ.sP L → H.rCur = τ.rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  have hdef' : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2) := by
    simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 2 =
      intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega] using hdefect
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := double_defect_m1_tri_clean_bridge hg hcf ht hnm1 ht0 hD hdeg1
    (hdeg_clean 2 le_rfl (by omega)) htri hcov hP hinv.h2 r1 sM hr
    (m := intLen C (cycShift (numIntervals_pos C) r0 t) - 3) (by omega)
    (hdeg_clean (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) (by omega) (by omega)) hdef'
    (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)))
    M_ge_2 has_R has_L (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)).isSome st3
    (fun qe G0 hqe hrG0 htG0 hsG0 _ hI0 hoG0 hpG0 hqG0 hPG0 => by
      obtain ⟨H, hIH, hoH, hWxH, htH, hsH, hrH, hPH⟩ :=
        mergedTCore_fixpoint_run hg ht hnm1 T hcert.hT τ
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)
          (by rw [hcert.hU0]; exact hI0) (by simpa only [blockOf_succ] using hoG0)
          (htG0.trans hcert.htP0.symm) (hsG0.trans hcert.hsP0.symm) (hrG0.trans hcert.hrC0.symm)
          (SoundPool10.of_poolLeBool (hinit_dom qe hqe) hPG0) (by omega)
          (fun k hk => hdeg_clean (2 + k + 1) (by omega) (by omega))
          (fun k hk => htri (2 + k) (by omega) (by omega)) hcert.hlink hcert.hdata hcert.htown hcert.hedge
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 5) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 3 by omega] at hIH
      exact ⟨H, hIH, by simpa only [blockOf_succ] using hoH,
        hWxH _ (Finset.mem_insert_self _ _) hpG0,
        hWxH _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hqG0,
        hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq,
        hsM H hIH htH hsH hrH⟩)
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-! ### Section 5c: Clean `S3_hi` / Chord Case-A & Case-B Split Bridges (`ch2A`, `ch2B`) -/

/-- **Case-A / Case-B `S3_hi` Split Execution (`JuncFrontier` → `WinInv3`, `std` exit).** -/
theorem clean_s3_split_exec_junc_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp) (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {capA : ℕ} (hcapA : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ capA)
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (T_A : FixPoolTable) (hTA : T_A.closedOK = true) (ctrlA : FrozenState → ℕ)
    (allowedFirstA : V10ColState → Prop) (hTA_cov : FrozenReachableTableCovers T_A ctrlA capA allowedFirstA)
    (hfirstA : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      allowedFirstA (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hleave : em_out ≠ 1 → leave_s = false)
    (hshared_out : em_out = 1 → t + 1 < rule.nodes.length →
      ∀ u, (if leave_s then
        (if v10ColState C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) = .st1R
          then none else v10RightSlot C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2))
        else none) = some u →
        let r := cycShift (numIntervals_pos C) r0 t
        let r' := cycNext (numIntervals_pos C) r
        TriJunction C r ∧ (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C r' 0) ∧
        CleanStrip C r' ∧ 3 ≤ intLen C r' ∧ v10ColState C r' 1 = .st2)
    (hinitA_std : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
        let r := cycShift (numIntervals_pos C) r0 t
        let c1 := effectiveFirst (v10ColState C r 1)
        let c1L := effectiveLast c1
        let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
        (intLen C r = 3 → poolLeBool DP13.leBool P_out (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0
            (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13')) = true) ∧
        (4 ≤ intLen C r → poolLeBool DP10.leBool (T_A.poolAt (ctrlA (v10EffectiveState C r capA 0)))
            (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinitA_m1 : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
        let r := cycShift (numIntervals_pos C) r0 t
        let c1 := effectiveFirst (v10ColState C r 1)
        let c1L := effectiveLast c1
        let qb := if v10ColState C r 1 = .st2 then 1 else 2
        (intLen C r = 3 → poolLeBool DP13.leBool P_out (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0
            (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14)) = true) ∧
        (4 ≤ intLen C r → poolLeBool DP10.leBool (T_A.poolAt (ctrlA (v10EffectiveState C r capA 0)))
            (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexitA_ge4 : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r capA n
      let fS := frozenNormalize capA (frozenAdvance s (n + 2) (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch s (v10RawBranch C r n)))
      poolLeBool DP13.leBool P_out (poolExtractRunToFrontier true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 leave_s 0 (T_A.poolAt (ctrlA fS))) = true)
    (hCaseB : ∀ (m1 : ℕ), let r := cycShift (numIntervals_pos C) r0 t
      1 ≤ m1 → m1 + 2 ≤ intLen C r → v10ColState C r m1 = .st3 →
      (∀ j, 1 ≤ j → j < m1 → v10ColState C r j ≠ .st3) →
      (∀ k, m1 + 2 ≤ k → k + 2 ≤ intLen C r → v10ColState C r k ≠ .st3) →
      (∀ k, m1 + 3 ≤ k → k + 3 ≤ intLen C r → MergedAt C r k → v10ColState C r k = .st2 →
        v10ColState C r (k + 1) = .st2 → (mergedExternal C r k).card = 3 → False) →
      (∀ (SR : Finset (Fin (intLen C r - 1))) (rR : ℕ), 3 ≤ m1 →
        SR ⊆ win C r (m1 + 1) (intLen C r - 1 - (m1 + 1)) →
        ConcCredit C r SR ((rR : ℝ) * (300 * ddeg)) → (v10RawState C r (m1 - 3)).total + rR ≤ 1) →
      ∃ F' : Frontier M, JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
        SoundJuncPool (.std F') (.std P_out) ∧ WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F')) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧ WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  by_cases hex3 : ∃ k, 1 ≤ k ∧ k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k = .st3
  · obtain ⟨m1, -, hm1, hend1, hst1, hpre, hpost, hno2b, -, -, hdisj_ps⟩ := v10_s3_caseB_split hS hreal hex3
    exact hCaseB m1 hm1 hend1 hst1 hpre hpost hno2b hdisj_ps
  · have hno3 : ∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
        v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3 := fun k hk1 hk2 hst => hex3 ⟨k, hk1, hk2, hst⟩
    exact clean_v10_exec_junc_std_winInv3 hg hcf ht hnm1 hhasT hcov hpool hinv hnot_m1In
      hS hend hreal hcapA selected hqb T_A hTA ctrlA allowedFirstA hTA_cov (hfirstA hno3)
      P_out hem2 leave_s hleave hshared_out (hinitA_std hno3) (hinitA_m1 hno3) (hexitA_ge4 hno3)

/-- **Case-A / Case-B `S3_hi` Split Execution (`JuncFrontier` → `WinInv3`, `m1In` exit).** -/
theorem clean_s3_split_exec_junc_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp) (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {capA : ℕ} (hcapA : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ capA)
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (T_A : FixPoolTable) (hTA : T_A.closedOK = true) (ctrlA : FrozenState → ℕ)
    (allowedFirstA : V10ColState → Prop) (hTA_cov : FrozenReachableTableCovers T_A ctrlA capA allowedFirstA)
    (hfirstA : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      allowedFirstA (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (P_out : List DP13)
    (hqB_ext : let r := cycShift (numIntervals_pos C) r0 t; let m := intLen C r - 2
      v10ColState C r m ≠ .st3 →
        (unitNbs M.X (ivQ C r (m + 1)) \ {ivP C r (m + 1), ivP C r (m + 2), ivQ C r m}).card ≤ 2 ∧
        (∀ sm, (if v10ColState C r m = .st1R then none else v10RightSlot C r m) = some sm →
          dist (ivQ C r (m + 1)) sm = 1 ∨ m = 1 ∨ ¬ MergedAt C r (m - 1) ∨ dist (mergedApex C r (m - 1)) sm ≠ 1))
    (hinitA_std : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
        let r := cycShift (numIntervals_pos C) r0 t; let c1 := effectiveFirst (v10ColState C r 1)
        let c1L := effectiveLast c1; let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
        (intLen C r = 3 → poolLeBool DP13.leBool P_out (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3
            (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13')) = true) ∧
        (4 ≤ intLen C r → poolLeBool DP10.leBool (T_A.poolAt (ctrlA (v10EffectiveState C r capA 0)))
            (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinitA_m1 : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
        let r := cycShift (numIntervals_pos C) r0 t; let c1 := effectiveFirst (v10ColState C r 1)
        let c1L := effectiveLast c1; let qb := if v10ColState C r 1 = .st2 then 1 else 2
        (intLen C r = 3 → poolLeBool DP13.leBool P_out (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3
            (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14)) = true) ∧
        (4 ≤ intLen C r → poolLeBool DP10.leBool (T_A.poolAt (ctrlA (v10EffectiveState C r capA 0)))
            (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexitA_ge4 : (∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3) →
      4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t; let n := intLen C r - 4
      let s := v10EffectiveState C r capA n
      let fS := frozenNormalize capA (frozenAdvance s (n + 2) (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch s (v10RawBranch C r n)))
      poolLeBool DP13.leBool P_out (poolExtractRunToM1In true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 (T_A.poolAt (ctrlA fS))) = true)
    (hCaseB : ∀ (m1 : ℕ), let r := cycShift (numIntervals_pos C) r0 t
      1 ≤ m1 → m1 + 2 ≤ intLen C r → v10ColState C r m1 = .st3 →
      (∀ j, 1 ≤ j → j < m1 → v10ColState C r j ≠ .st3) →
      (∀ k, m1 + 2 ≤ k → k + 2 ≤ intLen C r → v10ColState C r k ≠ .st3) →
      (∀ k, m1 + 3 ≤ k → k + 3 ≤ intLen C r → MergedAt C r k → v10ColState C r k = .st2 →
        v10ColState C r (k + 1) = .st2 → (mergedExternal C r k).card = 3 → False) →
      (∀ (SR : Finset (Fin (intLen C r - 1))) (rR : ℕ), 3 ≤ m1 →
        SR ⊆ win C r (m1 + 1) (intLen C r - 1 - (m1 + 1)) →
        ConcCredit C r SR ((rR : ℝ) * (300 * ddeg)) → (v10RawState C r (m1 - 3)).total + rR ≤ 1) →
      ∃ Fmi' : M1InFrontier M, JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
        SoundJuncPool (.m1In Fmi') (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi')) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  by_cases hex3 : ∃ k, 1 ≤ k ∧ k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) k = .st3
  · obtain ⟨m1, -, hm1, hend1, hst1, hpre, hpost, hno2b, -, -, hdisj_ps⟩ := v10_s3_caseB_split hS hreal hex3
    exact hCaseB m1 hm1 hend1 hst1 hpre hpost hno2b hdisj_ps
  · have hno3 : ∀ k, 1 ≤ k → k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
        v10ColState C (cycShift (numIntervals_pos C) r0 t) k ≠ .st3 := fun k hk1 hk2 hst => hex3 ⟨k, hk1, hk2, hst⟩
    exact clean_v10_exec_junc_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hcov hpool hinv
      hnot_m1In hS hend hreal hcapA selected hqb T_A hTA ctrlA allowedFirstA hTA_cov (hfirstA hno3)
      P_out hqB_ext (hinitA_std hno3) (hinitA_m1 hno3) (hexitA_ge4 hno3)

/-! ### Section 5d: Mid-Corner `m5i` (`deg ≤ 5` Budget-Capped & `deg = 6` Hexagon, `std` & `m1In`) -/

/-- **Unified Reserved Left-Run Entry from `JuncFrontier` (`corner_left_entry_winInv3_reserved`).** -/
theorem corner_left_entry_winInv3_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp) (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : ∀ Fm, Jf = .m1 Fm → in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (R : Finset Plane)
    (hR : ∀ F1 : RunFrontier M,
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 →
      ReserveOK C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t))
        1 (cleanWx C nodeGeom r0 rule t) F1 R)
    (P0 : List DP10)
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      ∀ (has_L1 : Bool) (q1 : ℕ), (has_L1 = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
        poolLeBool DP10.leBool P0 (poolInitRunFromFrontier tL_in tL_in has_L1 q1
          (poolPrepNonM1 tL_in true (t == 0) em_in P13)) = true)
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 → ∀ q1 ≤ 3,
      poolLeBool DP10.leBool P0 (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P14) = true) :
    ∃ (has_L1 : Bool) (F1 : RunFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ F1.rCur.isSome = has_L1 ∧ F1.tPrev = none ∧ F1.sPrev = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 R F1 ∧
      SoundPool10 F1 P0 := by
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨has_L1, q1, F1, hL, hq1, hr1, ht1, hs1, hI1, hP1⟩ :=
        mergedT_init_fromFrontier hg hcf ht hnm1 hcov hpool hinv.h2 hD hdeg1 hdeg2 htri hrh R hR
      exact ⟨has_L1, F1, hL, hr1, ht1, hs1, hI1,
        SoundPool10.of_poolLeBool (hinit_std Fs P13 rfl rfl has_L1 q1 hL hq1) hP1⟩
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hcov_m1 : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm) := by
        cases tL_in with | false => exact hcov | true => exact absurd hcov.2 (by decide)
      obtain ⟨q1, F1, hq1, hr1, ht1, hs1, hI1, hP1⟩ :=
        mergedT_init_fromM1 hg hcf ht hnm1 hcov_m1 hpool hinv.h2 hD hdeg1 hdeg2 htri
          in_m1_sel st1_is_2 qb_ext (hqb Fm rfl) R hR
      exact ⟨false, F1, (fun h => nomatch h), by simp [hr1], ht1, hs1, hI1,
        SoundPool10.of_poolLeBool (hinit_m1 Fm P14 rfl rfl q1 hq1) hP1⟩

/-- **Mid-Corner `m5i` Budget-Capped Execution (`std` exit, `em_out ∈ {0, 1}` → `WinInv3`).** -/
theorem m5i_budget_exec_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10} {sLeft : Option Plane} {L4_ge_2 left_R left_L : Bool}
    (hL : ReservedCornerLeft C nodeGeom r0 rule t m {u} F P sLeft L4_ge_2 left_R left_L)
    (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN) (adjL adjR sa ra : Bool)
    (hAdjL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hAdjR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, sLeft = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, sLeft = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ mergedOpenCharged F sLeft ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (mergedOpenCharged F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdegR : ∀ k, m + 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) (cleanWx C nodeGeom r0 rule t) r1 T_R τ_R)
    (hinitR : poolLeBool DP10.leBool (T_R.poolAt (τ_R.ctrl 0))
      (poolBridgeMid5ToRun sLeft.isSome r1.isSome adjL adjR sa ra
        ((capN - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe
        (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)) = true)
    (sM : Option Plane) (leave_s : Bool) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ_R (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) H →
      ∀ sm, sM = some sm → sm ∈ H.charged ∧ sm ∉ H.proc ∧
        sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t)
          (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t)
          (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)))) sm = 1)
    {em_out : ℕ} (hem2 : em_out ≠ 2) (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (hshared : em_out = 1 → t + 1 < rule.nodes.length → leave_s = true → ∀ v, sM = some v →
      let r' := cycShift (numIntervals_pos C) r0 (t + 1)
      v10ColState C r' 1 = .st2 ∧ v = v10LeftPoint C r' 1 ∧ dist (ivQ C r' 2) v ≠ 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))).isSome st3 leave_s 0
        (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))))) = true) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std B) := by
  have hD : m + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := d.hlen
  obtain ⟨G0, hGp, hGs, hGch, hiG0, hPG0⟩ := m5_open_of_merged_reserved (hg.hT_bound t ht hnm1) d
    hL.hI.core hL.hP hL.hcleanL hL.htPrev sLeft hL.hsLeft L4_ge_2 left_R left_L hL.hsFlags hL.hrFlags
  have hoG0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G0.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hL.hI.hown
  obtain ⟨G1, hrG1, htG1, hsG1, _, hiG1, hPG1⟩ := m5_open_to_merged_budget hg hcf ht hnm1 d hiG0 hoG0
    hPG0 capN hcap adjL adjR sa ra hAdjL hAdjR (by simpa only [hGs] using hSL) (by simpa only [hGs] using hSq)
    r1 (by simpa only [hGch, hGp, mergedOpenCharged] using hr) hSR qe
    (by simpa only [hGch, mergedOpenCharged] using hqe) htri
  have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) τ_R 0 G1 :=
    ⟨by rw [hcert.hU0]; exact hiG1, htG1.trans hcert.htP0.symm, hsG1.trans hcert.hsP0.symm, hrG1.trans hcert.hrC0.symm⟩
  exact mergedT_fixpoint_exit_std_winInv3 hg hcf ht hnm1 T_R hcert.hT τ_R
    (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) hst0
    (SoundPool10.of_poolLeBool (by simpa only [hGs] using hinitR) hPG1) (by omega) rfl
    (fun k hk => hdegR (m + 1 + k + 1) (by omega) (by omega))
    (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriR else htri (m + 1 + k) (by omega) (by omega))
    hcert.hlink (fun k hk G hst => hcert.hdata k hk G hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
    hcert.htown hcert.hedge hcert.hUL sM leave_s hsM M_ge_2 has_R has_L st3 hfl.hs_eq hfl.hr_eq
    hem2 hem1 hshared P_out hexit

/-- **Mid-Corner `m5i` Budget-Capped Execution (`m1In` exit, `em_out = 2` → `WinInv3`).** -/
theorem m5i_budget_exec_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10} {sLeft : Option Plane} {L4_ge_2 left_R left_L : Bool}
    (hL : ReservedCornerLeft C nodeGeom r0 rule t m {u} F P sLeft L4_ge_2 left_R left_L)
    (capN : ℕ) (hcap : (unitNbs M.X u).card ≤ capN) (adjL adjR sa ra : Bool)
    (hAdjL : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ adjL = true)
    (hAdjR : dist u (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adjR = true)
    (hSL : (∃ s, sLeft = some s ∧ dist u s = 1) ↔ sa = true)
    (hSq : ∀ s, sLeft = some s → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) s ≠ 1)
    (r1 : Option Plane) (hr : ∀ s, r1 = some s → s ∈ mergedOpenCharged F sLeft ∧ s ∉ F.proc ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist u s = 1) ↔ ra = true)
    (qe : ℕ) (hqe : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩
      (mergedOpenCharged F sLeft \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdegR : ∀ k, m + 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) (cleanWx C nodeGeom r0 rule t) r1 T_R τ_R)
    (hinitR : poolLeBool DP10.leBool (T_R.poolAt (τ_R.ctrl 0))
      (poolBridgeMid5ToRun sLeft.isSome r1.isSome adjL adjR sa ra
        ((capN - 1) - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sa then 1 else 0) - (if ra then 1 else 0)) qe
        (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P)) = true)
    (sM : Option Plane) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ_R (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) H →
      ∀ sm, sM = some sm → sm ∈ H.charged ∧ sm ∉ H.proc)
    (hst3 : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) H → st3 = false →
      (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t)
        (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t)
        (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) + 1)) ∩ insOpt sM H.charged).card ≤ 2)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L
        (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))).isSome st3
        (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))))) = true) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  have hD : m + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := d.hlen
  obtain ⟨G0, hGp, hGs, hGch, hiG0, hPG0⟩ := m5_open_of_merged_reserved (hg.hT_bound t ht hnm1) d
    hL.hI.core hL.hP hL.hcleanL hL.htPrev sLeft hL.hsLeft L4_ge_2 left_R left_L hL.hsFlags hL.hrFlags
  have hoG0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G0.proc := by
    rw [hGp]; simpa only [blockOf_succ] using hL.hI.hown
  obtain ⟨G1, hrG1, htG1, hsG1, _, hiG1, hPG1⟩ := m5_open_to_merged_budget hg hcf ht hnm1 d hiG0 hoG0
    hPG0 capN hcap adjL adjR sa ra hAdjL hAdjR (by simpa only [hGs] using hSL) (by simpa only [hGs] using hSq)
    r1 (by simpa only [hGch, hGp, mergedOpenCharged] using hr) hSR qe
    (by simpa only [hGch, mergedOpenCharged] using hqe) htri
  have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) τ_R 0 G1 :=
    ⟨by rw [hcert.hU0]; exact hiG1, htG1.trans hcert.htP0.symm, hsG1.trans hcert.hsP0.symm, hrG1.trans hcert.hrC0.symm⟩
  exact mergedT_fixpoint_exit_m1In_winInv3 hg ht hnm1 ht1 hm1_next T_R hcert.hT τ_R
    (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) hst0
    (SoundPool10.of_poolLeBool (by simpa only [hGs] using hinitR) hPG1) (by omega) rfl
    (fun k hk => hdegR (m + 1 + k + 1) (by omega) (by omega))
    (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriR else htri (m + 1 + k) (by omega) (by omega))
    hcert.hlink (fun k hk G hst => hcert.hdata k hk G hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
    hcert.htown hcert.hedge hcert.hUL sM hsM M_ge_2 has_R has_L st3 hfl.hs_eq hfl.hr_eq hst3 P_out hexit

/-- **Mid-Corner `m5i` Hexagon Execution (`deg(u) = 6`, `std` exit, `em_out ∈ {0, 1}` → `WinInv3`).** -/
theorem m5i_hex_exec_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10} {L4_ge_2 left_R left_L : Bool}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hcleanR : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hdeg6 : (unitNbs M.X u).card = 6)
    (hsFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdegR : ∀ k, m + 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : Plane → MergedTTraj)
    (hcert : ∀ rR, SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) (cleanWx C nodeGeom r0 rule t) (some rR) T_R (τ_R rR))
    (hinitR : ∀ rR, poolLeBool DP10.leBool (T_R.poolAt ((τ_R rR).ctrl 0))
      (poolBridgeMid5ToRun true true true true true true 1 2
        (poolExtractRunToOpen6 L4_ge_2 left_R true left_L F.tPrev.isSome P)) = true)
    (sM : Option Plane) (leave_s : Bool) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : ∀ rR, SubstripExitFlags (τ_R rR) (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) M_ge_2 has_R has_L)
    (hsM : ∀ rR, ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) (τ_R rR)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) H →
      ∀ sm, sM = some sm → sm ∈ H.charged ∧ sm ∉ H.proc ∧
        sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t)
          (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t)
          (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)))) sm = 1)
    {em_out : ℕ} (hem2 : em_out ≠ 2) (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (hshared : em_out = 1 → t + 1 < rule.nodes.length → leave_s = true → ∀ v, sM = some v →
      let r' := cycShift (numIntervals_pos C) r0 (t + 1)
      v10ColState C r' 1 = .st2 ∧ v = v10LeftPoint C r' 1 ∧ dist (ivQ C r' 2) v ≠ 1)
    (P_out : List DP13)
    (hexit : ∀ rR, poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        ((τ_R rR).tP (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))).isSome st3 leave_s 0
        (T_R.poolAt ((τ_R rR).ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))))) = true) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std B) := by
  have hD : m + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := d.hlen
  obtain ⟨rR, G1, hrG1, htG1, hsG1, _, hiG1, hPG1⟩ := m5_hex_open_to_merged hg hcf ht hnm1 d hI hP
    hcleanL hcleanR htPrev hdeg6 L4_ge_2 left_R left_L hsFlags hrFlags htri
  have hct := hcert rR
  have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) (τ_R rR) 0 G1 :=
    ⟨by rw [hct.hU0]; exact hiG1, htG1.trans hct.htP0.symm, hsG1.trans hct.hsP0.symm, hrG1.trans hct.hrC0.symm⟩
  exact mergedT_fixpoint_exit_std_winInv3 hg hcf ht hnm1 T_R hct.hT (τ_R rR)
    (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) hst0
    (SoundPool10.of_poolLeBool (hinitR rR) hPG1) (by omega) rfl
    (fun k hk => hdegR (m + 1 + k + 1) (by omega) (by omega))
    (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriR else htri (m + 1 + k) (by omega) (by omega))
    hct.hlink (fun k hk G hst => hct.hdata k hk G hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
    hct.htown hct.hedge hct.hUL sM leave_s (hsM rR) M_ge_2 has_R has_L st3 (hfl rR).hs_eq (hfl rR).hr_eq
    hem2 hem1 hshared P_out (hexit rR)

/-- **Mid-Corner `m5i` Hexagon Execution (`deg(u) = 6`, `m1In` exit, `em_out = 2` → `WinInv3`).** -/
theorem m5i_hex_exec_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {m : ℕ} {u : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) m u)
    {F : RunFrontier M} {P : List DP10} {L4_ge_2 left_R left_L : Bool}
    (hI : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m {u} F)
    (hP : SoundPool10 F P)
    (hcleanL : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hcleanR : CleanAt C (cycShift (numIntervals_pos C) r0 t) (m + 1))
    (htPrev : ∀ x, F.tPrev = some x → 2 ≤ m ∧
      OuterV10Geom.MergedAt C (cycShift (numIntervals_pos C) r0 t) (m - 1) ∧
      x = mergedApex C (cycShift (numIntervals_pos C) r0 t) (m - 1))
    (hdeg6 : (unitNbs M.X u).card = 6)
    (hsFlags : F.sPrev.isSome = (L4_ge_2 && left_R && !F.tPrev.isSome))
    (hrFlags : F.rCur.isSome = (left_L && !F.tPrev.isSome))
    (htri : ∀ j, m + 2 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdegR : ∀ k, m + 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : Plane → MergedTTraj)
    (hcert : ∀ rR, SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) (cleanWx C nodeGeom r0 rule t) (some rR) T_R (τ_R rR))
    (hinitR : ∀ rR, poolLeBool DP10.leBool (T_R.poolAt ((τ_R rR).ctrl 0))
      (poolBridgeMid5ToRun true true true true true true 1 2
        (poolExtractRunToOpen6 L4_ge_2 left_R true left_L F.tPrev.isSome P)) = true)
    (sM : Option Plane) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : ∀ rR, SubstripExitFlags (τ_R rR) (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) M_ge_2 has_R has_L)
    (hsM : ∀ rR, ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) (τ_R rR)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) H →
      ∀ sm, sM = some sm → sm ∈ H.charged ∧ sm ∉ H.proc)
    (hst3 : ∀ rR, ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) (τ_R rR)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) H → st3 = false →
      (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t)
        (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t)
        (m + 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) + 1)) ∩ insOpt sM H.charged).card ≤ 2)
    (P_out : List DP13)
    (hexit : ∀ rR, poolLeBool DP13.leBool P_out
      (poolExtractRunToM1In M_ge_2 has_R sM.isSome has_L
        ((τ_R rR).tP (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))).isSome st3
        (T_R.poolAt ((τ_R rR).ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3))))) = true) :
    ∃ B : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In B) ∧
      SoundJuncPool (.m1In B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In B) := by
  have hD : m + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := d.hlen
  obtain ⟨rR, G1, hrG1, htG1, hsG1, _, hiG1, hPG1⟩ := m5_hex_open_to_merged hg hcf ht hnm1 d hI hP
    hcleanL hcleanR htPrev hdeg6 L4_ge_2 left_R left_L hsFlags hrFlags htri
  have hct := hcert rR
  have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 1) (τ_R rR) 0 G1 :=
    ⟨by rw [hct.hU0]; exact hiG1, htG1.trans hct.htP0.symm, hsG1.trans hct.hsP0.symm, hrG1.trans hct.hrC0.symm⟩
  exact mergedT_fixpoint_exit_m1In_winInv3 hg ht hnm1 ht1 hm1_next T_R hct.hT (τ_R rR)
    (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 3)) hst0
    (SoundPool10.of_poolLeBool (hinitR rR) hPG1) (by omega) rfl
    (fun k hk => hdegR (m + 1 + k + 1) (by omega) (by omega))
    (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriR else htri (m + 1 + k) (by omega) (by omega))
    hct.hlink (fun k hk G hst => hct.hdata k hk G hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
    hct.htown hct.hedge hct.hUL sM (hsM rR) M_ge_2 has_R has_L st3 (hfl rR).hs_eq (hfl rR).hr_eq
    (hst3 rR) P_out (hexit rR)

/-! ### Section 5e: Mid-Corner `mnti` (`L = 0`/`L ≥ 1` × `R = 0`/`R ≥ 1` & Mode Dispatch) -/

/-- **Mid-Corner `mnti` (`L = 0, R = 0`, `.std` entry → `WinInv3`).** -/
theorem mnti_L0_std_R0_exec_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true) (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fs : Frontier M} {P : List DP13} {tL_in t0_cur : Bool} {em_in : ℕ}
    (ht0_eq : t0_cur = (nodeGeom (rule.nodes[t]'ht)).t0)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (aqL aw aqR lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR
      (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
      (poolBridgeMidNtStepA true false aqL false
        (if lowA then min (2 - (if false then 1 else 0)) (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
         else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
        (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in t0_cur (t == 0) em_in P)))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨F0, -, -, -, -, -, -, hq0, -, hP0, hpre0⟩ := winInv3_prep_nonM1_std hg hcf ht hnm1 ht0_eq rfl hcov hP hinv
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := mnti_L0_std_R0_bridge hg hcf ht hnm1 htL hD d hpre0 hP0 aqL aw aqR lowA lowB hL hW hR hlowA hlowB
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa only [hq0] using hexit) hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **Mid-Corner `mnti` (`L = 0, R = 0`, `.m1` entry → `WinInv3`).** -/
theorem mnti_L0_m1_R0_exec_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true) (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm)) (hP : SoundPoolM1Out Fm P)
    (aqL aw aqR lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR
      (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
      (poolBridgeMidNtStepA true false aqL false
        (if lowA then min (2 - (if false then 1 else 0)) (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
         else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
        (poolM1OutToOpen6L0 P))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := mnti_L0_m1_R0_bridge hg hcf ht hnm1 htL hD d hcov hinv.h2 hP aqL aw aqR lowA lowB hL hW hR hlowA hlowB
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **Mid-Corner `mnti` (`L = 0, R ≥ 1`, `.std` entry → `WinInv3`).** -/
theorem mnti_L0_std_merged_exec_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fs : Frontier M} {P : List DP13} {tL_in t0_cur : Bool} {em_in : ℕ}
    (ht0_eq : t0_cur = (nodeGeom (rule.nodes[t]'ht)).t0)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (aqL aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ F : Open6Frontier M true, F.proc = Fs.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in t0_cur (t == 0) em_in P)) →
      ∀ s, r1 = some s → s ∈ mntiPhaseACharged F ∧
        s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) 1) (insert wA F.proc) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (qe : ℕ) (hqe : ∀ F : Open6Frontier M true, F.proc = Fs.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in t0_cur (t == 0) em_in P)) →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) ∩ (mntiPhaseACharged F \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdegR : ∀ k, 3 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) (cleanWx C nodeGeom r0 rule t) r1 T_R τ_R)
    (hinitR : poolLeBool DP10.leBool (T_R.poolAt (τ_R.ctrl 0))
      (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0)) (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA true false aqL false
          (if lowA then min (2 - (if false then 1 else 0)) (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
          (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in t0_cur (t == 0) em_in P)))) = true)
    (sM : Option Plane) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ_R (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
        v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)) v = 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3 false 0
        (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))) = true) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨F0, hp0, -, -, -, -, -, hq0, -, hP0, hpre0⟩ := winInv3_prep_nonM1_std hg hcf ht hnm1 ht0_eq rfl hcov hP hinv
  obtain ⟨B, hBcov, hBP, hBinv2⟩ := mnti_L0_std_merged_bridge hg hcf ht hnm1 (by omega) d hpre0 hP0
    aqL aw aqR ra lowA lowB hL hW hR r1
    (fun F hFp hFs hiF hPF => hr F (hFp.trans hp0) hFs hiF (by simpa only [hq0] using hPF))
    hSR hlowA hlowB qe
    (fun F hFp hFs hiF hPF => hqe F (hFp.trans hp0) hFs hiF (by simpa only [hq0] using hPF))
    htri (ell := intLen C (cycShift (numIntervals_pos C) r0 t) - 2) (by omega)
    (hdegR (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 1) (by omega) (by omega))
    (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))
    sM M_ge_2 has_R has_L (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3
    (fun G0 hrG0 htG0 hsG0 _ hI0 hPG0 => by
      have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ_R 0 G0 :=
        ⟨by rw [hcert.hU0]; exact hI0, htG0.trans hcert.htP0.symm, hsG0.trans hcert.hsP0.symm, hrG0.trans hcert.hrC0.symm⟩
      obtain ⟨H, hstH, hPH⟩ := mergedT_fixpoint_run hg ht hnm1 T_R hcert.hT τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) hst0
        (SoundPool10.of_poolLeBool (by simpa only [hq0] using hinitR) hPG0) (by omega)
        (fun k hk => hdegR (2 + k + 1) (by omega) (by omega))
        (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriB else htri (2 + k) (by omega) (by omega))
        hcert.hlink (fun k hk F' hst => hcert.hdata k hk F' hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
        hcert.htown hcert.hedge
      have hsMH := hsM H hstH
      obtain ⟨hIH, htH, hsH, hrH⟩ := hstH
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 2 by omega] at hIH
      exact ⟨H, hIH, hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq, hsMH⟩)
  exact ⟨B, hBcov, SoundPool13.of_poolLeBool hexit hBP, winInv3_of_winInv2_em_ne1 (by decide) hBinv2⟩

/-- **Mid-Corner `mnti` (`L = 0, R ≥ 1`, `.m1` entry → `WinInv3`).** -/
theorem mnti_L0_m1_merged_exec_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm)) (hP : SoundPoolM1Out Fm P)
    (aqL aw aqR ra lowA lowB : Bool)
    (hL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 ↔ aqL = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) = 1 ↔ aqR = true)
    (r1 : Option Plane)
    (hr : ∀ F : Open6Frontier M true, F.proc = Fm.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolM1OutToOpen6L0 P) → ∀ s, r1 = some s → s ∈ mntiPhaseACharged F ∧
        s ∉ insert (ivP C (cycShift (numIntervals_pos C) r0 t) 1) (insert wA F.proc) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) s ≠ 1)
    (hSR : (∃ s, r1 = some s ∧ dist wB s = 1) ↔ ra = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) 0 wA wB).card ≤ 2)
    (qe : ℕ) (hqe : ∀ F : Open6Frontier M true, F.proc = Fm.proc → F.sM = none →
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) F →
      SoundPool6 F (poolM1OutToOpen6L0 P) →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) ∩ (mntiPhaseACharged F \ insOpt r1 ∅)).card ≤ qe)
    (htri : ∀ j, 3 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdegR : ∀ k, 3 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) (cleanWx C nodeGeom r0 rule t) r1 T_R τ_R)
    (hinitR : poolLeBool DP10.leBool (T_R.poolAt (τ_R.ctrl 0))
      (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0)) (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA true false aqL false
          (if lowA then min (2 - (if false then 1 else 0)) (4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if false then 1 else 0) - (if aw then 1 else 0))
          (poolM1OutToOpen6L0 P))) = true)
    (sM : Option Plane) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ_R (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
        v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)) v = 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3 false 0
        (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))) = true) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨B, hBcov, hBP, hBinv2⟩ := mnti_L0_m1_merged_bridge hg hcf ht hnm1 (by omega) d hcov hinv.h2 hP
    aqL aw aqR ra lowA lowB hL hW hR r1 hr hSR hlowA hlowB qe hqe htri
    (ell := intLen C (cycShift (numIntervals_pos C) r0 t) - 2) (by omega)
    (hdegR (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 1) (by omega) (by omega))
    (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)))
    sM M_ge_2 has_R has_L (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)).isSome st3
    (fun G0 hrG0 htG0 hsG0 _ hI0 hPG0 => by
      have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 τ_R 0 G0 :=
        ⟨by rw [hcert.hU0]; exact hI0, htG0.trans hcert.htP0.symm, hsG0.trans hcert.hsP0.symm, hrG0.trans hcert.hrC0.symm⟩
      obtain ⟨H, hstH, hPH⟩ := mergedT_fixpoint_run hg ht hnm1 T_R hcert.hT τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) hst0
        (SoundPool10.of_poolLeBool hinitR hPG0) (by omega)
        (fun k hk => hdegR (2 + k + 1) (by omega) (by omega))
        (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriB else htri (2 + k) (by omega) (by omega))
        hcert.hlink (fun k hk F' hst => hcert.hdata k hk F' hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
        hcert.htown hcert.hedge
      have hsMH := hsM H hstH
      obtain ⟨hIH, htH, hsH, hrH⟩ := hstH
      rw [hcert.hUL, show 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 4) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 2 by omega] at hIH
      exact ⟨H, hIH, hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq, hsMH⟩)
  exact ⟨B, hBcov, SoundPool13.of_poolLeBool hexit hBP, winInv3_of_winInv2_em_ne1 (by decide) hBinv2⟩

/-- **Mid-Corner `mnti` (`L ≥ 1, R = 0` from Reserved `MergedTRunInv` → `WinInv3`).** -/
theorem mnti_open_R0_exec_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {m : ℕ} (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = m + 3) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {F : RunFrontier M} {P : List DP10} {sLeft : Option Plane} {L4_ge_2 left_R left_L : Bool}
    (hL : ReservedCornerLeft C nodeGeom r0 rule t m {wA, wB} F P sLeft L4_ge_2 left_R left_L)
    (aqL sa aw aqR lowA lowB : Bool)
    (hAdjL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
    (hS : (∃ s, sLeft = some s ∧ dist wA s = 1) ↔ sa = true)
    (hW : dist wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (hlowA : lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (hlowB : lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR
      (if lowB then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
      (poolBridgeMidNtStepA false sLeft.isSome aqL sa
        (if lowA then min (2 - (if sa then 1 else 0)) (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
         else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
        (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := mnti_open_R0_bridge_reserved hg hcf ht hnm1 htL hD d hL.hI hL.hP
    hL.hcleanL hL.htPrev sLeft hL.hsLeft L4_ge_2 left_R left_L hL.hsFlags hL.hrFlags
    aqL sa aw aqR lowA lowB hAdjL hS hW hR hlowA hlowB
  exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩

/-- **Mid-Corner `mnti` (`L ≥ 1, R ≥ 1` from Reserved `MergedTRunInv` → `WinInv3`).** -/
theorem mnti_merged_exec_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hD : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB)
    {F : RunFrontier M} {P : List DP10} {sLeft : Option Plane} {L4_ge_2 left_R left_L : Bool}
    (hL : ReservedCornerLeft C nodeGeom r0 rule t m {wA, wB} F P sLeft L4_ge_2 left_R left_L)
    (aqL sa aw aqR ra lowA lowB : Bool)
    (hAdjL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true)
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
    (hdegR : ∀ k, m + 3 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (T_R : FixPoolTable) (τ_R : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4)) (cleanWx C nodeGeom r0 rule t) r1 T_R τ_R)
    (hinitR : poolLeBool DP10.leBool (T_R.poolAt (τ_R.ctrl 0))
      (poolBridgeMidNtToRun r1.isSome aw aqR ra
        (if lowB then min (2 - (if ra then 1 else 0)) (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qe
        (poolBridgeMidNtStepA false sLeft.isSome aqL sa
          (if lowA then min (2 - (if sa then 1 else 0)) (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
           else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
          (poolExtractRunToOpen6 L4_ge_2 left_R sLeft.isSome left_L F.tPrev.isSome P))) = true)
    (sM : Option Plane) (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ_R (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4)) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2) τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4)) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
        v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)) v = 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4))).isSome st3 false 0
        (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4))))) = true) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨B, hBcov, hBP, hBinv2⟩ := mnti_corner_bridge_mergedT_reserved hg hcf ht hnm1 hD d hL.hI hL.hP
    hL.hcleanL hL.htPrev sLeft hL.hsLeft L4_ge_2 left_R left_L hL.hsFlags hL.hrFlags
    aqL sa aw aqR ra lowA lowB hAdjL hSL hW hR r1 hr hSR hlowA hlowB qe hqe htri
    (ell := intLen C (cycShift (numIntervals_pos C) r0 t) - 2) (by omega)
    (hdegR (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 1) (by omega) (by omega))
    (T_R.poolAt (τ_R.ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4))))
    sM M_ge_2 has_R has_L (τ_R.tP (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4))).isSome st3
    (fun G0 hrG0 htG0 hsG0 _ hI0 hPG0 => by
      have hst0 : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (m + 2) τ_R 0 G0 :=
        ⟨by rw [hcert.hU0]; exact hI0, htG0.trans hcert.htP0.symm, hsG0.trans hcert.hsP0.symm, hrG0.trans hcert.hrC0.symm⟩
      obtain ⟨H, hstH, hPH⟩ := mergedT_fixpoint_run hg ht hnm1 T_R hcert.hT τ_R
        (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4)) hst0
        (SoundPool10.of_poolLeBool hinitR hPG0) (by omega)
        (fun k hk => hdegR (m + 2 + k + 1) (by omega) (by omega))
        (fun k hk => if hk0 : k = 0 then by simpa [hk0] using d.htriB else htri (m + 2 + k) (by omega) (by omega))
        hcert.hlink (fun k hk F' hst => hcert.hdata k hk F' hst.1.core hst.2.1 hst.2.2.1 hst.2.2.2)
        hcert.htown hcert.hedge
      have hsMH := hsM H hstH
      obtain ⟨hIH, htH, hsH, hrH⟩ := hstH
      rw [hcert.hUL, show m + 2 + (intLen C (cycShift (numIntervals_pos C) r0 t) - (m + 4)) =
        intLen C (cycShift (numIntervals_pos C) r0 t) - 2 by omega] at hIH
      exact ⟨H, hIH, hPH, by rw [htH], by rw [hsH]; exact hfl.hs_eq, by rw [hrH]; exact hfl.hr_eq, hsMH⟩)
  exact ⟨B, hBcov, SoundPool13.of_poolLeBool hexit hBP, winInv3_of_winInv2_em_ne1 (by decide) hBinv2⟩

/-- **Certified `mnti` Mode Dispatch (`mnti_mode_dispatch_winInv3`).** -/
theorem mnti_mode_dispatch_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec} {t : ℕ} {P_out : List DP13}
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t) .mnti)
    (hlow : ∀ (m : ℕ) (wA wB : Plane) (lowA lowB : Bool),
      MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB →
      V9Cert C (cycShift (numIntervals_pos C) r0 t) 0 .none .none 0 0 ∅ ∅ → lowA ≠ lowB →
      (lowA = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2) →
      (lowB = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m wA wB).card ≤ 2) →
      ∃ B : Frontier M, JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
        SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std B))
    (h33 : ∀ (m : ℕ) (wA wB : Plane),
      MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB →
      IsOnly33 C (cycShift (numIntervals_pos C) r0 t) m wA wB →
      V9Cert C (cycShift (numIntervals_pos C) r0 t) (-259) .none .none 0 0 ∅ ∅ →
      (∀ aqL aqR aw : Bool,
        (dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) m) = 1 ↔ aqL = true) →
        (dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true) →
        (dist wA wB = 1 ↔ aw = true) →
        (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ (1 : ℕ) ∧
        (if aqR then 1 else 0) + (if aw then 1 else 0) ≤ (1 : ℕ)) →
      ∃ B : Frontier M, JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
        SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std B)) :
    ∃ B : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std B) ∧
      SoundJuncPool (.std B) (.std P_out) ∧ WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std B) := by
  obtain ⟨m, wA, wB, d, hzero, hmode⟩ := mnti_v9_mode_dispatch hfam
  rcases hmode with ⟨lowA, lowB, hne, hlA, hlB⟩ | ⟨honly, hhi, hflg⟩
  · exact hlow m wA wB lowA lowB d hzero hne hlA hlB
  · exact h33 m wA wB d honly hhi hflg

/-! ## Section 6: Single-Interval Tail Refutation Bridges & Axiom Audit -/

/-- **Generic Single-Node Tail Refutation Combinator (`winInv3_single_refute`):**
Combines `winInv3_init`, any single-interval `WinInv3` transition (clean or corner-composed), and
`winInv3_close` on a 1-node rule (`rule.nodes.length = 1`) with `closeJuncPoolNonNeg = true` to
derive `False`. -/
theorem winInv3_single_refute {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    {P_end : JuncPool} {tL_end : Bool} {em_out : ℕ}
    (hclose : closeJuncPoolNonNeg P_end tL_end rule.ra = true)
    (hstep : let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∀ Fs : Frontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) init.2 (.std Fs) →
        SoundPool13 Fs init.1 → WinInv3 C nodeGeom r0 rule 0 0 (.std Fs) →
        ∃ F1 : JuncFrontier M,
          JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 1)) tL_end F1 ∧
          SoundJuncPool F1 P_end ∧ WinInv3 C nodeGeom r0 rule em_out 1 F1) :
    False := by
  obtain ⟨F0, hcov0, hP0, hinv0⟩ := winInv3_init hg hcf hnodeT0 hla_deg
  cases F0 with
  | m1 _ => exact False.elim hP0
  | m1In Fmi => exact absurd (hinv0.h2.hm1In_iff.mpr ⟨Fmi, rfl⟩) (by decide)
  | std Fs =>
    obtain ⟨F1, hcov1, hP1, hinv1⟩ := hstep Fs hcov0 hP0 hinv0
    exact winInv3_close hg hcf (by rwa [hlen1]) hclose (by rwa [hlen1]) hP1 (by rwa [hlen1])

/-- **Standalone `ra = 0` Single-Interval Refutation (`corner_refute_single_none`):**
Immediately derives `False` from any certified `.std` exit `(JuncCov, SoundJuncPool)` whose pool
closes non-negatively at `ra = 0` (`OuterRunFix.outer_runFix_refute_none`). -/
theorem corner_refute_single_none {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F_end : Frontier M} {tL : Bool} {P_out : List DP13}
    (hcov : JuncCov C (deg3Idx C rEnd) tL (.std F_end))
    (hP : SoundJuncPool (.std F_end) (.std P_out))
    (hclose : closeJuncPoolNonNeg (.std P_out) tL 0 = true) :
    False :=
  outer_runFix_refute_none C rEnd hcov hP hclose

/-- **Single-Interval Clean-Strip Tail Refutation (`clean_v10_refute_single_junc`):**
Refutes any 1-node clean-strip rule (`intLen = 3` or `intLen ≥ 4` via a zero-cutoff `FixPoolTable`)
whose certified exit pool `P_out` passes `closeJuncPoolNonNeg (.std P_out) true rule.ra = true`. -/
theorem clean_v10_refute_single_junc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 0))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 0) ≤ 3)
    {cap : ℕ} (hcap : hReal C (cycShift (numIntervals_pos C) r0 0) ≤ cap)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    (allowedFirst : V10ColState → Prop) (hTcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 0) 1)))
    (P_out : List DP13) (hclose : closeJuncPoolNonNeg (.std P_out) true rule.ra = true)
    (hinit : let r := cycShift (numIntervals_pos C) r0 0
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      let c1 := effectiveFirst (v10ColState C r 1); let c1L := effectiveLast c1
      let P13' := poolPrepNonM1 init.2 true true 0 init.1
      (intLen C r = 3 → poolLeBool DP13.leBool P_out (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 false 0
          (poolInitRunFromFrontier init.2 init.2 c1L.hasL c1L.qExt P13')) = true) ∧
      (4 ≤ intLen C r → poolLeBool DP10.leBool (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))
          (poolInitRunFromFrontier init.2 init.2 c1.hasL c1.qExt P13') = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) →
      let r := cycShift (numIntervals_pos C) r0 0; let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch s (v10RawBranch C r n)))
      poolLeBool DP13.leBool P_out (poolExtractRunToFrontier true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 false 0 (T.poolAt (ctrlOf fS))) = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨F1, hcov1, hP1, hinv1⟩ := clean_v10_exec_junc_std_winInv3 hg hcf (t := 0) (by omega)
      hnm1 hhasT (Jp := .std (initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))).1)
      hcov0 hP0 hinv0 (fun _ h => nomatch h) hS hend hreal hcap false (fun _ h => nomatch h)
      T hT ctrlOf allowedFirst hTcov hfirst P_out (em_out := 0) (by decide) false (fun _ => rfl)
      (fun h => absurd h (by decide))
      (fun _ _ h1 h2 => by cases h1; cases h2; exact hinit)
      (fun _ _ h => nomatch h) hexit_ge4
    exact ⟨.std F1, hcov1, hP1, hinv1⟩

/-- **Single-Interval `A5`/`Ant` Tail Refutation (`a5_ant_refute_single`).** -/
theorem a5_ant_refute_single {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[0]'(by omega))).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 0) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) k))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 0) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 0) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule 0 (intLen C (cycShift (numIntervals_pos C) r0 0)) 2
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 4) (cleanWx C nodeGeom r0 rule 0) r1 T τ)
    (hinit_dom : let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
        (poolInitRunFromFrontier et0 false r1.isSome qe
          (poolStepPlain13 1 et0 init.2 (init.2 && et0) (poolPrepNonM1 init.2 et0 true 0 init.1))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 0) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      MergedTStage C nodeGeom r0 rule 0 (intLen C (cycShift (numIntervals_pos C) r0 0)) 2 τ
        (intLen C (cycShift (numIntervals_pos C) r0 0) - 4) H →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
        v ≠ ivP C (cycShift (numIntervals_pos C) r0 0) (intLen C (cycShift (numIntervals_pos C) r0 0) - 2 + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 0) (intLen C (cycShift (numIntervals_pos C) r0 0) - 2)) v = 1)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
        (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 0) - 4)).isSome st3 false 0
        (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 0) - 4)))) = true)
    (hclose : closeJuncPoolNonNeg (.std P_out) true rule.ra = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨G, hGcov, hGP, hGinv⟩ := a5_ant_std_winInv3 hg hcf (t := 0) (by omega) hnm1 et0 ht0 hD hdeg1
      hdeg_clean htri hcov0 hP0 hinv0 (Or.inr rfl) r1 sM hr T τ hcert hinit_dom M_ge_2 has_R has_L st3 hfl hsM P_out hexit
    exact ⟨.std G, hGcov, hGP, hGinv⟩

/-- **Single-Interval `m5e`/`mnte` Tail Refutation (`end_defect_refute_single`).** -/
theorem end_defect_refute_single {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hdeg_clean : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) k)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 0) (intLen C (cycShift (numIntervals_pos C) r0 0) - 1))
    (sM : Option Plane) (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule 0 (intLen C (cycShift (numIntervals_pos C) r0 0) - 3 + 2) 1
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 4)
      (ProtectedWx C nodeGeom r0 rule 0 (intLen C (cycShift (numIntervals_pos C) r0 0) - 3)) none T τ)
    (hinit_dom : let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
        (poolInitRunFromFrontier init.2 init.2 false qe
          (poolPrepNonM1 init.2 (nodeGeom (rule.nodes[0]'(by omega))).t0 true 0 init.1)) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 0) - 4) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 0) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 0) - 4
      MergedTCore C (cycShift (numIntervals_pos C) r0 0) (m + 2) m (ProtectedWx C nodeGeom r0 rule 0 m) ∅ H →
      H.tPrev = τ.tP L → H.sPrev = τ.sP L → H.rCur = τ.rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[0]'(by omega))).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 0) - 4)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 0) - 4))))) = true)
    (hclose : closeJuncPoolNonNeg (.std P_out) (nodeGeom (rule.nodes[0]'(by omega))).tL rule.ra = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    have hnone : ∀ r1 : Option Plane, (r1.isSome = true → 0 = 1 ∧ 0 ≠ 0) → r1 = none := by
      intro r1 hr1; cases r1 with | none => rfl | some _ => exact False.elim ((hr1 rfl).2 rfl)
    obtain ⟨G, hGcov, hGP, hGinv⟩ := end_defect_std_winInv3 hg hcf (t := 0) (by omega) hnm1 hD hdeg_clean
      htri hdefect rfl hcov0 hP0 hinv0 sM T (fun _ => τ)
      (fun r1 hr1 => by rw [hnone r1 hr1]; exact hcert)
      (fun r1 hr1 qe hqe => by rw [hnone r1 hr1]; exact hinit_dom qe hqe)
      M_ge_2 has_R has_L st3 (fun _ _ => hfl) (fun _ _ => hsM) P_out (fun _ _ => hexit)
    exact ⟨.std G, hGcov, hGP, hGinv⟩

/-- **Single-Interval Double-Defect (`E5`/`Ent`) Tail Refutation (`double_defect_refute_single`).** -/
theorem double_defect_refute_single {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[0]'(by omega))).t0 = et0)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 0) (intLen C (cycShift (numIntervals_pos C) r0 0) - 1))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 0) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 0) 3) v ≠ 1)
    (T : FixPoolTable) (τ : MergedTTraj)
    (hcert : SubstripTrajCert C nodeGeom r0 rule 0 (intLen C (cycShift (numIntervals_pos C) r0 0) - 3 + 2) 2
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 5)
      (ProtectedWx C nodeGeom r0 rule 0 (intLen C (cycShift (numIntervals_pos C) r0 0) - 3)) r1 T τ)
    (hinit_dom : let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∀ qe ≤ 3, poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
        (poolInitRunFromFrontier et0 false r1.isSome qe
          (poolStepPlain13 1 et0 init.2 (init.2 && et0) (poolPrepNonM1 init.2 et0 true 0 init.1))) = true)
    (M_ge_2 has_R has_L st3 : Bool)
    (hfl : SubstripExitFlags τ (intLen C (cycShift (numIntervals_pos C) r0 0) - 5) M_ge_2 has_R has_L)
    (hsM : ∀ H : RunFrontier M,
      let m := intLen C (cycShift (numIntervals_pos C) r0 0) - 3
      let L := intLen C (cycShift (numIntervals_pos C) r0 0) - 5
      MergedTCore C (cycShift (numIntervals_pos C) r0 0) (m + 2) m (ProtectedWx C nodeGeom r0 rule 0 m) ∅ H →
      H.tPrev = τ.tP L → H.sPrev = τ.sP L → H.rCur = τ.rC L →
      ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc)
    (P_out : List DP13)
    (hexit : poolLeBool DP13.leBool P_out
      (poolStepPlain13 0 (nodeGeom (rule.nodes[0]'(by omega))).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R sM.isSome has_L
          (τ.tP (intLen C (cycShift (numIntervals_pos C) r0 0) - 5)).isSome st3 false 1
          (T.poolAt (τ.ctrl (intLen C (cycShift (numIntervals_pos C) r0 0) - 5))))) = true)
    (hclose : closeJuncPoolNonNeg (.std P_out) (nodeGeom (rule.nodes[0]'(by omega))).tL rule.ra = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨G, hGcov, hGP, hGinv⟩ := double_defect_std_winInv3 hg hcf (t := 0) (by omega) hnm1 et0 ht0 hD hdeg1
      hdeg_clean htri hdefect hcov0 hP0 hinv0 (Or.inr rfl) r1 sM hr T τ hcert hinit_dom M_ge_2 has_R has_L st3 hfl hsM P_out hexit
    exact ⟨.std G, hGcov, hGP, hGinv⟩

/-! ### Axiom Audit of All Public Theorems -/

#print axioms sharedEntry_iff_payload
#print axioms winInv3_of_winInv2_em_ne1
#print axioms winInv3_of_winInv2_m1In
#print axioms winInv3_of_winInv2_m1
#print axioms winInv3_prep_nonM1_std
#print axioms winInv3_finish_nonM1_std_of_triJunction
#print axioms soundDP13_extractRunToPb_prepay
#print axioms soundDP13_extractRunToFrontier_preSet_prepay
#print axioms soundM1In_extractRunToM1In_prepay
#print axioms soundDP6_extractRunToOpen6_prepay
#print axioms outer_extractRunToFrontier_prepay_cov
#print axioms outer_extractRunToM1In_prepay_cov
#print axioms outer_extractRunToOpen6_prepay_cov
#print axioms mergedApex_mem_entryPending
#print axioms entryPending_not_adj_q0
#print axioms pendingFrom_end_empty
#print axioms v10RightSlot_mem_entryPending
#print axioms entryPending_diff_pendingFrom_init
#print axioms v10Upper_disjoint_of_sep
#print axioms RunWinInv.chargePrepaid_singleRight
#print axioms runUSep_empty
#print axioms runWxSep_cleanWx
#print axioms v10_init_fromFrontier_win
#print axioms v10_init_fromM1_win
#print axioms RunEndLayout.provenance
#print axioms runTerminal_to_endLayout
#print axioms runReady_to_endLayout
#print axioms v10_init_fromFrontier_win_len3
#print axioms v10_init_fromM1_win_len3
#print axioms runReady_step_noLookahead_win
#print axioms runReady_step_lookahead_win
#print axioms runReady_step_frozen_win
#print axioms clean_v10_exact_interior_win
#print axioms runReady_finish_frozen_win
#print axioms runReady_finish_open6_win
#print axioms clean_v10_exact_table_run_win
#print axioms clean_v10_exact_open6_run_win
#print axioms runWin_build_extractStep
#print axioms frozenFinal_extract_flags
#print axioms frozenOpen6_extract_flags
#print axioms runWin_extract_std_winInv3
#print axioms runWin_extract_m1In_winInv3
#print axioms runWin_extract_open6
#print axioms clean_v10_exec_junc_std_winInv3
#print axioms clean_v10_exec_junc_m1In_winInv3
#print axioms clean_v10_exec_junc_open6
#print axioms substrip_apex_charged_le_three
#print axioms mergedTCore_fixpoint_run
#print axioms substrip_conservative_run
#print axioms mergedTRunInv_extract_std_winInv3
#print axioms mergedT_fixpoint_exit_std_winInv3
#print axioms mergedT_fixpoint_exit_m1In_winInv3
#print axioms a5_ant_std_winInv3
#print axioms a5_ant_m1_winInv3
#print axioms end_defect_std_winInv3
#print axioms end_defect_m1_winInv3
#print axioms tri_end_double_defect_std_winInv3
#print axioms double_defect_std_winInv3
#print axioms double_defect_m1_nt_winInv3
#print axioms double_defect_m1_tri_winInv3
#print axioms clean_s3_split_exec_junc_std_winInv3
#print axioms clean_s3_split_exec_junc_m1In_winInv3
#print axioms corner_left_entry_winInv3_reserved
#print axioms m5i_budget_exec_std_winInv3
#print axioms m5i_budget_exec_m1In_winInv3
#print axioms m5i_hex_exec_std_winInv3
#print axioms m5i_hex_exec_m1In_winInv3
#print axioms mnti_L0_std_R0_exec_winInv3
#print axioms mnti_L0_m1_R0_exec_winInv3
#print axioms mnti_L0_std_merged_exec_winInv3
#print axioms mnti_L0_m1_merged_exec_winInv3
#print axioms mnti_open_R0_exec_winInv3
#print axioms mnti_merged_exec_winInv3
#print axioms mnti_mode_dispatch_winInv3
#print axioms winInv3_single_refute
#print axioms corner_refute_single_none
#print axioms clean_v10_refute_single_junc
#print axioms a5_ant_refute_single
#print axioms end_defect_refute_single
#print axioms double_defect_refute_single

end Erdos1066.Lower19_72.OuterV10ExecWin
