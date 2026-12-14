module

public import Erdos1066.Lower19_72_OuterIntervalDP

@[expose] public section

/-!
# Zero-Cost `preSwap` Re-Deferral & 2-Hop-Free Right-Anchor Closures (`19 / 72`)

Zero-`sorry`, zero-`native_decide` structural upgrade eliminating ALL 2-hop chord-freeness
assumptions on non-selectable deferred/external vertices (`s_k, r_k, rNext, sM, r_1, w_B, w_j, E_pN`):

1. **Universal `preSwap` Re-Deferral (`Section 1`):**
   Given ANY frontier (`Frontier`, `M1OutFrontier`, `RunFrontier`, `Open6Frontier`, `MidNtFrontier`)
   and ANY finite set `S : Finset Plane`, replacing `charged` by `charged \ S` and lifting
   `pre` to `pre ∪ (openNbPlane M.X T ∩ (charged ∩ S))` leaves `openNbPlane M.X T ∩ (charged ∪ pre)`
   and `penScorePre` **EXACTLY UNCHANGED**, preserving `SoundDP*` and `SoundPool*` with ZERO
   score loss and ZERO extra geometric hypotheses!
2. **2-Hop-Free `ra = 1` (`tri4`) Right-Anchor Contradiction (`Section 2`):**
   - `outer_closeRight13_tri4_no2hop` & `outer_closeJunc_tri4_no2hop`: discharges `E_out` disjointness
     automatically from `hcov_inner` + `deg3_unitNbs_of_tri_out` via `DP13.stepPlain_closeRightScore_split`,
     requiring ONLY 1-hop chord-freeness (`pNext, qNext`)!
-/

namespace Erdos1066.Lower19_72.OuterPreSwap

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterCertRunner

/-! ## Section 1: Universal `preSwap` Finset Identity & All 5 Frontier Lifts -/

/-- Exact open-neighborhood invariance under moving `S` from `ch` into `pre'`:
`openNb(T) ∩ ((ch \ S) ∪ (pre ∪ (openNb(T) ∩ (ch ∩ S)))) = openNb(T) ∩ (ch ∪ pre)`. -/
lemma openNb_inter_preSwap {X : Finset Plane} {T ch pre S : Finset Plane} :
    openNbPlane X T ∩ ((ch \ S) ∪ (pre ∪ (openNbPlane X T ∩ (ch ∩ S)))) =
      openNbPlane X T ∩ (ch ∪ pre) := by
  classical
  ext v
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma preSwap_subset_openNb {X : Finset Plane} {T ch pre S : Finset Plane}
    (hpre : pre ⊆ openNbPlane X T) :
    pre ∪ (openNbPlane X T ∩ (ch ∩ S)) ⊆ openNbPlane X T :=
  Finset.union_subset hpre Finset.inter_subset_left

/-- Remove `S` from `F.charged` on a `Frontier M` (zero-cost re-deferral). -/
noncomputable def eraseChargedFrontier {M : MinimalCounterexample19_72} (F : Frontier M)
    (S : Finset Plane) : Frontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ S
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := fun h => F.hp_not_ch (Finset.mem_sdiff.mp h).1
      qCur := F.qCur
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, fun h => (F.hq_sub q hq).2.2 (Finset.mem_sdiff.mp h).1⟩
      sCur := F.sCur
      hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, fun h => (F.hs_sub u hu).2.2 (Finset.mem_sdiff.mp h).1⟩
      hqs_ne := F.hqs_ne
      preSet := F.preSet }

theorem soundDP13_preSwap {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (S : Finset Plane) (hd : SoundDP13 F d) :
    SoundDP13 (eraseChargedFrontier F S) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hd s hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun q hq h => (hcq q hq h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp),
    fun w hw hnb => hpre_sub (hpreSet w hw hnb), ?_⟩
  simpa [Frontier.penScorePre, eraseChargedFrontier, pre', openNb_inter_preSwap] using hsc

theorem soundPool13_preSwap {M : MinimalCounterexample19_72} {F : Frontier M} {P : List DP13}
    (S : Finset Plane) (hP : SoundPool13 F P) :
    SoundPool13 (eraseChargedFrontier F S) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundDP13_preSwap S hsd⟩

/-- Remove `S` from `F.charged` on an `M1OutFrontier M` (zero-cost re-deferral). -/
noncomputable def eraseChargedM1Out {M : MinimalCounterexample19_72} (F : M1OutFrontier M)
    (S : Finset Plane) : M1OutFrontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ S
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := fun h => F.hp_not_ch (Finset.mem_sdiff.mp h).1
      qLeft := F.qLeft
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, fun h => (F.hq_sub q hq).2.1 (Finset.mem_sdiff.mp h).1, (F.hq_sub q hq).2.2⟩
      preSet := F.preSet }

theorem soundM1Out_preSwap {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (S : Finset Plane) (hd : SoundM1Out F d) :
    SoundM1Out (eraseChargedM1Out F S) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hwBPre, hsc⟩ := hd s hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    hqT,
    fun q hq hcqT => ⟨(hcq q hq hcqT).1, (hcq q hq hcqT).2.imp id (fun hp => hpre_sub hp)⟩,
    fun w hw hnb => hpre_sub (hwBPre w hw hnb), ?_⟩
  simpa [eraseChargedM1Out, pre', openNb_inter_preSwap] using hsc

theorem soundPoolM1Out_preSwap {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {P : List DP14}
    (S : Finset Plane) (hP : SoundPoolM1Out F P) :
    SoundPoolM1Out (eraseChargedM1Out F S) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundM1Out_preSwap S hsd⟩

/-- Remove `S` from `F.charged` on an `M1InFrontier M` (zero-cost re-deferral). -/
noncomputable def eraseChargedM1In {M : MinimalCounterexample19_72} (F : M1InFrontier M)
    (S : Finset Plane) : M1InFrontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ S
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pCur := F.pCur
      qSel := F.qSel
      hp_mem := F.hp_mem
      hq_mem := F.hq_mem
      hp_not_ch := fun h => F.hp_not_ch (Finset.mem_sdiff.mp h).1
      hq_not_ch := fun h => F.hq_not_ch (Finset.mem_sdiff.mp h).1
      hqp_ne := F.hqp_ne }

theorem soundM1In_preSwap {M : MinimalCounterexample19_72} {F : M1InFrontier M} {d : DP13}
    (S : Finset Plane) (hd : SoundM1In F d) :
    SoundM1In (eraseChargedM1In F S) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hsc⟩ := hd s hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    hqT,
    fun h => (hcq h).imp id (fun hp => hpre_sub hp), ?_⟩
  simpa [eraseChargedM1In, pre', openNb_inter_preSwap] using hsc

theorem soundPoolM1In_preSwap {M : MinimalCounterexample19_72} {F : M1InFrontier M} {P : List DP13}
    (S : Finset Plane) (hP : SoundPoolM1In F P) :
    SoundPoolM1In (eraseChargedM1In F S) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundM1In_preSwap S hsd⟩

/-- Remove `S` from `F.charged` on a `RunFrontier M` (zero-cost re-deferral). -/
noncomputable def eraseChargedRun {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (S : Finset Plane) : RunFrontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ S
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pPrev := F.pPrev
      qPrev := F.qPrev
      hp_mem := F.hp_mem
      hq_mem := F.hq_mem
      hp_not_ch := fun h => F.hp_not_ch (Finset.mem_sdiff.mp h).1
      hq_not_ch := fun h => F.hq_not_ch (Finset.mem_sdiff.mp h).1
      hpq_ne := F.hpq_ne
      tPrev := F.tPrev
      ht_mem := fun t ht =>
        ⟨(F.ht_mem t ht).1, fun h => (F.ht_mem t ht).2.1 (Finset.mem_sdiff.mp h).1,
         (F.ht_mem t ht).2.2.1, (F.ht_mem t ht).2.2.2⟩
      sPrev := F.sPrev
      rCur := F.rCur
      rNext := F.rNext
      hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, fun h => (F.hs_sub u hu).2.2 (Finset.mem_sdiff.mp h).1⟩
      hr_sub := fun u hu => ⟨(F.hr_sub u hu).1, (F.hr_sub u hu).2.1, fun h => (F.hr_sub u hu).2.2 (Finset.mem_sdiff.mp h).1⟩
      hrn_sub := fun u hu => ⟨(F.hrn_sub u hu).1, (F.hrn_sub u hu).2.1, fun h => (F.hrn_sub u hu).2.2 (Finset.mem_sdiff.mp h).1⟩ }

theorem soundDP10_preSwap {M : MinimalCounterexample19_72} {F : RunFrontier M} {d : DP10}
    (S : Finset Plane) (hd : SoundDP10 F d) :
    SoundDP10 (eraseChargedRun F S) d := by
  classical
  intro p hp hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hne2, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, hcrp, hsc⟩ := hd p hp hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hne2, hxp, hxq, hxt,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun h => (hcq h).imp id (fun hp => hpre_sub hp),
    fun t ht h => (hct t ht h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcr u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcrp u hu h).imp id (fun hp => hpre_sub hp), ?_⟩
  simpa [RunFrontier.penScorePre, eraseChargedRun, pre', openNb_inter_preSwap] using hsc

theorem soundPool10_preSwap {M : MinimalCounterexample19_72} {F : RunFrontier M} {P : List DP10}
    (S : Finset Plane) (hP : SoundPool10 F P) :
    SoundPool10 (eraseChargedRun F S) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundDP10_preSwap S hsd⟩

/-- Remove `S` from `F.charged` on an `Open6Frontier M L4_is_zero` (zero-cost re-deferral). -/
noncomputable def eraseChargedOpen6 {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (S : Finset Plane) : Open6Frontier M L4_is_zero := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ S
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pM := F.pM
      hpM_mem := F.hpM_mem
      hpM_not_ch := fun h => F.hpM_not_ch (Finset.mem_sdiff.mp h).1
      qM := F.qM
      hqM_spec := fun q hq =>
        ⟨(F.hqM_spec q hq).1, fun h => (F.hqM_spec q hq).2.1 (Finset.mem_sdiff.mp h).1,
         (F.hqM_spec q hq).2.2.1, (F.hqM_spec q hq).2.2.2⟩
      sM := F.sM
      hsM_spec := fun u hu =>
        ⟨(F.hsM_spec u hu).1, (F.hsM_spec u hu).2.1,
         fun h => (F.hsM_spec u hu).2.2.1 (Finset.mem_sdiff.mp h).1, (F.hsM_spec u hu).2.2.2⟩ }

theorem soundDP6_preSwap {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {d : DP6}
    (S : Finset Plane) (hd : SoundDP6 F d) :
    SoundDP6 (eraseChargedOpen6 F S) d := by
  classical
  intro p hp hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hxq0, hxq1, hcq, hcs, hsc⟩ := hd p hp hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    hxq0, hxq1,
    fun q hq h => (hcq q hq h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp), ?_⟩
  simpa [Open6Frontier.penScorePre, eraseChargedOpen6, pre', openNb_inter_preSwap] using hsc

theorem soundPool6_preSwap {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {P : List DP6}
    (S : Finset Plane) (hP : SoundPool6 F P) :
    SoundPool6 (eraseChargedOpen6 F S) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundDP6_preSwap S hsd⟩

/-- Remove `S` from `F.charged` on a `MidNtFrontier M` (zero-cost re-deferral). -/
noncomputable def eraseChargedMidNt {M : MinimalCounterexample19_72} (F : MidNtFrontier M)
    (S : Finset Plane) : MidNtFrontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ S
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pA := F.pA
      wA := F.wA
      hpA_mem := F.hpA_mem
      hwA_mem := F.hwA_mem
      hpA_not_ch := fun h => F.hpA_not_ch (Finset.mem_sdiff.mp h).1
      hwA_not_ch := fun h => F.hwA_not_ch (Finset.mem_sdiff.mp h).1
      hpw_ne := F.hpw_ne }

theorem soundDPMidNt_preSwap {M : MinimalCounterexample19_72} {F : MidNtFrontier M} {d : DPMidNt}
    (S : Finset Plane) (hd : SoundDPMidNt F d) :
    SoundDPMidNt (eraseChargedMidNt F S) d := by
  classical
  intro p hp hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hne2, hxp, hxw, hcp, hcw, hsc⟩ := hd p hp hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ S))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hne2, hxp, hxw,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun h => (hcw h).imp id (fun hp => hpre_sub hp), ?_⟩
  simpa [MidNtFrontier.penScorePre, eraseChargedMidNt, pre', openNb_inter_preSwap] using hsc

theorem soundPoolMidNt_preSwap {M : MinimalCounterexample19_72} {F : MidNtFrontier M} {P : List DPMidNt}
    (S : Finset Plane) (hP : SoundPoolMidNt F P) :
    SoundPoolMidNt (eraseChargedMidNt F S) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundDPMidNt_preSwap S hsd⟩

/-! ## Section 2: 2-Hop-Free `ra = 1` (`tri4`) Right-Anchor Contradiction -/

/-- **2-Hop-Free Geometric Right-Anchor `ra = 1` (`tri4`) Contradiction on `DP13`:**
Requires ONLY 1-hop chord-freeness of `pNext` and `qNext` — ZERO 2-hop assumption on the external
neighbors `unitNbs M.X pNext \ {pLast, qNext}`! -/
theorem outer_closeRight13_tri4_no2hop {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (hpCur : F.pCur = C.poly.v (deg3Idx C rEnd))
    (htL : F.qCur.isSome = tL_last)
    (hpPrev_ch : C.poly.v (C.poly.prev (deg3Idx C rEnd)) ∈ F.charged)
    (htri_next : isTriEdge M.X C (deg3Idx C rEnd))
    (hdeg_next : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rEnd)))).card ≤ 4)
    (hprev_tri_of_tL : tL_last = true →
      isTriEdge M.X C (C.poly.prev (deg3Idx C rEnd)) ∧
      F.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd))))
    (hpN_not_proc : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∉ F.proc)
    (hpN_not_ch : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∉ F.charged)
    (hpN_not_s : ∀ u, F.sCur = some u → C.poly.v (C.poly.next (deg3Idx C rEnd)) ≠ u)
    (hpN_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C rEnd))) = 1 → x = F.pCur)
    (hqN_not_proc : qInt (C.poly.v (deg3Idx C rEnd)) (C.poly.v (C.poly.next (deg3Idx C rEnd))) ∉ F.proc)
    (hqN_free_of_false : tL_last = false →
      let qN := qInt (C.poly.v (deg3Idx C rEnd)) (C.poly.v (C.poly.next (deg3Idx C rEnd)))
      qN ∉ F.charged ∧ (∀ u, F.sCur = some u → qN ≠ u) ∧
      (∀ x ∈ F.proc, dist x qN = 1 → x = F.pCur))
    (hpre_nb : F.preSet ⊆ unitNbs M.X F.pCur)
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ F.preSet)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 1 = true) : False := by
  classical
  set iEnd := deg3Idx C rEnd
  set pPrev := C.poly.v (C.poly.prev iEnd)
  set pLast := C.poly.v iEnd
  set pNext := C.poly.v (C.poly.next iEnd)
  set qNext := qInt pLast pNext
  have hdeg3 : (unitNbs M.X pLast).card = 3 := deg3Idx_deg C rEnd
  have htri_out := deg3_unitNbs_of_tri_out C iEnd hdeg3 htri_next
  have hqN_ne_pL : qNext ≠ pLast := htri_out.2.1
  have hqN_ne_pN : qNext ≠ pNext := htri_out.2.2.1
  have hnbs_pL : unitNbs M.X pLast = {pPrev, pNext, qNext} := htri_out.2.2.2.2
  have hmerge_eq : tL_last = true → F.qCur = some qNext := by
    intro ht
    obtain ⟨htri_prev, hqF⟩ := hprev_tri_of_tL ht
    have hsh := (tri_deg3_shared_apex M.hX C iEnd hdeg3 htri_prev htri_next).1
    rw [hqF, hsh]
  have hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext := by
    intro q hq
    have ht : tL_last = true := by rw [← htL, hq]; rfl
    exact (Option.some.inj (hq.symm.trans (hmerge_eq ht))) ▸ hqN_ne_pN
  obtain ⟨d, hd_mem, hsound⟩ := hP
  have hge : 0 ≤ closeRightAnchor13 d tL_last 1 :=
    of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
  simp only [closeRightAnchor13, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true] at hge
  let ch1 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  let F1 : Frontier M :=
    { F with
      charged := ch1
      hcharged_sub := by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        dsimp only [ch1]; cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hcs : SoundDP13 F1 d.closeS := hsound.closeS
  have hpN_not_ch1 : pNext ∉ ch1 := by
    dsimp only [ch1]; cases hs : F.sCur with
    | none => exact hpN_not_ch
    | some u => rw [Finset.mem_insert]; push Not; exact ⟨hpN_not_s u hs, hpN_not_ch⟩
  have hqN_not_ch1 : qNext ∉ ch1 := by
    cases ht : tL_last with
    | true =>
      have hq := hmerge_eq ht
      dsimp only [ch1]; cases hs : F.sCur with
      | none => exact (F.hq_sub qNext hq).2.2
      | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne qNext u hq hs, (F.hq_sub qNext hq).2.2⟩
    | false =>
      dsimp only [ch1]; cases hs : F.sCur with
      | none => exact (hqN_free_of_false ht).1
      | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hqN_free_of_false ht).2.1 u hs, (hqN_free_of_false ht).1⟩
  let E_pN : Finset Plane := unitNbs M.X pNext \ {pLast, qNext}
  have hdn : dist pLast pNext = 1 := C.edge_dist_one iEnd
  have hqd : dist pLast qNext = 1 ∧ dist pNext qNext = 1 := qInt_dists hdn
  have hpL_nbN : pLast ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨C.mem_X iEnd, by rwa [dist_comm]⟩
  have hqN_nbN : qNext ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨htri_next, hqd.2⟩
  have hE_card : E_pN.card ≤ 2 := by
    have hsub : E_pN ⊆ ((unitNbs M.X pNext).erase pLast).erase qNext := by
      intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hnb⟩⟩
    have hc := Finset.card_le_card hsub
    have hq_in : qNext ∈ (unitNbs M.X pNext).erase pLast := Finset.mem_erase.mpr ⟨hqN_ne_pL, hqN_nbN⟩
    rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hpL_nbN] at hc
    omega
  have hEin_sub : unitNbs M.X pNext ∩ ch1 ⊆ E_pN ∩ ch1 := by
    intro v hv
    obtain ⟨hnb, hvc⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnb, ?_⟩, hvc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => F1.hp_not_ch (by rwa [hpCur, ← h]), fun h => hqN_not_ch1 (h ▸ hvc)⟩
  let E_out : Finset Plane := E_pN \ ch1
  have hab : (unitNbs M.X pNext ∩ ch1).card + E_out.card ≤ 2 := by
    dsimp only [E_out]
    have h1 := Finset.card_le_card hEin_sub
    have h2 : (E_pN ∩ ch1).card + (E_pN \ ch1).card = E_pN.card := Finset.card_inter_add_card_sdiff E_pN ch1
    omega
  have hge_split := DP13.stepPlain_closeRightScore_split hab hge
  have hstep := SoundDP13.stepPlain (F := F1) rfl pNext (C.mem_X _) hpN_not_proc hpN_not_ch1 hpN_only_p
    (unitNbs M.X pNext ∩ ch1).card (le_refl _)
    (some qNext) true tL_last tL_last rfl htL hmerge_eq hqOld_not_pN
    (fun hf q hq => by rw [hq] at htL; simp [hf] at htL)
    (fun q' hq' => by
      cases hq'
      refine ⟨htri_next, by rw [Finset.mem_insert]; push Not; exact ⟨hqN_ne_pN, hqN_not_proc⟩,
        hpCur ▸ hqN_ne_pL, fun hf => ⟨hqN_not_ch1, fun q hq => by rw [hq] at htL; simp [hf] at htL, (hqN_free_of_false hf).2.2⟩⟩)
    hcs
  -- Automatic 2-hop-free proof of `hE_only_pN` on `E_out = E_pN \ ch1` from `hcov_inner` + `hnbs_pL`!
  have hE_only_out : ∀ v ∈ E_out, ∀ x ∈ insert pNext F.proc, dist x v = 1 → x = pNext := by
    intro v hv x hx hdx
    obtain ⟨hvE, hv_not_ch1⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvNbN, hv_not_pq⟩ := Finset.mem_sdiff.mp hvE
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not_pq
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hvNbN).1
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · rfl
    · exfalso
      by_cases hxp : x = F.pCur
      · have hnb : v ∈ unitNbs M.X pLast := Finset.mem_filter.mpr ⟨hvX, by rwa [← hpCur, ← hxp]⟩
        rw [hnbs_pL] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact hv_not_ch1 (by dsimp only [ch1]; cases F.sCur <;> simp [hpPrev_ch])
        · have hdv := (Finset.mem_filter.mp hvNbN).2; rw [dist_self] at hdv; norm_num at hdv
        · exact hv_not_pq.2 rfl
      · rcases Finset.mem_union.mp (hcov_inner x hxP hxp (Finset.mem_filter.mpr ⟨hvX, hdx⟩)) with hcd | hpre
        · rcases Finset.mem_union.mp hcd with hch | hdef
          · exact hv_not_ch1 (by dsimp only [ch1]; cases F.sCur <;> simp [hch])
          · unfold Frontier.deferred at hdef
            cases hs : F.sCur with
            | some u =>
              rw [hs, Finset.mem_insert] at hdef
              rcases hdef with rfl | hdef'
              · exact hv_not_ch1 (by dsimp only [ch1]; rw [hs]; exact Finset.mem_insert_self _ _)
              · cases hq : F.qCur with
                | none =>
                  rw [hq, Finset.mem_singleton] at hdef'
                  exact hv_not_pq.1 (hdef'.trans hpCur)
                | some q =>
                  rw [hq, Finset.mem_insert, Finset.mem_singleton] at hdef'
                  rcases hdef' with rfl | hvp
                  · have ht : tL_last = true := by rw [← htL, hq]; rfl
                    exact hv_not_pq.2 (Option.some.inj (hq.symm.trans (hmerge_eq ht)))
                  · exact hv_not_pq.1 (hvp.trans hpCur)
            | none =>
              rw [hs] at hdef
              cases hq : F.qCur with
              | none =>
                rw [hq, Finset.mem_singleton] at hdef
                exact hv_not_pq.1 (hdef.trans hpCur)
              | some q =>
                rw [hq, Finset.mem_insert, Finset.mem_singleton] at hdef
                rcases hdef with rfl | hvp
                · have ht : tL_last = true := by rw [← htL, hq]; rfl
                  exact hv_not_pq.2 (Option.some.inj (hq.symm.trans (hmerge_eq ht)))
                · exact hv_not_pq.1 (hvp.trans hpCur)
        · have hnb : v ∈ unitNbs M.X pLast := hpCur ▸ hpre_nb hpre
          rw [hnbs_pL] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · exact hv_not_ch1 (by dsimp only [ch1]; cases F.sCur <;> simp [hpPrev_ch])
          · have hdv := (Finset.mem_filter.mp hvNbN).2; rw [dist_self] at hdv; norm_num at hdv
          · exact hv_not_pq.2 rfl
  have hcov_end : ∀ x ∈ insert pNext F.proc,
      unitNbs M.X x ⊆
        insert F.pCur (if tL_last then ch1 else match F.qCur with | some q => insert q ch1 | none => ch1) ∪
        {qNext, pNext} ∪ E_out := by
    intro x hx v hv
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · by_cases hvp : v = pLast
      · subst hvp; rw [← hpCur]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · by_cases hvq : v = qNext
        · subst hvq; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        · by_cases hvc : v ∈ ch1
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
            cases ht : tL_last with
            | true => exact hvc
            | false => cases F.qCur <;> simp [hvc]
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, by simp [hvp, hvq]⟩, hvc⟩)
    · by_cases hxp : x = F.pCur
      · rw [hxp, hpCur, hnbs_pL] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
          have hpc1 : pPrev ∈ ch1 := by dsimp only [ch1]; cases F.sCur <;> simp [hpPrev_ch]
          cases tL_last with | true => exact hpc1 | false => cases F.qCur <;> simp [hpc1]
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
      · rcases Finset.mem_union.mp (hcov_inner x hxP hxp hv) with hcd | hpre
        · rcases Finset.mem_union.mp hcd with hch | hdef
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
            have hvc : v ∈ ch1 := by dsimp only [ch1]; cases F.sCur <;> simp [hch]
            cases tL_last with | true => exact hvc | false => cases F.qCur <;> simp [hvc]
          · unfold Frontier.deferred at hdef
            cases hs : F.sCur with
            | none =>
              rw [hs] at hdef
              cases hq : F.qCur with
              | none =>
                rw [hq, Finset.mem_singleton] at hdef; subst hdef
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              | some q =>
                rw [hq, Finset.mem_insert, Finset.mem_singleton] at hdef
                rcases hdef with rfl | rfl
                · have ht : tL_last = true := by rw [← htL, hq]; rfl
                  rw [Option.some.inj (hq.symm.trans (hmerge_eq ht))]
                  exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
            | some u =>
              rw [hs, Finset.mem_insert] at hdef
              rcases hdef with rfl | hdef'
              · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
                have hvc : v ∈ ch1 := by dsimp only [ch1]; rw [hs]; exact Finset.mem_insert_self _ _
                cases tL_last with | true => exact hvc | false => cases F.qCur <;> simp [hvc]
              · cases hq : F.qCur with
                | none =>
                  rw [hq, Finset.mem_singleton] at hdef'; subst hdef'
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
                | some q =>
                  rw [hq, Finset.mem_insert, Finset.mem_singleton] at hdef'
                  rcases hdef' with rfl | rfl
                  · have ht : tL_last = true := by rw [← htL, hq]; rfl
                    rw [Option.some.inj (hq.symm.trans (hmerge_eq ht))]
                    exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · have hnb : v ∈ unitNbs M.X pLast := hpCur ▸ hpre_nb hpre
          rw [hnbs_pL] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
            have hpc1 : pPrev ∈ ch1 := by dsimp only [ch1]; cases F.sCur <;> simp [hpPrev_ch]
            cases tL_last with | true => exact hpc1 | false => cases F.qCur <;> simp [hpc1]
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  exact SoundDP13.closeRight_contradiction E_out hE_only_out (le_refl _)
    (fun x hx v hv => by
      have h1 := hcov_end x hx hv
      simp only [Frontier.deferred, F1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      rcases h1 with ((rfl | hch) | (rfl | rfl)) | he
      · exact Or.inl (Or.inl (Or.inl rfl))
      · refine Or.inl (Or.inl (Or.inr ?_))
        cases ht : tL_last with
        | true => simpa [ht] using hch
        | false =>
          cases hq : F.qCur with
          | none => simpa [ht, hq] using hch
          | some q => simpa [ht, hq, Finset.mem_insert] using hch
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr he)
    rfl hstep hge_split

/-- **2-Hop-Free Unified Junction `ra = 1` (`tri4`) Contradiction:**
Drops the 2-hop `hE_only_pN` requirement completely from `OuterCertRunner.outer_closeJunc_tri4`! -/
theorem outer_closeJunc_tri4_no2hop {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : JuncFrontier M} {P : JuncPool} {tL_last : Bool}
    (hcov : JuncCov C (deg3Idx C rEnd) tL_last F)
    (hP : SoundJuncPool F P)
    (htri_next : isTriEdge M.X C (deg3Idx C rEnd))
    (hdeg_next : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rEnd)))).card ≤ 4)
    (hstd : ∀ (Fs : Frontier M), F = .std Fs →
      let pNext := C.poly.v (C.poly.next (deg3Idx C rEnd))
      let qNext := qInt (C.poly.v (deg3Idx C rEnd)) pNext
      pNext ∉ Fs.proc ∧ pNext ∉ Fs.charged ∧ (∀ u, Fs.sCur = some u → pNext ≠ u) ∧
      (∀ x ∈ Fs.proc, dist x pNext = 1 → x = Fs.pCur) ∧
      qNext ∉ Fs.proc ∧
      (tL_last = false →
        qNext ∉ Fs.charged ∧ (∀ u, Fs.sCur = some u → qNext ≠ u) ∧
        (∀ x ∈ Fs.proc, dist x qNext = 1 → x = Fs.pCur)))
    (hm1 : ∀ (Fm : M1OutFrontier M), F = .m1 Fm →
      let rPrev := cycPrev (numIntervals_pos C) rEnd
      let pNext := C.poly.v (C.poly.next (deg3Idx C rEnd))
      let qNext := qInt (C.poly.v (deg3Idx C rEnd)) pNext
      intLen C rPrev = 1 ∧
      pNext ∉ Fm.proc ∧
      (∀ x ∈ Fm.proc, dist x pNext = 1 → x = Fm.pCur) ∧
      qNext ∉ Fm.proc ∧
      (∀ x ∈ Fm.proc, dist x qNext = 1 → x = Fm.pCur ∨ Fm.qLeft = some x))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hall : closeJuncPoolNonNeg P tL_last 1 = true) : False := by
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact hP
    | std P13 =>
      obtain ⟨hfcov, htL⟩ := hcov
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstd Fs rfl
      have hprev_tri : tL_last = true →
          isTriEdge M.X C (C.poly.prev (deg3Idx C rEnd)) ∧
          Fs.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd))) := by
        intro ht
        cases hq : Fs.qCur with
        | none => rw [hq] at htL; simp [ht] at htL
        | some q =>
          obtain ⟨htri, hqEq⟩ := hfcov.hq_tri q hq
          exact ⟨htri, by rw [hqEq]⟩
      exact outer_closeRight13_tri4_no2hop C rEnd hfcov.hpCur htL hfcov.hpPrev_ch htri_next hdeg_next
        hprev_tri h1 h2 h3 h4 h5 h6 hfcov.hpre_nb hfcov.hcov_inner hP hall
  | m1 Fm =>
    cases P with
    | std _ => exact hP
    | m1 P14 =>
      obtain ⟨hmcov, _⟩ := hcov
      obtain ⟨hlen1, h1, h2, h3, h4⟩ := hm1 Fm rfl
      set rPrev := cycPrev (numIntervals_pos C) rEnd
      have hsh : cycShift (numIntervals_pos C) rPrev 1 = rEnd := by
        simpa [cycNext_eq_cycShift_one] using cycNext_cycPrev (numIntervals_pos C) rEnd
      have hpA_eq : C.poly.prev (deg3Idx C rEnd) = deg3Idx C rPrev := by
        have h := intLen_eq_one_next_eq C rPrev hlen1
        rw [hsh] at h; rw [← h, C.poly.prev_next]
      have hpA_ch : C.poly.v (deg3Idx C rPrev) ∈ Fm.charged := hpA_eq ▸ hmcov.hpPrev_ch
      exact outer_closeRight14_tri4 C rPrev hlen1 (hsh.symm ▸ hmcov.hpCur) hpA_ch
        (hsh.symm ▸ htri_next) (hsh.symm ▸ hdeg_next)
        (by simpa [hsh] using h1) (by simpa [hsh] using h2)
        (by simpa [hsh] using h3) (by simpa [hsh] using h4) hmcov.hcov_inner hP hall

/-- **2-Hop-Free `preSwap` `M1 → tri` Step (`outer_stepA5FromM1_preSet_cov`):**
Erases `Sw := unitNbs M.X p1 ∩ F.charged` into `F'.preSet` via `soundPoolM1Out_preSwap`, eliminating
the 2-hop `(unitNbs M.X p1 ∩ insOpt F.qLeft F.charged).card ≤ 1` assumption completely! -/
theorem outer_stepA5FromM1_preSet_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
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
      F'.preSet ⊆ unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) \ (F'.charged ∪ F'.deferred) ∧
      F'.preSet ⊆ F.charged ∧
      FrontierCov C F' (C.poly.next (deg3Idx C r)) ∧
      SoundPool13 F' (poolStepA5FromM1 P) := by
  classical
  let i := deg3Idx C r
  let p1 := C.poly.v (C.poly.next i)
  let qB := qInt (C.poly.v i) p1
  let Sw := unitNbs M.X p1 ∩ F.charged
  let F0 : M1OutFrontier M :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ Sw
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := fun h => F.hp_not_ch (Finset.mem_sdiff.mp h).1
      qLeft := F.qLeft
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, fun h => (F.hq_sub q hq).2.1 (Finset.mem_sdiff.mp h).1, (F.hq_sub q hq).2.2⟩
      preSet := F.preSet ∪ Sw }
  have hP0 : SoundPoolM1Out F0 P := by
    obtain ⟨d, hd_mem, hd_snd⟩ := hP
    refine ⟨d, hd_mem, fun s hgt => ?_⟩
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hwBPre, hsc⟩ := hd_snd s hgt
    let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sw))
    have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
    refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
      fun h => (hcp h).imp id (fun hp => hpre_sub hp),
      hqT,
      fun q hq hcqT => ⟨(hcq q hq hcqT).1, (hcq q hq hcqT).2.imp id (fun hp => hpre_sub hp)⟩,
      fun w hw hnb => ?_, ?_⟩
    · rcases Finset.mem_union.mp hw with hwF | hwSw
      · exact hpre_sub (hwBPre w hwF hnb)
      · obtain ⟨hwX, hwT, x, hxT, hdxw⟩ := Finset.mem_filter.mp hnb
        have hnbT : w ∈ openNbPlane M.X T := by
          refine Finset.mem_filter.mpr ⟨hwX, ?_, x, Finset.erase_subset _ _ hxT, hdxw⟩
          intro hw_inT
          by_cases hweq : w = F0.pCur
          · exact F.hp_not_ch (hweq ▸ (Finset.mem_inter.mp hwSw).2)
          · exact hwT (Finset.mem_erase.mpr ⟨hweq, hw_inT⟩)
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnbT, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwSw).2, hwSw⟩⟩)
    · simpa [F0, pre', openNb_inter_preSwap] using hsc
  have hSw_not_proc : ∀ w ∈ Sw, w ∈ F0.preSet ∧ w ∉ insert p1 F0.proc ∧ dist F0.pCur w ≠ 1 := by
    intro w hw
    refine ⟨Finset.mem_union_right _ hw, ?_, ?_⟩
    · obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
      rw [Finset.mem_insert]; push Not
      refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
        fun hmem => F.hp_not_ch ((hp1_only_pB w hmem (by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2)) ▸ hch)⟩
    · intro hdw
      obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
      have hw_nb_pB : w ∈ unitNbs M.X F.pCur := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnb).1, hdw⟩
      rw [hcov.hpCur, (deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri).2.2.2.2] at hw_nb_pB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_nb_pB
      rcases hw_nb_pB with rfl | rfl | rfl
      · exact dist_prev_next_ne_one C i (by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2)
      · exact hp1_not_ch hch
      · exact hqB_not_ch hch
  have htri_out := deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri
  have hqB_ne_p1 : qB ≠ p1 := htri_out.2.2.1
  have hnbs_pB : unitNbs M.X F.pCur = {C.poly.v (C.poly.prev i), p1, qB} := by
    rw [hcov.hpCur]; exact htri_out.2.2.2.2
  have hpPrev_not_Sw : C.poly.v (C.poly.prev i) ∉ Sw := fun h =>
    dist_prev_next_ne_one C i (by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
  have hp1_not_ch0 : p1 ∉ F0.charged := fun h => hp1_not_ch (Finset.mem_sdiff.mp h).1
  have hqB_not_ch0 : qB ∉ F0.charged := fun h => hqB_not_ch (Finset.mem_sdiff.mp h).1
  have hp1_ext0 : (unitNbs M.X p1 ∩ insOpt F0.qLeft F0.charged).card ≤ 1 := by
    have hsub : unitNbs M.X p1 ∩ insOpt F0.qLeft F0.charged ⊆ insOpt F0.qLeft ∅ := by
      intro v hv
      obtain ⟨hnb, hins⟩ := Finset.mem_inter.mp hv
      cases hq : F0.qLeft with
      | none =>
        rw [hq, insOpt] at hins
        exfalso; exact (Finset.mem_sdiff.mp hins).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hins).1⟩)
      | some q =>
        rw [hq, insOpt, Finset.mem_insert] at hins
        rw [insOpt, Finset.mem_insert]
        rcases hins with rfl | hch0
        · exact Or.inl rfl
        · exfalso; exact (Finset.mem_sdiff.mp hch0).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hch0).1⟩)
    have hcard : (insOpt F0.qLeft ∅).card ≤ 1 := by cases F0.qLeft <;> simp [insOpt]
    exact le_trans (Finset.card_le_card hsub) hcard
  let F' : Frontier M :=
    { proc := insert p1 F0.proc
      hproc_sub := Finset.insert_subset (C.mem_X _) F0.hproc_sub
      charged := insert F0.pCur (insOpt F0.qLeft F0.charged)
      hcharged_sub := Finset.insert_subset (F0.hproc_sub F0.hp_mem)
        (DPRun.insOpt_subset F0.hcharged_sub (fun q hq => (F0.hq_sub q hq).1))
      pCur := p1
      hp_mem := Finset.mem_insert_self p1 F0.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hp1_not_proc (by change p1 ∈ F.proc; rw [h]; exact F.hp_mem),
          DPRun.notMem_insOpt hp1_not_ch0 hp1_ne_qL⟩
      qCur := some qB
      sCur := none
      hq_sub := fun q hq => by
        cases hq
        refine ⟨htri, by rw [Finset.mem_insert]; push Not; exact ⟨hqB_ne_p1, hqB_not_proc⟩, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hqB_not_proc (by change qB ∈ F.proc; rw [h]; exact F.hp_mem),
          DPRun.notMem_insOpt hqB_not_ch0 hqB_ne_qL⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h
      preSet := Sw }
  have hqL_eq : F0.qLeft = F.qLeft := rfl
  have hSw_sdiff : F'.preSet ⊆ unitNbs M.X p1 \ (F'.charged ∪ F'.deferred) := by
    intro v hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
    rw [Finset.mem_union]; push Not
    refine ⟨?_, ?_⟩
    · simp only [F', Finset.mem_insert, not_or]
      refine ⟨fun h => F.hp_not_ch (h ▸ hch), ?_⟩
      cases hq : F0.qLeft with
      | none =>
        rw [insOpt]
        intro hs; exact (Finset.mem_sdiff.mp hs).2 hv
      | some q =>
        rw [insOpt, Finset.mem_insert, not_or]
        exact ⟨fun h => (F.hq_sub q (hqL_eq ▸ hq)).2.1 (h ▸ hch), fun hs => (Finset.mem_sdiff.mp hs).2 hv⟩
    · simp only [F', Frontier.deferred, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by subst h; exact hqB_not_ch hch, fun h => by subst h; exact hp1_not_ch hch⟩
  have hmem_insOpt : ∀ {S : Finset Plane} {o : Option Plane} {z : Plane}, z ∈ S → z ∈ insOpt o S := by
    intro S o z hz; cases o <;> simp [insOpt, hz]
  refine ⟨F', rfl, rfl, rfl, rfl, hSw_sdiff, Finset.inter_subset_right, ⟨rfl, ?_, ?_, Finset.inter_subset_left, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri, rfl⟩
  · intro x hx hne v hv
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      refine Finset.mem_union_left _ ?_
      rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (hmem_insOpt (Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not_Sw⟩)))
      · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
      · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hL | hR
      · rcases Finset.mem_insert.mp hL with rfl | hins
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · by_cases hvSw : v ∈ Sw
          · exact Finset.mem_union_right _ hvSw
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
            cases hq : F0.qLeft with
            | none =>
              rw [hqL_eq] at hq; rw [hq, insOpt] at hins
              rw [insOpt]; exact Finset.mem_sdiff.mpr ⟨hins, hvSw⟩
            | some q =>
              rw [hqL_eq] at hq; rw [hq, insOpt, Finset.mem_insert] at hins
              rw [insOpt, Finset.mem_insert]
              rcases hins with rfl | hc
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvSw⟩)
      · refine Finset.mem_union_left _ ?_
        rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (hmem_insOpt (Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not_Sw⟩)))
        · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
        · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
  · exact SoundPool13.paretoMap_from14
      (fun d hd => SoundDP13.stepA5FromM1 (F := F0) p1 qB (C.mem_X _) hp1_not_proc hp1_not_ch0 hp1_ne_qL
        hp1_only_pB hp1_ext0 htri hqB_not_proc hqB_ne_p1 hqB_not_ch0 hqB_ne_qL hqB_only hd Sw hSw_not_proc) hP0

end Erdos1066.Lower19_72.OuterPreSwap
