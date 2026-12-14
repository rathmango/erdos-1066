module

public import Erdos1066.Lower19_72_OuterV10Exec

@[expose] public section

/-!
# Physical execution of the exact geometric v10 trace

This downstream module constructs physical columns and executes the geometric control
trace against checked finite tables. Deferred merged apices retain their exact provenance.
Charge-swap helpers preserve arbitrary reservation admissibility; full window coverage,
reservation transport, and M1 run composition remain downstream obligations.
-/

namespace Erdos1066.Lower19_72.OuterV10ExecRun

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterClassifyBase

open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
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
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterCrossJunc


variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.DPRun

/-- An additional old-flank contact can be paid from one external-neighbor allowance.
The frozen table entry stays unchanged; the physical step may explicitly record the contact. -/
theorem old_flank_contact_entry_le (p : RunColParams) (n : ℕ) (hte : p.te = n + 1)
    (x : State10) (v : ℤ) (ch : Bool × Bool × Bool) {y : State10} {w : ℤ}
    (h : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK x v ch = some (y, w)) :
    ∃ w', DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx true p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow n p.qExtK x v ch = some (y, w') ∧
      w ≤ w' := by
  dsimp only [DP10.stepColEntry] at h ⊢
  by_cases h0 : v ≤ NEG
  · simp only [h0, ite_true] at h
    contradiction
  by_cases h1 : (x.xp && ch.1 || x.xq && ch.1) = true
  · simp only [h0, h1, ite_false, ite_true] at h
    contradiction
  by_cases h2 : (ch.1 && ch.2.1 || x.xq && ch.2.1) = true
  · simp only [h0, h1, h2, ite_false, ite_true] at h
    contradiction
  by_cases h3 : (ch.2.2 && (!p.tEx || x.xq || ch.2.1 || x.xt)) = true
  · simp only [h0, h1, h2, h3, ite_false, ite_true] at h
    contradiction
  simp only [h0, h1, h2, h3, ite_false] at h ⊢
  obtain ⟨hy, hw⟩ := Prod.mk.inj (Option.some.inj h)
  subst y
  refine ⟨_, rfl, ?_⟩
  rw [← hw]
  cases ht : ch.2.2 <;> cases hs : x.cs <;> cases ho : p.sKm2Op <;> cases hu : p.uS <;>
    simp [hte, W_N, Nat.cast_add] <;> omega

/-- Pointwise contact accounting transports the existing prefix-prepaid semantics. -/
theorem old_flank_contact_step_sound {F : RunFrontier M} {baseProc pending : Finset Plane}
    (p : RunColParams) (n : ℕ) (hte : p.te = n + 1) (hbase : baseProc ⊆ F.proc)
    (S : PrefixPrepay.ColStep F baseProc pending p.stKm1Is3 p.tKm2Ex p.tEx true p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow n p.qExtK)
    {d : DP10} (hd : PrefixPrepay.SoundDP10Pre F baseProc pending d) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier baseProc pending (stepColP p d) := by
  apply PrefixPrepay.SoundDP10Pre.stepCol_of_entry hd
  intro x v ch y w hx hv hch he hw
  obtain ⟨w', he', hww⟩ := old_flank_contact_entry_le p n hte x v ch he
  have hsingle : PrefixPrepay.SoundDP10Pre F baseProc pending [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  have hout := PrefixPrepay.SoundDP10Pre.stepCol S hbase hsingle
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 p.tKm2Ex p.tEx true p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow n p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact PrefixPrepay.RealizesPre.mono (hww.trans hle)
    (hout (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

/-- Entry prepayment records future upper flanks in the existing standard-frontier
preSet, while preserving the exact old score. -/
noncomputable def prepayFrontier (F : Frontier M) (pending : Finset Plane) : Frontier M :=
  { eraseChargedFrontier F pending with preSet := F.preSet ∪ pending }

theorem soundDP13_prepayFrontier {F : Frontier M} {d : DP13} (pending : Finset Plane)
    (hd : SoundDP13 F d)
    (hcontact : ∀ x ∈ F.proc, x ≠ F.pCur → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged) :
    SoundDP13 (prepayFrontier F pending) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hset, hscore⟩ := hd s hgt
  let pre' := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ pending))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun q hq h => (hcq q hq h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp), ?_, ?_⟩
  · intro u hu hn
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hpre_sub (hset u hu hn)
    · obtain ⟨huX, hunT, x, hx, hdx⟩ := Finset.mem_filter.mp hn
      obtain ⟨hxp, hxT⟩ := Finset.mem_erase.mp hx
      have hch := hcontact x (hsub hxT) hxp u hu hdx
      have hnu : u ∉ T := by
        intro huT
        have huP : u = F.pCur := by
          by_contra hp
          exact hunT (Finset.mem_erase.mpr ⟨hp, huT⟩)
        exact F.hp_not_ch (huP ▸ hch)
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨huX, hnu, x, hxT, hdx⟩, Finset.mem_inter.mpr ⟨hch, hu⟩⟩)
  · simpa [prepayFrontier, Frontier.penScorePre, eraseChargedFrontier, pre', openNb_inter_preSwap] using hscore

theorem soundPool13_prepayFrontier {F : Frontier M} {P : List DP13} (pending : Finset Plane)
    (hP : DPRuleCheck.SoundPool13 F P)
    (hcontact : ∀ x ∈ F.proc, x ≠ F.pCur → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged) :
    DPRuleCheck.SoundPool13 (prepayFrontier F pending) P := by
  obtain ⟨d, hd, hs⟩ := hP
  exact ⟨d, hd, soundDP13_prepayFrontier pending hs hcontact⟩

/-- M1 entry uses the same exact prepayment as standard entry. The unpaid qLeft
allowance is preserved, because the selected set and state bits are unchanged. -/
noncomputable def prepayM1Frontier (F : M1OutFrontier M) (pending : Finset Plane) : M1OutFrontier M :=
  { eraseChargedM1Out F pending with preSet := F.preSet ∪ pending }

theorem soundM1Out_prepayFrontier {F : M1OutFrontier M} {d : DP14} (pending : Finset Plane)
    (hd : SoundM1Out F d)
    (hcontact : ∀ x ∈ F.proc, x ≠ F.pCur → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged) :
    SoundM1Out (prepayM1Frontier F pending) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hunp, hset, hscore⟩ := hd s hgt
  let pre' := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ pending))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp), hqT,
    fun q hq hc => ⟨(hunp q hq hc).1, ((hunp q hq hc).2).imp id (fun hp => hpre_sub hp)⟩,
    ?_, ?_⟩
  · intro u hu hn
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hpre_sub (hset u hu hn)
    · obtain ⟨huX, hunT, x, hx, hdx⟩ := Finset.mem_filter.mp hn
      obtain ⟨hxp, hxT⟩ := Finset.mem_erase.mp hx
      have hch := hcontact x (hsub hxT) hxp u hu hdx
      have hnu : u ∉ T := by
        intro huT
        have huP : u = F.pCur := by
          by_contra hp
          exact hunT (Finset.mem_erase.mpr ⟨hp, huT⟩)
        exact F.hp_not_ch (huP ▸ hch)
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨huX, hnu, x, hxT, hdx⟩, Finset.mem_inter.mpr ⟨hch, hu⟩⟩)
  · simpa [prepayM1Frontier, eraseChargedM1Out, pre', openNb_inter_preSwap] using hscore

theorem soundPoolM1Out_prepayFrontier {F : M1OutFrontier M} {P : List DP14} (pending : Finset Plane)
    (hP : SoundPoolM1Out F P)
    (hcontact : ∀ x ∈ F.proc, x ≠ F.pCur → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged) :
    SoundPoolM1Out (prepayM1Frontier F pending) P := by
  obtain ⟨d, hd, hs⟩ := hP
  exact ⟨d, hd, soundM1Out_prepayFrontier pending hs hcontact⟩

private lemma mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

theorem init_pre_of_entry {M : MinimalCounterexample19_72}
    {F : Frontier M} {F' : RunFrontier M} {baseProc pending : Finset Plane}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat} {d : DP13}
    (hd : SoundDP13 F d)
    (hentry : ∀ s ch k sc,
      F.Realizes s (d.get s) → NEG < d.get s →
      initRunFromFrontierEntry prev_q_alive merge_here has_L1 q_ext1 s (d.get s) ch = some (k, sc) →
      NEG < sc →
      PrefixPrepay.RealizesPre F' baseProc pending k sc) :
    PrefixPrepay.SoundDP10Pre F' baseProc pending (initRunFromFrontier prev_q_alive merge_here has_L1 q_ext1 d) := by
  unfold initRunFromFrontier
  have hinner : ∀ (acc : DP10) (s : State13) (chs : List (Bool × Bool)),
      PrefixPrepay.SoundDP10Pre F' baseProc pending acc →
      PrefixPrepay.SoundDP10Pre F' baseProc pending (chs.foldl (fun a ch =>
        match initRunFromFrontierEntry prev_q_alive merge_here has_L1 q_ext1 s (d.get s) ch with
        | none => a
        | some (k, sc) => DP10.insertMax k sc a) acc) := by
    intro acc s chs hacc
    induction chs generalizing acc with
    | nil => exact hacc
    | cons ch tl ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_
      cases hst : initRunFromFrontierEntry prev_q_alive merge_here has_L1 q_ext1 s (d.get s) ch with
      | none => exact hacc
      | some res =>
        apply PrefixPrepay.SoundDP10Pre.insertMax hacc
        intro hgt'
        have hgt0 : NEG < d.get s := by
          by_contra hle; push Not at hle
          simp [initRunFromFrontierEntry, hle] at hst
        exact hentry s ch res.1 res.2 (hd s hgt0) hgt0 hst hgt'
  have houter : ∀ (ls : List State13) (acc : DP10),
      PrefixPrepay.SoundDP10Pre F' baseProc pending acc →
      PrefixPrepay.SoundDP10Pre F' baseProc pending (ls.foldl (fun a s =>
        step1Choices.foldl (fun a2 ch =>
          match initRunFromFrontierEntry prev_q_alive merge_here has_L1 q_ext1 s (d.get s) ch with
          | none => a2
          | some (k, sc) => DP10.insertMax k sc a2) a) acc) := by
    intro ls
    induction ls with
    | nil => intro acc hacc; exact hacc
    | cons s tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (hinner acc s step1Choices hacc)
  exact houter State13.all [] (PrefixPrepay.SoundDP10Pre.nil F')

/-- The arithmetic result of an initialization choice, before the sentinel guard. -/
def initValues (prev_q_alive merge_here has_L1 : Bool) (q_ext1 : ℕ)
    (s : State13) (sc0 : ℤ) (xp1 xq1 : Bool) : State10 × ℤ :=
  let sc_pre0 : Int := sc0 + (if !has_L1 && s.cs then W_N else 0)
  let sc_pre : Int := sc_pre0 + (if prev_q_alive && !merge_here && (s.cq || s.xp) then W_N else 0)
  let cov_qam1_init : Bool := if merge_here then (s.cq || s.xp) else s.xp
  let nSel : Int := (if xp1 then 1 else 0) + (if xq1 then 1 else 0)
  let sc1 : Int := sc_pre + W_S * nSel + W_N * (if xq1 then (q_ext1 : Int) else 0)
  let sc2 : Int := sc1 + (if !s.xp && (s.cp || xp1) then W_N else 0)
  let sc3 : Int := sc2 + (if cov_qam1_init || xp1 || xq1 then W_N else 0)
  let s10 : State10 :=
    { xp := xp1
      xq := xq1
      xt := false
      cp := s.xp || xq1
      cq := xp1
      ct := false
      cs := false
      cr := has_L1 && (s.cs || xq1)
      crPre := false
      ne := s.ne || xp1 || xq1 }
  (s10, sc3)


/-- Entry semantics without an intermediate sentinel test. This permits closing a
pending singleton before charging its contact with the new apex. -/
theorem init_pre_from_frontier_values {F : Frontier M} {baseProc pending : Finset Plane}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : ℕ}
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1)
    (hbase : baseProc ⊆ F.proc) (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc)
    (s : State13) (v : ℤ) (xp1 xq1 : Bool) (hreal : F.Realizes s v)
    (hno_p_p1 : (s.xp && xp1) = false) (hno_p1_q1 : (xp1 && xq1) = false) :
    PrefixPrepay.RealizesPre S.nextFrontier baseProc pending
      (initValues prev_q_alive merge_here has_L1 q_ext1 s v xp1 xq1).1
      (initValues prev_q_alive merge_here has_L1 q_ext1 s v xp1 xq1).2 := by
  classical
  dsimp only [initValues]
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hreal
  let Ap : Finset Plane := if xp1 then {S.p1} else ∅
  let Aq : Finset Plane := if xq1 then {S.q1} else ∅
  let T' : Finset Plane := T ∪ (Ap ∪ Aq)
  let Sfl : Finset Plane := insOpt S.r1 ∅
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hmem_T' : ∀ x, x ∈ T' ↔ x ∈ T ∨ (xp1 = true ∧ x = S.p1) ∨ (xq1 = true ∧ x = S.q1) := by
    intro x; simp only [T', Ap, Aq, Finset.mem_union]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · cases hp : xp1 <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · cases hq : xq1 <;> simp [hq] at h; exact Or.inr (Or.inr ⟨rfl, h⟩)
    · rintro (h | ⟨hp, rfl⟩ | ⟨hq, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [hp]))
      · exact Or.inr (Or.inr (by simp [hq]))
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    intro x hx
    rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hT'_ind : IsIndepPlane T' := by
    intro x hx y hy hxy hd1
    rcases (hmem_T' x).mp hx with hxT | ⟨hxp1, rfl⟩ | ⟨hxq1, rfl⟩ <;>
      rcases (hmem_T' y).mp hy with hyT | ⟨hyp1, rfl⟩ | ⟨hyq1, rfl⟩
    · exact hind hxT hyT hxy hd1
    · have hxeq := S.hp1_only_p x (hsub hxT) hd1
      have hsxp := hxp.mp (hxeq ▸ hxT); simp [hsxp, hyp1] at hno_p_p1
    · exact S.hq1_no_proc x (hsub hxT) hd1
    · rw [dist_comm] at hd1
      have hyeq := S.hp1_only_p y (hsub hyT) hd1
      have hsxp := hxp.mp (hyeq ▸ hyT); simp [hsxp, hxp1] at hno_p_p1
    · exact hxy rfl
    · simp [hxp1, hyq1] at hno_p1_q1
    · rw [dist_comm] at hd1; exact S.hq1_no_proc y (hsub hyT) hd1
    · simp [hyp1, hxq1] at hno_p1_q1
    · exact hxy rfl
  have hT'_ne : (s.ne || xp1 || xq1) = true → T'.Nonempty := by
    intro h
    by_cases h1 : s.ne = true
    · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
    · by_cases h2 : xp1 = true
      · exact ⟨S.p1, (hmem_T' S.p1).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · have h3 : xq1 = true := by cases h1' : s.ne <;> cases h2' : xp1 <;> cases h3' : xq1 <;> simp_all
        exact ⟨S.q1, (hmem_T' S.q1).mpr (Or.inr (Or.inr ⟨h3, rfl⟩))⟩
  have hT'_xp : S.p1 ∈ T' ↔ xp1 = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩)
      · exact absurd (hsub hT) S.hp1_fresh.1
      · exact h
      · exact absurd hne'.symm S.hq1_fresh.2.2.1
    · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
  have hT'_xq : S.q1 ∈ T' ↔ xq1 = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨_, hne'⟩ | ⟨h, _⟩)
      · exact absurd (hsub hT) S.hq1_fresh.1
      · exact absurd hne' S.hq1_fresh.2.2.1
      · exact h
    · intro h; exact Or.inr (Or.inr ⟨h, rfl⟩)
  have hT'_cp : S.p1 ∈ openNbPlane M.X T' → (s.xp || xq1) = true ∨ S.p1 ∈ pre' := by
    intro hnb; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩
    · have hxeq := S.hp1_only_p x (hsub hxT) hd1
      simp [hxp.mp (hxeq ▸ hxT)]
    · simp at hd1
    · simp [hxq]
  have hT'_cq : S.q1 ∈ openNbPlane M.X T' → xp1 = true ∨ S.q1 ∈ pre' := by
    intro hnb; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp1, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hd1 (S.hq1_no_proc x (hsub hxT))
    · exact hxp1
    · simp at hd1
  have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → (has_L1 && (s.cs || xq1)) = true ∨ r ∈ pre' := by
    intro r hr hnb
    have hL1 : has_L1 = true := by rw [← S.hr1_eq, hr]; rfl
    obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    rcases (S.hr1_spec r hr).2.2 x (hT'_sub hxT') hd1 with rfl | ⟨hxP, hsCur | hrCh⟩
    · left; simp [hL1, hT'_xq.mp hxT']
    · have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hp1_fresh.1
        · exact absurd (heq ▸ hxP) S.hq1_fresh.1
      have hrnbT : r ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
      rcases hcs r hsCur hrnbT with hcst | hrpre
      · left; simp [hL1, hcst]
      · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hrpre, hr_not_T'⟩
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hp1_fresh.1
        · exact absurd (heq ▸ hxP) S.hq1_fresh.1
      have hrnbT : r ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
      have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, hrSfl⟩⟩), hr_not_T'⟩
  -- Cardinality `|T'| = |T| + xp1 + xq1`:
  have hdisj_TA : Disjoint T (Ap ∪ Aq) := by
    rw [Finset.disjoint_left]; intro x hxT hxA
    simp only [Ap, Aq, Finset.mem_union] at hxA
    rcases hxA with h | h
    · cases hp : xp1 <;> simp [hp] at h; exact S.hp1_fresh.1 (h ▸ hsub hxT)
    · cases hq : xq1 <;> simp [hq] at h; exact S.hq1_fresh.1 (h ▸ hsub hxT)
  have hdisj_pq : Disjoint Ap Aq := by
    rw [Finset.disjoint_left]; intro x h1 h2
    cases hp : xp1 <;> simp [Ap, hp] at h1
    cases hq : xq1 <;> simp [Aq, hq] at h2
    exact S.hq1_fresh.2.2.1 (h2.symm.trans h1)
  have hT'_card : (T'.card : Int) = (T.card : Int) + ((if xp1 then (1 : Int) else 0) + (if xq1 then 1 else 0)) := by
    have c1 := Finset.card_union_of_disjoint hdisj_TA
    have c2 := Finset.card_union_of_disjoint hdisj_pq
    have hAp : (Ap.card : Int) = if xp1 then 1 else 0 := by cases xp1 <;> simp [Ap]
    have hAq : (Aq.card : Int) = if xq1 then 1 else 0 := by cases xq1 <;> simp [Aq]
    have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aq.card : Int) := by
      have hc : T'.card = T.card + Ap.card + Aq.card := by
        dsimp only [T']; rw [c1, c2]; omega
      exact_mod_cast hc
    linarith
  -- Neighborhood accounting:
  have hnb_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (if xq1 then (q_ext1 : Int) else 0) := by
    let EqS : Finset Plane := if xq1 then unitNbs M.X S.q1 ∩ ch_sw else ∅
    have hsub_o : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ (openNbPlane M.X T ∩ (ch_sw ∪ pre_sw)) ∪ EqS := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvCh⟩)
        · have hm : v ∈ unitNbs M.X S.p1 ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩
          rw [S.hp1_ext] at hm; cases hm
        · exact Finset.mem_union_right _ (by
            simp only [EqS, hxq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
            exact ⟨⟨hvX, hdxv⟩, hvCh⟩)
      · have hvPre : v ∈ pre_sw := (Finset.mem_sdiff.mp hvPre').1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre_sw_sub hvPre, Finset.mem_union_right _ hvPre⟩)
    rw [DPRun.openNb_inter_preSwap_run] at hsub_o
    have hc1 := Finset.card_le_card hsub_o
    have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) EqS
    have hEq : (EqS.card : Int) ≤ if xq1 then (q_ext1 : Int) else 0 := by
      cases hq : xq1 with
      | false => simp [EqS, hq]
      | true => simp only [EqS, hq, ↓reduceIte]; exact_mod_cast S.hq1_ext
    have hci : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (EqS.card : Int) := by
      exact_mod_cast le_trans hc1 hc2
    linarith
  let Ss : Finset Plane := if !has_L1 then F.sCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅) else ∅
  let SqO : Finset Plane := if !merge_here then F.qCur.elim ∅ (fun q => if q ∈ openNbPlane M.X T' ∧ q ∉ pre' then {q} else ∅) else ∅
  let Sp : Finset Plane := if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then {F.pCur} else ∅
  let SqN : Finset Plane := if S.qNew ∈ openNbPlane M.X T' ∧ S.qNew ∉ pre' then {S.qNew} else ∅
  have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
  have hSs_le : (Ss.card : Int) ≤ if !has_L1 && s.cs then 1 else 0 := by
    cases hL : has_L1 with
    | true => simp [Ss, hL]
    | false =>
      cases hs : F.sCur with
      | none => simp only [Ss, hL, hs, Option.elim_none, Bool.not_false, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
      | some u =>
        by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
        · have hEq : Ss = {u} := by simp [Ss, hL, hs, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
          have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
          have hxT : x ∈ T := by
            rcases (hmem_T' x).mp hxT' with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact h
            · exact absurd hdxu (S.hsCur_not_p1q1 hL u hs).1
            · exact absurd hdxu (S.hsCur_not_p1q1 hL u hs).2
          have hunbT : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
          simp [(hcs u hs hunbT).resolve_right hu_not_pre]
        · have hEq : Ss = ∅ := by simp [Ss, hL, hs, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSqO_le : (SqO.card : Int) ≤ if prev_q_alive && !merge_here && (s.cq || s.xp) then 1 else 0 := by
    cases hm : merge_here with
    | true => simp [SqO, hm]
    | false =>
      cases hq : F.qCur with
      | none => simp only [SqO, hm, hq, Option.elim_none, Bool.not_false, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
      | some q =>
        have hpa : prev_q_alive = true := by rw [← S.hprevq, hq]; rfl
        by_cases hnb : q ∈ openNbPlane M.X T' ∧ q ∉ pre'
        · have hEq : SqO = {q} := by simp [SqO, hm, hq, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
          have hq_not_pre : q ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
          have hxT : x ∈ T := by
            rcases (hmem_T' x).mp hxT' with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact h
            · exact absurd hdxq (S.hqOld_not_p1q1 hm q hq).1
            · exact absurd hdxq (S.hqOld_not_p1q1 hm q hq).2
          have hqnbT : q ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
          simp [hpa, (hcq q hq hqnbT).resolve_right hq_not_pre]
        · have hEq : SqO = ∅ := by simp [SqO, hm, hq, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSp_le : (Sp.card : Int) ≤ if !s.xp && (s.cp || xp1) then 1 else 0 := by
    by_cases hnb : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre'
    · have hEq : Sp = {F.pCur} := by simp [Sp, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pCur ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp1, rfl⟩ | ⟨_, rfl⟩
      · have hpnbT : F.pCur ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
        simp [hsxp_f, (hcp hpnbT).resolve_right hp_not_pre]
      · simp [hsxp_f, hxp1]
      · rw [dist_comm] at hdxp; exact absurd hdxp (S.hq1_no_proc F.pCur F.hp_mem)
    · have hEq : Sp = ∅ := by simp [Sp, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSqN_le : (SqN.card : Int) ≤ if (if merge_here then s.cq || s.xp else s.xp) || xp1 || xq1 then 1 else 0 := by
    by_cases hnb : S.qNew ∈ openNbPlane M.X T' ∧ S.qNew ∉ pre'
    · have hEq : SqN = {S.qNew} := by simp [SqN, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
      have hq_not_pre : S.qNew ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp1, rfl⟩ | ⟨hxq1, rfl⟩
      · cases hm : merge_here with
        | true =>
          have hqCur : F.qCur = some S.qNew := S.hmerge_eq hm
          have hqnbT : S.qNew ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
          simp [(hcq S.qNew hqCur hqnbT).resolve_right hq_not_pre]
        | false =>
          have hxeq := S.hqNew_nbs hm x (hsub hxT) hdxq
          simp [hxp.mp (hxeq ▸ hxT)]
      · simp [hxp1]
      · simp [hxq1]
    · have hEq : SqN = ∅ := by simp [SqN, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (Ss ∪ (SqO ∪ (Sp ∪ SqN))) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
      · obtain ⟨hvCh1, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
        unfold initStep1Charged at hvCh1
        rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SqN, hvNb, hvp]))))
        · rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sp, hvNb, hvp]))))
          · have hch0_case : v ∈ (if !has_L1 then insOpt F.sCur F.charged else F.charged) →
                v ∈ (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (Ss ∪ (SqO ∪ (Sp ∪ SqN))) := by
              intro hv0
              cases hL : has_L1 with
              | true =>
                simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv0
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv0, hvNotSfl⟩)⟩)
              | false =>
                simp only [hL, Bool.not_false, ↓reduceIte] at hv0
                rcases mem_insOpt.mp hv0 with hsu | hvF
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Ss, hL, hsu, hvNb, hvp]))
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvF, hvNotSfl⟩)⟩)
            cases hm : merge_here with
            | true =>
              simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv2
              exact hch0_case hv2
            | false =>
              simp only [hm, Bool.not_false, ↓reduceIte] at hv2
              rcases mem_insOpt.mp hv2 with hqv | hv0
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SqO, hm, hqv, hvNb, hvp])))
              · exact hch0_case hv0
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) +
      (Ss.card : Int) + (SqO.card : Int) + (Sp.card : Int) + (SqN.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) (Ss ∪ (SqO ∪ (Sp ∪ SqN)))
    have c2 := Finset.card_union_le Ss (SqO ∪ (Sp ∪ SqN))
    have c3 := Finset.card_union_le SqO (Sp ∪ SqN)
    have c4 := Finset.card_union_le Sp SqN
    exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card + Ss.card + SqO.card + Sp.card + SqN.card)
  have hpaid : PrefixPrepay.Paid baseProc pending T' pre' := by
    intro x hx hxbase u hu hdx
    have hxF := hbase hxbase
    have hxT : x ∈ T := by
      rcases (hmem_T' x).mp hx with hx | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hx
      · exact False.elim (S.hp1_fresh.1 hxF)
      · exact False.elim (S.hq1_fresh.1 hxF)
    have hxp : x ≠ F.pCur := by intro he; exact hactive u hu (he ▸ hdx)
    have huT' : u ∉ T' := fun h => Finset.disjoint_left.mp hfresh hu (hT'_sub h)
    have hn : u ∈ openNbPlane M.X (T.erase F.pCur) := Finset.mem_filter.mpr
      ⟨hpending hu, fun h => huT' (hT_sub_T' (Finset.mem_of_mem_erase h)),
        x, Finset.mem_erase.mpr ⟨hxp, hxT⟩, hdx⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hpreSet u (hset hu) hn), huT'⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
    by cases s.ne <;> cases xp1 <;> cases xq1 <;> simp,
    hT'_xp, hT'_xq, fun _ h => (by cases h),
    hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), hpaid, ?_⟩
  simp only [Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_bound : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if xq1 then (q_ext1 : Int) else 0) +
      (if !has_L1 && s.cs then (1 : Int) else 0) +
      (if prev_q_alive && !merge_here && (s.cq || s.xp) then (1 : Int) else 0) +
      (if !s.xp && (s.cp || xp1) then (1 : Int) else 0) +
      (if (if merge_here then s.cq || s.xp else s.xp) || xp1 || xq1 then (1 : Int) else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_bound hWN
  rw [bool_if_mul (!has_L1 && s.cs) W_N,
      bool_if_mul (prev_q_alive && !merge_here && (s.cq || s.xp)) W_N,
      bool_if_mul (!s.xp && (s.cp || xp1)) W_N,
      bool_if_mul ((if merge_here then s.cq || s.xp else s.xp) || xp1 || xq1) W_N]
  linarith

theorem init_pre_from_frontier {M : MinimalCounterexample19_72} {F : Frontier M} {baseProc pending : Finset Plane}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat} {d : DP13}
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1)
    (hd : SoundDP13 F d) (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier baseProc pending (initRunFromFrontier prev_q_alive merge_here has_L1 q_ext1 d) := by
  classical
  apply init_pre_of_entry hd
  intro s ch k sc hreal hgt0 hstep _
  rcases ch with ⟨xp1, xq1⟩
  dsimp only [initRunFromFrontierEntry] at hstep
  have hguard : ((d.get s ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = false := by
    by_contra hg
    have ht : ((d.get s ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = true :=
      Bool.eq_true_of_not_eq_false hg
    simp [ht] at hstep
  simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
  rcases hstep with ⟨hk_eq, hsc_eq⟩
  subst hk_eq; subst hsc_eq
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
  obtain ⟨⟨_, hno_p_p1⟩, hno_p1_q1⟩ := hguard
  exact init_pre_from_frontier_values S hbase hset hpending hactive hfresh
    s (d.get s) xp1 xq1 hreal hno_p_p1 hno_p1_q1

/-- Physical closing of the incoming flank; no new selected vertex is introduced. -/
noncomputable def closeEntryFlank (F : Frontier M) : Frontier M := by
  classical
  exact
    { F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs_eq : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs_eq).1 F.hcharged_sub
      hp_not_ch := by
        cases hs_eq : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun hpu => (F.hs_sub u hs_eq).2.1 (hpu ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        cases hs_eq : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs_eq, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }

def closeEntryState : State13 → State13
  | .empty => .empty
  | .off cp cq _ => .off cp cq false
  | .on cq _ => .on cq false

/-- A realization can close its flank without testing the intermediate score against
`NEG`; the original initialization only tests its input and final scores. -/
theorem realizes_close_entry {F : Frontier M} {s : State13} {v : ℤ}
    (h : F.Realizes s v) :
    (closeEntryFlank F).Realizes (closeEntryState s) (v + if s.cs then W_N else 0) := by
  classical
  let ch' : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  have hdiff_le : ∀ (T pre : Finset Plane) (cs_b : Bool),
      (∀ u, F.sCur = some u → u ∈ openNbPlane M.X T → cs_b = true ∨ u ∈ pre) →
      ((openNbPlane M.X T ∩ (ch' ∪ pre)).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (if cs_b then 1 else 0) := by
    intro T pre cs_b hcs_b
    cases hs_eq : F.sCur with
    | none =>
      have hce : ch' = F.charged := by simp [ch', hs_eq]
      rw [hce]; cases cs_b <;> simp
    | some u =>
      have hce : ch' = insert u F.charged := by simp [ch', hs_eq]
      rw [hce]
      by_cases hu : u ∈ openNbPlane M.X T ∧ u ∉ pre
      · have hct : cs_b = true := (hcs_b u hs_eq hu.1).resolve_right hu.2
        rw [hct]; simp only [↓reduceIte]
        have hsub : openNbPlane M.X T ∩ (insert u F.charged ∪ pre) ⊆ insert u (openNbPlane M.X T ∩ (F.charged ∪ pre)) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
          rcases hv.2 with (rfl | hv2) | hv3
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ hv2⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hv3⟩)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      · have hsub : openNbPlane M.X T ∩ (insert u F.charged ∪ pre) ⊆ openNbPlane M.X T ∩ (F.charged ∪ pre) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hv
          rcases hv.2 with (rfl | hv2) | hv3
          · have hvpre : v ∈ pre := by
              by_contra hn; exact hu ⟨hv.1, hn⟩
            exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hvpre⟩
          · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_left _ hv2⟩
          · exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_union_right _ hv3⟩
        have hc : ((openNbPlane M.X T ∩ (insert u F.charged ∪ pre)).card : Int) ≤
            ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) := by
          exact_mod_cast Finset.card_le_card hsub
        cases cs_b with
        | false => simpa using hc
        | true => simp only [↓reduceIte]; linarith
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hset, hscore⟩ := h
  have hdiff := hdiff_le T pre s.cs hcs
  have he : (closeEntryState s).ne = s.ne ∧ (closeEntryState s).xp = s.xp ∧
      (closeEntryState s).cp = s.cp ∧ (closeEntryState s).cq = s.cq := by
    cases s <;> simp [closeEntryState, State13.ne, State13.xp, State13.cp, State13.cq]
  refine ⟨T, pre, hsub, hpre, hind, ?_, ?_, ?_, ?_, (fun _ hh => by cases hh), hset, ?_⟩
  · simpa only [he.1] using hne
  · simpa only [closeEntryFlank, he.2.1] using hxp
  · simpa only [closeEntryFlank, he.2.2.1] using hcp
  · simpa only [closeEntryFlank, he.2.2.2] using hcq
  · change v + (if s.cs then W_N else 0) ≤
      W_S * (T.card : ℤ) + W_N * ((openNbPlane M.X T ∩ (ch' ∪ pre)).card : ℤ)
    simp only [Frontier.penScorePre, W_N] at hscore ⊢
    cases hsval : s.cs <;> simp only [hsval, ite_true, Bool.false_eq_true, ite_false] at hdiff ⊢ <;> linarith

theorem initValues_close_entry (a b : Bool) (qe : ℕ) (s : State13) (v : ℤ) (x y : Bool) :
    initValues a b false qe (closeEntryState s) (v + if s.cs then W_N else 0) x y =
      initValues a b false qe s v x y := by
  cases s <;> simp [closeEntryState, initValues, State13.ne, State13.xp, State13.cp, State13.cq, State13.cs] <;> rfl

/-- Exact original initialization arithmetic is sound after physically closing the old
flank. Its possible adjacency to `q1` is included in the ordinary `q_ext1` bound. -/
theorem init_pre_closed_entry {F : Frontier M} {baseProc pending : Finset Plane}
    {a b : Bool} {qe : ℕ} {d : DP13}
    (S : RunInitStep (closeEntryFlank F) a b false qe)
    (hd : SoundDP13 F d) (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier baseProc pending
      (initRunFromFrontier a b false qe d) := by
  apply init_pre_of_entry hd
  intro s ch k sc hs _ he _
  rcases ch with ⟨x, y⟩
  have hg : ((d.get s ≤ NEG || (s.xp && x)) || (x && y)) = false := by
    by_contra hn
    have ht := Bool.eq_true_of_not_eq_false hn
    simp [initRunFromFrontierEntry, ht] at he
  have hx : (s.xp && x) = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hg).1).2
  have hy : (x && y) = false := (Bool.or_eq_false_iff.mp hg).2
  have hval : initValues a b false qe s (d.get s) x y = (k, sc) := by
    simpa only [initRunFromFrontierEntry, hg, Bool.false_eq_true, ite_false,
      Option.some.injEq, initValues] using he
  have hx' : ((closeEntryState s).xp && x) = false := by
    have hh : (closeEntryState s).xp = s.xp := by cases s <;> rfl
    rwa [hh]
  have hout := init_pre_from_frontier_values S hbase hset hpending hactive hfresh
    (closeEntryState s) (d.get s + if s.cs then W_N else 0) x y
    (realizes_close_entry hs) hx' hy
  rw [initValues_close_entry, hval] at hout
  exact hout

#print axioms realizes_close_entry
#print axioms initValues_close_entry
#print axioms init_pre_closed_entry

/-- Exact provenance retained by a clean run and exported to corner composition. -/
def MergedProvenance (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (F : RunFrontier M) : Prop :=
  ∀ x, F.tPrev = some x → 2 ≤ m ∧ MergedAt C r (m - 1) ∧ x = mergedApex C r (m - 1)

theorem mergedProvenance_none {m : ℕ} {F : RunFrontier M} (h : F.tPrev = none) :
    MergedProvenance C r m F := by
  intro x hx
  rw [h] at hx
  contradiction

/-- Closing a triple-upper incoming merge or deferring an ordinary merge both preserve
exact apex provenance; no previous frontier provenance hypothesis is needed. -/
theorem mergedProvenance_next {F : RunFrontier M} {baseProc pending : Finset Plane}
    {p : RunColParams} {m : ℕ} (hm : 1 ≤ m)
    (S : PrefixPrepay.ColStep F baseProc pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (ht : ∀ x, S.tCur = some x → MergedAt C r m ∧ x = mergedApex C r m) :
    MergedProvenance C r (m + 1) S.nextFrontier := by
  intro x hx
  change (if p.closeTNow then none else S.tCur) = some x at hx
  cases hc : p.closeTNow with
  | true => simp only [hc, ite_true] at hx; contradiction
  | false =>
    simp only [hc, Bool.false_eq_true, ite_false] at hx
    simpa only [Nat.add_sub_cancel] using And.intro (by omega : 2 ≤ m + 1) (ht x hx)

/-- A left singleton at the first column is charged as one external neighbor.
There is no preceding run column whose left slot could be retained. -/
def effectiveFirst : V10ColState → V10ColState
  | .st1L => .st1X
  | c => c

/-- Only the first column and its one-step memory are renamed. -/
def effectivePrefix (n : ℕ) (s : FrozenState) : FrozenState :=
  match n with
  | 0 => { s with prev := effectiveFirst s.prev }
  | 1 => { s with prevPrev := effectiveFirst s.prevPrev }
  | _ + 2 => s

theorem effectiveFirst_ne_left (c : V10ColState) : effectiveFirst c ≠ .st1L := by
  cases c <;> decide

theorem effectivePrefix_total (n : ℕ) (s : FrozenState) :
    (effectivePrefix n s).total = s.total := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem effectivePrefix_normalize (cap n : ℕ) (s : FrozenState) :
    effectivePrefix n (frozenNormalize cap s) = frozenNormalize cap (effectivePrefix n s) := by
  by_cases h2 : 2 ≤ s.rTele <;> by_cases he : s.rClosed + s.rTele = cap
  all_goals
    cases n with
    | zero => simp [effectivePrefix, frozenNormalize, h2, he]
    | succ n => cases n <;> simp [effectivePrefix, frozenNormalize, h2, he]

theorem effectivePrefix_init (c : V10ColState) :
    effectivePrefix 0 (frozenInit c) = frozenInit (effectiveFirst c) := by
  cases c <;> rfl

theorem effectivePrefix_initial_branches (c d : V10ColState) :
    frozenBranches (effectivePrefix 0 (frozenInit c)) 2 d =
      frozenBranches (frozenInit c) 2 d := by
  cases c <;> cases d <;> rfl

theorem effectivePrefix_initial_compatible (c d : V10ColState) :
    frozenCompatible (effectivePrefix 0 (frozenInit c)) d =
      frozenCompatible (frozenInit c) d := by
  cases c <;> cases d <;> rfl

theorem effectivePrefix_initial_advance (c d : V10ColState) (b : FrozenBranch) :
    frozenAdvance (effectivePrefix 0 (frozenInit c)) 2 d b =
      effectivePrefix 1 (frozenAdvance (frozenInit c) 2 d b) := by
  cases c <;> cases d <;> rfl

theorem effectivePrefix_memory_branches (s : FrozenState) (k : ℕ) (c : V10ColState) :
    frozenBranches (effectivePrefix 1 s) k c = frozenBranches s k c := by
  cases hp : s.prevPrev <;>
    simp [effectivePrefix, effectiveFirst, frozenBranches, frozenEntry, FrozenState.ageStep,
      FrozenState.total, hp]

theorem effectivePrefix_memory_compatible (s : FrozenState) (c : V10ColState) :
    frozenCompatible (effectivePrefix 1 s) c = frozenCompatible s c := rfl

theorem effectivePrefix_memory_advance (s : FrozenState) (k : ℕ) (c : V10ColState)
    (b : FrozenBranch) : frozenAdvance (effectivePrefix 1 s) k c b = frozenAdvance s k c b := rfl

noncomputable def v10EffectiveRawState (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (n : ℕ) : FrozenState := effectivePrefix n (v10RawState C r n)

noncomputable def v10EffectiveState (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (cap n : ℕ) : FrozenState := frozenNormalize cap (v10EffectiveRawState C r n)

noncomputable def v10EffectiveColumn (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ℕ → V10ColState
  | 0 => effectiveFirst (v10ColState C r 1)
  | n + 1 => v10ColState C r (n + 2)

theorem v10_effective_raw_total (n : ℕ) :
    (v10EffectiveRawState C r n).total = (v10RawState C r n).total :=
  effectivePrefix_total n _

theorem v10_effective_raw_concavity (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 3 ≤ intLen C r) :
    ((v10EffectiveRawState C r n).total : ℝ) * (300 * ddeg) ≤ cleanConc C r := by
  rw [v10_effective_raw_total]
  exact v10_full_raw_rdef_le_cleanConc hS n hend

theorem v10_effective_raw_budget (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 3 ≤ intLen C r) : (v10EffectiveRawState C r n).total ≤ hReal C r := by
  rw [v10_effective_raw_total]
  exact v10_full_raw_rdef_le_hReal hS n hend

theorem effectivePrefix_initial_transition {cap : ℕ} {c d : V10ColState}
    {b : FrozenBranch} {s' : FrozenState}
    (h : (b, s') ∈ frozenTransitions cap (frozenInit c) 2 d) :
    (b, effectivePrefix 1 s') ∈ frozenTransitions cap (frozenInit (effectiveFirst c)) 2 d := by
  rw [← effectivePrefix_init]
  unfold frozenTransitions at h ⊢
  rw [effectivePrefix_initial_compatible, effectivePrefix_initial_branches]
  split_ifs at h ⊢ with hc
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    apply List.mem_map.mpr
    refine ⟨a, ?_, ?_⟩
    · apply List.mem_filter.mpr
      obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
      exact ⟨ha, by simpa only [effectivePrefix_initial_advance, effectivePrefix_total] using ht⟩
    · simp only [effectivePrefix_initial_advance, effectivePrefix_normalize]
  · simp at h

theorem effectivePrefix_memory_transition {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) :
    (b, s') ∈ frozenTransitions cap (effectivePrefix 1 s) k c := by
  unfold frozenTransitions
  rw [effectivePrefix_memory_compatible, effectivePrefix_memory_branches]
  simp only [effectivePrefix_memory_advance]
  exact h

theorem v10_effective_state_eq (cap n : ℕ) :
    v10EffectiveState C r cap n = effectivePrefix n (v10ExactState C r cap n) :=
  (effectivePrefix_normalize cap n _).symm

/-- Renaming the first left singleton changes no branch choice or geometric defect budget.
The table-facing initial column now belongs to the five allowed initial states. -/
theorem v10_effective_trace (hS : CleanStrip C r) {cap L : ℕ}
    (hend : L + 3 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    FrozenTrace cap (v10EffectiveColumn C r) (v10EffectiveState C r cap)
      (v10RawBranch C r) L := by
  have h := v10_exact_trace hS hend hcap
  refine ⟨?_, ?_, ?_⟩
  · rw [v10_effective_state_eq, h.initial, effectivePrefix_init]
    rfl
  · rw [v10_effective_state_eq, effectivePrefix_total]
    exact h.initialBudget
  · intro i hi
    have hh := h.step i hi
    rw [v10_effective_state_eq, v10_effective_state_eq]
    cases i with
    | zero =>
      rw [h.initial] at hh ⊢
      simpa only [v10EffectiveColumn, effectivePrefix_init] using
        effectivePrefix_initial_transition hh
    | succ i =>
      cases i with
      | zero => exact effectivePrefix_memory_transition hh
      | succ i => exact hh

theorem v10_effective_state_budget (hS : CleanStrip C r) {cap n : ℕ}
    (hend : n + 3 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    (v10EffectiveState C r cap n).total ≤ hReal C r := by
  rw [v10_effective_state_eq, effectivePrefix_total]
  exact v10_exact_state_budget hS hend hcap

/-- Reachable-table edges for the effective initial state, with the unchanged actual
geometric route at every later column. -/
theorem v10_effective_table_edge (hS : CleanStrip C r) (T : FixPoolTable)
    (ctrlOf : FrozenState → ℕ) {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C r 1)))
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    (ctrlOf (v10EffectiveState C r cap n), ctrlOf (v10EffectiveState C r cap (n + 1)),
      (v10RawBranch C r n).params (v10EffectiveRawState C r n)
        (v10ColState C r (n + 2))) ∈ T.edges := by
  have htrace := v10_effective_trace hS (L := n + 1) (by omega) hcap
  have hre := htrace.reachable allowedFirst hfirst (show n ≤ n + 1 by omega)
  have hh := hcov _ _ hre _ _ _ (htrace.step n (by omega))
  simpa only [v10EffectiveState, v10EffectiveColumn, frozenNormalize_params] using hh

/-- The additional standard-entry contract supplied by the strengthened window invariant.
The window layer supplies canonical ordering, not merely upper-set membership. -/
def SharedEntry (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (F : Frontier M) : Prop :=
  ∀ u, F.sCur = some u → v10ColState C r 1 = .st2 ∧
    u = v10LeftPoint C r 1 ∧ dist (ivQ C r 2) u ≠ 1

theorem SharedEntry.upper (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : Frontier M} (h : SharedEntry C r F) {u : Plane} (hu : F.sCur = some u) :
    u ∈ v10Upper C r 1 := by
  rw [(h u hu).2.1]
  exact v10LeftPoint_mem hS (by omega) hend (by simp [(h u hu).1, V10ColState.hasL])

theorem SharedEntry.none_of_not_two {F : Frontier M} (h : SharedEntry C r F)
    (hc : v10ColState C r 1 ≠ .st2) : F.sCur = none := by
  cases hs : F.sCur with
  | none => rfl
  | some u => exact False.elim (hc (h u hs).1)

theorem SharedEntry.canonical {F : Frontier M} (h : SharedEntry C r F)
    {u : Plane} (hu : F.sCur = some u) : u = v10LeftPoint C r 1 := (h u hu).2.1

theorem SharedEntry.not_merged_point {F : Frontier M} (h : SharedEntry C r F)
    {u : Plane} (hu : F.sCur = some u) : u ≠ mergedApex C r 1 := by
  intro he
  apply (h u hu).2.2
  rw [he]
  exact mergedApex_dist_right C r 1

theorem SharedEntry.not_zero {F : Frontier M} (h : SharedEntry C r F)
    {u : Plane} (hu : F.sCur = some u) : v10ColState C r 1 ≠ .st0 := by
  rw [(h u hu).1]
  decide

theorem SharedEntry.not_single_right {F : Frontier M} (h : SharedEntry C r F)
    {u : Plane} (hu : F.sCur = some u) : v10ColState C r 1 ≠ .st1R := by
  rw [(h u hu).1]
  decide

/-- With two upper neighbors and an actual outgoing merge, the incoming shared point is
forced to be the canonical left point. The unmerged case is deliberately not included. -/
theorem SharedEntry.left_of_two_merged (hS : CleanStrip C r) (hend : 4 ≤ intLen C r)
    {F : Frontier M} (h : SharedEntry C r F) {u : Plane} (hu : F.sCur = some u)
    (hc : v10ColState C r 1 = .st2) (ht : MergedAt C r 1) :
    u = v10LeftPoint C r 1 := by
  classical
  have hU : v10Upper C r 1 = v10SlotSet C r 1 := by
    have he := v10SlotSet_external_card hS (j := 1) (by omega) (by omega)
    simp only [hc, V10ColState.qExt] at he
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp he)) (v10SlotSet_subset hS (by omega) (by omega))
  have hm : u ∈ v10SlotSet C r 1 := hU ▸ h.upper hS (by omega) hu
  rw [v10SlotSet, v10RightSlot_merge hS (by omega) hend ht] at hm
  simp only [v10LeftSlot, hc, V10ColState.hasL, ite_true, insOpt,
    Finset.mem_insert, Finset.notMem_empty, or_false] at hm
  exact hm.resolve_right (h.not_merged_point hu)

/-- Canonical first left slot, after the singleton-left initialization remapping. -/
noncomputable def firstLeftSlot (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Option Plane :=
  if (effectiveFirst (v10ColState C r 1)).hasL then some (v10LeftPoint C r 1) else none

noncomputable def firstSlotSet (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Finset Plane :=
  insOpt (firstLeftSlot C r) (insOpt (v10RightSlot C r 1) ∅)

theorem firstLeftSlot_isSome : (firstLeftSlot C r).isSome =
    (effectiveFirst (v10ColState C r 1)).hasL := by
  unfold firstLeftSlot
  split_ifs <;> simp_all

theorem firstLeftSlot_mem (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {u : Plane} (hu : firstLeftSlot C r = some u) : u ∈ v10Upper C r 1 := by
  have hslot : v10LeftSlot C r 1 = some u := by
    cases hs : v10ColState C r 1 <;>
      simp [firstLeftSlot, v10LeftSlot, hs, effectiveFirst, V10ColState.hasL] at hu ⊢ <;>
      exact hu
  exact v10LeftSlot_mem hS (by omega) hend hslot

theorem firstLeftSlot_shared {F : Frontier M} (h : SharedEntry C r F)
    {u : Plane} (hu : F.sCur = some u) : firstLeftSlot C r = some u := by
  simp [firstLeftSlot, (h u hu).1, effectiveFirst, V10ColState.hasL, (h u hu).2.1]

theorem firstLeftSlot_none_shared {F : Frontier M} (h : SharedEntry C r F)
    (hn : firstLeftSlot C r = none) : F.sCur = none := by
  cases hs : F.sCur with
  | none => rfl
  | some u => have hh := firstLeftSlot_shared h hs; rw [hn] at hh; contradiction

/-- Exact first-column external count, including a remapped left singleton. -/
theorem firstSlotSet_external_card (hS : CleanStrip C r) (hend : 3 ≤ intLen C r) :
    (v10Upper C r 1 \ firstSlotSet C r).card =
      (effectiveFirst (v10ColState C r 1)).qExt := by
  classical
  by_cases hc : v10ColState C r 1 = .st1L
  · have hh := ((v10ColState_st1L_iff 1).mp hc).1
    simpa [firstSlotSet, firstLeftSlot, v10RightSlot, hc, effectiveFirst,
      V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, insOpt] using hh
  · have he : effectiveFirst (v10ColState C r 1) = v10ColState C r 1 := by
      cases hs : v10ColState C r 1 <;> simp_all [effectiveFirst]
    simpa only [firstSlotSet, firstLeftSlot, he, v10SlotSet, v10LeftSlot] using
      v10SlotSet_external_card hS (j := 1) (by omega) hend

/-- The canonical right slot stays reserved while the left slot is removed by init. -/
theorem first_q_charged (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {ch : Finset Plane} (hp : ivP C r 1 ∉ ch) (hp' : ivP C r 2 ∉ ch)
    (hq : ivQ C r 0 ∉ ch) (hq' : ivQ C r 2 ∉ ch)
    (hR : ∀ u, v10RightSlot C r 1 = some u → u ∉ ch) :
    (unitNbs M.X (ivQ C r 1) ∩ (ch \ insOpt (firstLeftSlot C r) ∅)).card ≤
      (effectiveFirst (v10ColState C r 1)).qExt := by
  classical
  rw [← firstSlotSet_external_card hS hend]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
  obtain ⟨hc, hl⟩ := Finset.mem_sdiff.mp hc
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [v10Upper_eq (by omega : 1 ≤ 1)]
    refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
    simp only [Nat.reduceAdd, Nat.sub_self, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact hp hc
    · exact hp' hc
    · exact hq hc
    · exact hq' hc
  · intro hs
    rcases mem_insOpt.mp hs with hs | hs
    · exact hl (mem_insOpt.mpr (Or.inl hs))
    · rcases mem_insOpt.mp hs with hs | hs
      · exact hR u hs hc
      · exact Finset.notMem_empty _ hs

/-- Standard prefix facts used by the canonical initializer. They concern only old
coverage and the four lower vertices; all upper-slot and external-count facts are derived. -/
structure CanonicalEntryPrefix (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (F : Frontier M) : Prop where
  hp : F.pCur = ivP C r 0
  hq : ∀ q, F.qCur = some q → q = ivQ C r 0
  hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
    ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur
  hq0 : F.qCur = none → ivQ C r 0 ∉ F.charged ∧
    ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur
  hq1 : ivQ C r 1 ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r 1) ≠ 1 ∧ x ≠ ivQ C r 1
  hp2 : ivP C r 2 ∉ F.charged
  hq2 : ivQ C r 2 ∉ F.charged
  hright : ∀ u, v10RightSlot C r 1 = some u → u ∉ F.charged
  hpreLeft : Disjoint F.preSet (insOpt (firstLeftSlot C r) ∅)
  hinner : ∀ x ∈ F.proc, x ≠ F.pCur →
    unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ F.preSet

theorem CanonicalEntryPrefix.left_contact (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : Frontier M} (H : CanonicalEntryPrefix C r F) {u : Plane}
    (hu : firstLeftSlot C r = some u) {x : Plane} (hx : x ∈ F.proc)
    (hd : dist x u = 1) : F.sCur = some u ∨ u ∈ F.charged := by
  classical
  have hU := firstLeftSlot_mem hS hend hu
  have hxp : x ≠ F.pCur := by
    intro he
    have hh := (upper_far_p_left hS (j := 1) (k := 0) (by omega) hend (by omega) hU).2.1
    exact hh (by simpa only [he, H.hp] using hd)
  have hh := H.hinner x hx hxp (Finset.mem_filter.mpr ⟨apexUpper_mem_X hU, hd⟩)
  rcases Finset.mem_union.mp hh with hh | hh
  · rcases Finset.mem_union.mp hh with hh | hh
    · exact Or.inr hh
    · have huP : u ≠ F.pCur := H.hp ▸ upper_ne_p hS (by omega) hend (by omega) hU
      have huQ : ∀ q, F.qCur = some q → u ≠ q := by
        intro q hq
        rw [H.hq q hq]
        exact upper_ne_q hS (by omega) hend (by omega) hU
      cases hq : F.qCur <;> cases hs : F.sCur <;>
        simp [Frontier.deferred, hq, hs, huP, huQ] at hh ⊢
      all_goals exact Or.inl hh.symm
  · exact False.elim (Finset.disjoint_left.mp H.hpreLeft hh (mem_insOpt.mpr (Or.inl hu)))

/-- Construct the actual canonical first-column step with the exact effective external
budget. No `RunInitStep` or upper-cardinality bound is supplied by the caller. -/
noncomputable def canonicalInitStep (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : Frontier M} (H : CanonicalEntryPrefix C r F) (hshared : SharedEntry C r F) :
    RunInitStep F F.qCur.isSome F.qCur.isSome
      (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt := by
  classical
  have htri0 := hS.htri 0 (by omega)
  have htri1 := hS.htri 1 (by omega)
  have htri2 := hS.htri 2 (by omega)
  obtain ⟨_, _, hnb1, _, ⟨hqX, hq0X, _⟩, _, _, _, _, _, _, _, _, _, hq01, _⟩ :=
    clean_apex_frame C (deg3Idx C r) 0 (hS.hdeg 1 (by omega) (by omega))
      (hS.hdeg 2 (by omega) (by omega)) htri0 htri1 htri2
  change unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} at hnb1
  have hq0not : ivQ C r 0 ∉ F.charged := by
    cases hq : F.qCur with
    | none => exact (H.hq0 hq).1
    | some q => simpa only [H.hq q hq] using (F.hq_sub q hq).2.2
  have hq1not : ivQ C r 1 ∉ F.proc := fun h => (H.hq1.2 _ h).2 rfl
  have hpq0 : ivP C r 1 ≠ ivQ C r 0 := by
    intro he
    have hd := (ivQ_dists C r 0).2
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  have hpq1 : ivP C r 1 ≠ ivQ C r 1 := by
    intro he
    have hd := (ivQ_dists C r 1).1
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  have hnone : F.qCur.isSome = false → F.qCur = none := by
    cases F.qCur <;> simp
  refine
    { p1 := ivP C r 1
      q1 := ivQ C r 1
      qNew := ivQ C r 0
      r1 := firstLeftSlot C r
      hprevq := rfl
      hmerge_eq := ?_
      hr1_eq := firstLeftSlot_isSome
      hr1_merge_s := ?_
      hp1_X := C.mem_X _
      hq1_X := hqX
      hqNew_X := hq0X
      hp1_fresh := ?_
      hq1_fresh := ?_
      hp1_only_p := H.hp1.2.2
      hq1_no_proc := fun x hx => (H.hq1.2 x hx).1
      hp1_ext := ?_
      hq1_ext := first_q_charged hS hend H.hp1.2.1 H.hp2 hq0not H.hq2 H.hright
      hqOld_not_p1q1 := ?_
      hsCur_not_p1q1 := ?_
      hqNew_nbs := fun hn => (H.hq0 (hnone hn)).2
      hr1_spec := ?_ }
  · intro ht
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ht
    simpa only [H.hq q hq] using hq
  · intro _ u hu
    exact firstLeftSlot_shared hshared hu
  · refine ⟨H.hp1.1, H.hp1.2.1, hpq0, ?_, ?_⟩
    · intro q hq
      rw [H.hq q hq]
      exact hpq0.symm
    · intro u hu
      exact upper_ne_p hS (by omega) hend (by omega) (hshared.upper hS hend hu)
  · refine ⟨hq1not, H.hq1.1, hpq1.symm, hq01.symm, ?_, ?_⟩
    · intro q hq
      rw [H.hq q hq]
      exact hq01
    · intro u hu
      exact (upper_ne_parents (by omega) (hshared.upper hS hend hu)).1
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨huN, huC⟩ := Finset.mem_inter.mp hu
    have hc := (Finset.mem_sdiff.mp huC).1
    change u ∈ unitNbs M.X (ivP C r 1) at huN
    rw [hnb1] at huN
    simp only [Finset.mem_insert, Finset.mem_singleton] at huN
    rcases huN with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (H.hp ▸ hc)
    · exact H.hp2 hc
    · exact hq0not hc
    · exact H.hq1.1 hc
  · intro hn q hq
    rw [hnone hn] at hq
    contradiction
  · intro hn u hu
    have hc := (hshared u hu).1
    simp [hc, effectiveFirst, V10ColState.hasL] at hn
  · intro u hu
    have hU := firstLeftSlot_mem hS hend hu
    have hd : dist (ivQ C r 1) u = 1 := by
      rw [v10Upper_eq (by omega : 1 ≤ 1)] at hU
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU).1).2
    refine ⟨apexUpper_mem_X hU, ?_, ?_⟩
    · simp only [Finset.mem_insert, not_or]
      refine ⟨upper_ne_p hS (by omega) hend (by omega) hU,
        (upper_ne_parents (by omega) hU).1, ?_⟩
      intro hup
      exact (H.hq1.2 u hup).1 (by rw [dist_comm]; exact hd)
    · intro x hx hdx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · have hh := (upper_ne_parents (by omega) hU)
        have hnb : u ∈ unitNbs M.X (ivP C r 1) := Finset.mem_filter.mpr ⟨apexUpper_mem_X hU, hdx⟩
        rw [hnb1] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with he | he | he | he
        · exact False.elim (upper_ne_p hS (by omega) hend (by omega) hU he)
        · exact False.elim (upper_ne_p hS (by omega) hend (by omega) hU he)
        · exact False.elim (upper_ne_q hS (by omega) hend (by omega) hU he)
        · exact False.elim (hh.1 he)
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, H.left_contact hS hend hu hx hdx⟩

/-- Lower-prefix data for M1 entry. The retained canonical flank is not prepaid. -/
structure CanonicalM1EntryPrefix (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (F : M1OutFrontier M) : Prop where
  hp : F.pCur = ivP C r 0
  hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
    ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur
  hq0 : ivQ C r 0 ∉ F.proc ∧ ivQ C r 0 ∉ F.charged ∧
    ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur ∨ F.qLeft = some x
  hq1 : ivQ C r 1 ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r 1) ≠ 1 ∧ x ≠ ivQ C r 1
  hp2 : ivP C r 2 ∉ F.charged
  hq2 : ivQ C r 2 ∉ F.charged
  hright : ∀ u, v10RightSlot C r 1 = some u → u ∉ F.charged
  hqLeft : ∀ q, F.qLeft = some q → q ≠ ivQ C r 0 ∧
    dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1
  hleft : ∀ u, firstLeftSlot C r = some u →
    ∀ x ∈ F.proc, dist x u = 1 → u ∈ F.charged

/-- Exact M1 first-column geometry. The physical bit records possible contact of qB
with the retained flank; a separate score transport reconciles the table bit when needed. -/
noncomputable def canonicalM1InitStep (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : M1OutFrontier M} (H : CanonicalM1EntryPrefix C r F)
    (selected isTwo : Bool) (qb : ℕ)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C r 0) ∩ (F.charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ qb)
    (hcontact : ∀ u, firstLeftSlot C r = some u → dist (ivQ C r 0) u = 1 → isTwo = true) :
    M1RunInitStep F selected (effectiveFirst (v10ColState C r 1)).hasL isTwo
      (effectiveFirst (v10ColState C r 1)).qExt qb := by
  classical
  have htri0 := hS.htri 0 (by omega)
  have htri1 := hS.htri 1 (by omega)
  have htri2 := hS.htri 2 (by omega)
  obtain ⟨_, _, hnb1, _, ⟨hqX, hq0X, _⟩, _, _, _, _, _, _, _, _, _, hq01, _⟩ :=
    clean_apex_frame C (deg3Idx C r) 0 (hS.hdeg 1 (by omega) (by omega))
      (hS.hdeg 2 (by omega) (by omega)) htri0 htri1 htri2
  change unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} at hnb1
  have hq1not : ivQ C r 1 ∉ F.proc := fun h => (H.hq1.2 _ h).2 rfl
  have hpq0 : ivP C r 1 ≠ ivQ C r 0 := by
    intro he
    have hd := (ivQ_dists C r 0).2
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  have hpq1 : ivP C r 1 ≠ ivQ C r 1 := by
    intro he
    have hd := (ivQ_dists C r 1).1
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  have hqLne : ∀ q, F.qLeft = some q → q ≠ ivP C r 1 ∧ q ≠ ivQ C r 1 := by
    intro q hq
    constructor
    · intro he
      exact (H.hqLeft q hq).2.2 (by rw [he, dist_comm]; exact (ivQ_dists C r 1).1)
    · intro he
      exact (H.hqLeft q hq).2.1 (by rw [he]; exact (ivQ_dists C r 1).1)
  refine
    { p1 := ivP C r 1, q1 := ivQ C r 1, qB := ivQ C r 0, r1 := firstLeftSlot C r
      hp1_X := C.mem_X _, hq1_X := hqX, hqB_X := hq0X
      hr1_eq := firstLeftSlot_isSome
      hp1_fresh := ⟨H.hp1.1, H.hp1.2.1, hpq0, fun q hq => (hqLne q hq).1⟩
      hq1_fresh := ⟨hq1not, H.hq1.1, hpq1.symm, hq01.symm, fun q hq => (hqLne q hq).2⟩
      hqB_fresh := ⟨H.hq0.1, H.hq0.2.1, fun q hq => (H.hqLeft q hq).1⟩
      hp1_only_p := H.hp1.2.2
      hp1_ext := ?_
      hp1_no_qL := fun q hq => (H.hqLeft q hq).2.1
      hq1_no_proc := fun x hx => (H.hq1.2 x hx).1
      hq1_ext := first_q_charged hS hend H.hp1.2.1 H.hp2 H.hq0.2.1 H.hq2 H.hright
      hq1_no_qL := fun q hq => (H.hqLeft q hq).2.2
      hqB_only_proc := H.hq0.2.2, hqB_ext := hqb, hr1_spec := ?_ }
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨huN, huC⟩ := Finset.mem_inter.mp hu
    have hc := (Finset.mem_sdiff.mp huC).1
    change u ∈ unitNbs M.X (ivP C r 1) at huN
    rw [hnb1] at huN
    simp only [Finset.mem_insert, Finset.mem_singleton] at huN
    rcases huN with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (H.hp ▸ hc)
    · exact H.hp2 hc
    · exact H.hq0.2.1 hc
    · exact H.hq1.1 hc
  · intro u hu
    have hU := firstLeftSlot_mem hS hend hu
    have hd : dist (ivQ C r 1) u = 1 := by
      rw [v10Upper_eq (by omega : 1 ≤ 1)] at hU
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU).1).2
    refine ⟨apexUpper_mem_X hU, ?_, ?_, hcontact u hu⟩
    · simp only [Finset.mem_insert, not_or]
      refine ⟨upper_ne_p hS (by omega) hend (by omega) hU,
        (upper_ne_parents (by omega) hU).1,
        upper_ne_q hS (by omega) hend (by omega) hU, ?_⟩
      intro hup
      exact (H.hq1.2 u hup).1 (by rw [dist_comm]; exact hd)
    · intro x hx hdx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · have hnb : u ∈ unitNbs M.X (ivP C r 1) := Finset.mem_filter.mpr ⟨apexUpper_mem_X hU, hdx⟩
        rw [hnb1] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with he | he | he | he
        · exact False.elim (upper_ne_p hS (by omega) hend (by omega) hU he)
        · exact False.elim (upper_ne_p hS (by omega) hend (by omega) hU he)
        · exact False.elim (upper_ne_q hS (by omega) hend (by omega) hU he)
        · exact False.elim ((upper_ne_parents (by omega) hU).1 he)
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, H.hleft u hu x hx hdx⟩

/-- Pending upper points may span the entire clean interval. -/
def UpperPending (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (P : Finset Plane) : Prop :=
  ∀ u ∈ P, ∃ j, 1 ≤ j ∧ j + 2 ≤ intLen C r ∧ u ∈ v10Upper C r j

theorem prepayFrontier_inner {F : Frontier M} (P : Finset Plane)
    (h : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ F.preSet) :
    ∀ x ∈ (prepayFrontier F P).proc, x ≠ (prepayFrontier F P).pCur →
      unitNbs M.X x ⊆ (prepayFrontier F P).charged ∪ (prepayFrontier F P).deferred ∪
        (prepayFrontier F P).preSet := by
  classical
  intro x hx hxp u hu
  have hh := h x hx hxp hu
  change u ∈ (F.charged \ P) ∪ F.deferred ∪ (F.preSet ∪ P)
  rcases Finset.mem_union.mp hh with hh | hh
  · rcases Finset.mem_union.mp hh with hh | hh
    · by_cases hp : u ∈ P
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh, hp⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ hh)

/-- The canonical incoming slot is excluded from prepayment; every other old-prefix
contact with a pending upper point is already charged by the original coverage invariant. -/
theorem upperPending_prefix_contact (hS : CleanStrip C r) {F : Frontier M}
    (hcov : FrontierCov C F (deg3Idx C r)) (hpre : F.preSet = ∅)
    (hshared : SharedEntry C r F) {P : Finset Plane} (hP : UpperPending C r P)
    (hL : Disjoint P (insOpt (firstLeftSlot C r) ∅)) :
    ∀ x ∈ F.proc, x ≠ F.pCur → ∀ u ∈ P, dist x u = 1 → u ∈ F.charged := by
  classical
  intro x hx hxp u hu hd
  obtain ⟨j, hj, hend, hU⟩ := hP u hu
  have hh := hcov.hcov_inner x hx hxp (Finset.mem_filter.mpr ⟨apexUpper_mem_X hU, hd⟩)
  rw [hpre, Finset.union_empty] at hh
  rcases Finset.mem_union.mp hh with hh | hh
  · exact hh
  · have hp : F.pCur = ivP C r 0 := by simpa only [ivP, intVert_zero] using hcov.hpCur
    have huP : u ≠ F.pCur := hp ▸ upper_ne_p hS hj hend (by omega) hU
    have huQ : ∀ q, F.qCur = some q → u ≠ q := by
      intro q hq
      obtain ⟨ht, hqe⟩ := hcov.hq_tri q hq
      have he := (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r) ht
        (by simpa only [intVert_zero] using hS.htri 0 (by omega))).1
      rw [hqe, he]
      have hbase : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) = ivQ C r 0 := by
        rw [← intVert_zero C r, next_intVert]
      rw [hbase]
      exact upper_ne_q hS hj hend (by omega) hU
    have huS : ∀ v, F.sCur = some v → u ≠ v := by
      intro v hv he
      exact Finset.disjoint_left.mp hL hu (mem_insOpt.mpr (Or.inl (he ▸ firstLeftSlot_shared hshared hv)))
    cases hq : F.qCur <;> cases hs : F.sCur <;>
      simp [Frontier.deferred, hq, hs, huP, huQ, huS] at hh

/-- The standard window prefix supplies all lower-vertex hypotheses of exact init, after
zero-cost prepayment of a caller-chosen set of future upper points. -/
theorem canonicalEntryPrefix_of_preBody
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {F : Frontier M}
    (hpb : PreBodyStd C nodeGeom r0 rule t F)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (P : Finset Plane)
    (hR : ∀ u, v10RightSlot C (cycShift (numIntervals_pos C) r0 t) 1 = some u → u ∈ P)
    (hL : Disjoint P (insOpt (firstLeftSlot C (cycShift (numIntervals_pos C) r0 t)) ∅)) :
    CanonicalEntryPrefix C (cycShift (numIntervals_pos C) r0 t) (prepayFrontier F P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    rw [ruleBlocks_length]
    by_cases h : rule.la = 1 <;> simp [blockOf, h] <;> omega
  have h0 := intVert_zero C r
  have hn0 : C.poly.next (deg3Idx C r) = intVert C r 1 := by
    rw [← h0]
    exact next_intVert C r 0
  have htri0 := hS.htri 0 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hn
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hn
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 (h0 ▸ htri0)
  have hq0eq : ivQ C r 0 = qInt (C.poly.v (deg3Idx C r))
      (C.poly.v (C.poly.next (deg3Idx C r))) := by
    rw [hn0, ← h0]
  have hp1 := hpb.hpNext_fr
  change C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc ∧ _ at hp1
  rw [hn0] at hp1
  have hq0 := hpb.hqNext_fr ht ht0
  change qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc ∧ _ at hq0
  rw [← hq0eq] at hq0
  have hq1 := hpb.hdeep hb (ivQ_mem_X C r (hS.htri 1 (by omega)))
    (interval_q_rightDeep hg ht hnm1 (by omega : 1 ≤ 1) (by omega) (hS.htri 1 (by omega)))
  have hq2 := hpb.hdeep hb (ivQ_mem_X C r (hS.htri 2 (by omega)))
    (interval_q_rightDeep hg ht hnm1 (by omega : 1 ≤ 2) (by omega) (hS.htri 2 (by omega)))
  have hp2 := hpb.hdeep hb (C.mem_X (intVert C r 2))
    (interval_p_rightDeep hg ht hnm1 (by omega : 2 ≤ 2) (by omega))
  refine
    { hp := by simpa only [prepayFrontier, eraseChargedFrontier, ivP, intVert_zero] using hpb.hcov.hpCur
      hq := ?_
      hp1 := ⟨hp1.1, fun h => hp1.2.1 (Finset.mem_sdiff.mp h).1, hp1.2.2⟩
      hq0 := fun hn => ⟨fun h => (hq0.2 hn).1 (Finset.mem_sdiff.mp h).1, (hq0.2 hn).2⟩
      hq1 := ⟨fun h => hq1.1 (Finset.mem_sdiff.mp h).1, fun x hx => (hq1.2 x hx).2⟩
      hp2 := fun h => hp2.1 (Finset.mem_sdiff.mp h).1
      hq2 := fun h => hq2.1 (Finset.mem_sdiff.mp h).1
      hright := fun u hu hc => (Finset.mem_sdiff.mp hc).2 (hR u hu)
      hpreLeft := by simpa only [prepayFrontier, hpb.hpre_empty, Finset.empty_union] using hL
      hinner := prepayFrontier_inner P hpb.hcov.hcov_inner }
  intro q hq
  obtain ⟨htin, heq⟩ := hpb.hcov.hq_tri q hq
  have hh := (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r) htin
    (h0 ▸ htri0)).1
  exact heq.trans (hh.trans hq0eq.symm)

/-- Exact standard first-column initialization from the prepared window prefix.
The extra shared-flank contract is supplied by the strengthened window invariant. -/
theorem v10_init_fromFrontier_prepaid
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : DPRuleCheck.SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F)
    (P : Finset Plane) (hP : UpperPending C (cycShift (numIntervals_pos C) r0 t) P)
    (hR : ∀ u, v10RightSlot C (cycShift (numIntervals_pos C) r0 t) 1 = some u → u ∈ P)
    (hL : Disjoint P (insOpt (firstLeftSlot C (cycShift (numIntervals_pos C) r0 t)) ∅)) :
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C (cycShift (numIntervals_pos C) r0 t) 1)
        (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) F.proc) ∧
      F1.pPrev = ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.qPrev = ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.rCur = firstLeftSlot C (cycShift (numIntervals_pos C) r0 t) ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
      PrefixPrepay.SoundPool10Pre F1 F.proc P
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt pool) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let H := canonicalEntryPrefix_of_preBody hg ht hnm1 hpb hS hend P hR hL
  let S := canonicalInitStep hS hend H (show SharedEntry C r (prepayFrontier F P) from hshared)
  have hsound := soundPool13_prepayFrontier P hpool
    (upperPending_prefix_contact hS hpb.hcov hpb.hpre_empty hshared hP hL)
  refine ⟨S.nextFrontier, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hPX : P ⊆ M.X := by
    intro u hu
    obtain ⟨_, _, _, hU⟩ := hP u hu
    exact apexUpper_mem_X hU
  have hactive : ∀ u ∈ P, dist (prepayFrontier F P).pCur u ≠ 1 := by
    intro u hu
    obtain ⟨j, hj, hjD, hU⟩ := hP u hu
    have hp : (prepayFrontier F P).pCur = ivP C r 0 := H.hp
    rw [hp]
    exact (upper_far_p_left hS hj hjD (by omega) hU).2.1
  have hfresh : Disjoint P S.nextFrontier.proc := by
    apply Finset.disjoint_left.mpr
    intro u hu hx
    obtain ⟨j, hj, hjD, hU⟩ := hP u hu
    change u ∈ insert (ivP C r 1) (insert (ivQ C r 1) F.proc) at hx
    simp only [Finset.mem_insert] at hx
    rcases hx with he | he | hx
    · exact upper_ne_p hS hj hjD (by omega) hU he
    · exact upper_ne_q hS hj hjD (by omega) hU he
    · exact upper_not_preBody_proc hg ht hnm1 hpb hS hj hjD hU hx
  apply soundPool_paretoMap (leB := DP10.leBool)
    (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
  intro d hd
  exact init_pre_from_frontier S hd (by intro u hu; exact hu)
    (Finset.subset_union_right) hPX hactive hfresh

theorem firstLeft_right_distinct (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {u v : Plane} (hu : firstLeftSlot C r = some u) (hv : v10RightSlot C r 1 = some v) : u ≠ v := by
  classical
  have hL : (effectiveFirst (v10ColState C r 1)).hasL = true := by
    rw [← firstLeftSlot_isSome, hu]
    rfl
  have hL' : (v10ColState C r 1).hasL = true := by
    cases hs : v10ColState C r 1 <;> simp_all [effectiveFirst, V10ColState.hasL]
  have hR : (v10ColState C r 1).hasR = true := by
    rw [← v10RightSlot_isSome, hv]
    rfl
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (j := 1) (by omega) hend
    (v10_positive_of_slot (Or.inl hL'))
  have hlu : A.l = u := by simpa [firstLeftSlot, hL, v10LeftPoint, hA] using hu
  have hsv : A.s = v := by simpa [v10RightSlot, hR, v10RightPoint, hA] using hv
  have hn := A.sl_ne hS hend (v10_both_slots_card hS (j := 1) (by omega) hend hL' hR)
  intro he
  exact hn (hsv.trans (he.symm.trans hlu.symm))

/-- Canonical open slots reserved for prefix prepayment. The actual first left slot
is excluded, including the singleton-left case mapped to an external first-column charge. -/
noncomputable def entryPending (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Finset Plane :=
  (Finset.Icc 1 (intLen C r - 2)).biUnion (fun j => v10SlotSet C r j ∩ v10Upper C r j) \ insOpt (v10LeftSlot C r 1) ∅

theorem entryPending_upper : UpperPending C r (entryPending C r) := by
  classical
  intro u hu
  obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu).1
  have hh := Finset.mem_Icc.mp hj
  exact ⟨j, hh.1, by omega, (Finset.mem_inter.mp hU).2⟩

theorem entryPending_disjoint_left : Disjoint (entryPending C r) (insOpt (firstLeftSlot C r) ∅) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  apply (Finset.mem_sdiff.mp hu).2
  rcases mem_insOpt.mp hv with hv | hv
  · apply mem_insOpt.mpr
    left
    cases hs : v10ColState C r 1 <;>
      simp [firstLeftSlot, v10LeftSlot, hs, effectiveFirst, V10ColState.hasL] at hv ⊢ <;>
      exact hv
  · exact False.elim (Finset.notMem_empty _ hv)

theorem entryPending_right (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {u : Plane} (hu : v10RightSlot C r 1 = some u) : u ∈ entryPending C r := by
  classical
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_inter.mpr ⟨mem_insOpt.mpr (Or.inr (mem_insOpt.mpr (Or.inl hu))),
      v10RightSlot_mem hS (by omega) hend hu⟩⟩, ?_⟩
  intro hh
  rcases mem_insOpt.mp hh with hh | hh
  · have hf : firstLeftSlot C r = some u := by
      cases hs : v10ColState C r 1 <;>
        simp [firstLeftSlot, v10LeftSlot, v10RightSlot, hs, effectiveFirst,
          V10ColState.hasL, V10ColState.hasR] at hh hu ⊢ <;> exact hh
    exact firstLeft_right_distinct hS hend hf hu rfl
  · exact Finset.notMem_empty _ hh

/-- A point shared by two distinct upper columns is a canonical merged slot.
Thus prepaying slots elsewhere never accidentally removes this column's external charge. -/
theorem upper_shared_mem_slots (hS : CleanStrip C r) {j k : ℕ}
    (hj : 1 ≤ j) (hjD : j + 2 ≤ intLen C r) (hk : 1 ≤ k) (hkD : k + 2 ≤ intLen C r)
    (hjk : j ≠ k) {u : Plane} (hu : u ∈ v10Upper C r j) (hv : u ∈ v10Upper C r k) :
    u ∈ v10SlotSet C r j := by
  classical
  by_cases hgap : j + 2 ≤ k
  · exact False.elim (Finset.disjoint_left.mp (upper_disjoint_of_gap hS hj hgap hkD) hu hv)
  by_cases hgap' : k + 2 ≤ j
  · exact False.elim (Finset.disjoint_left.mp (upper_disjoint_of_gap hS hk hgap' hjD) hv hu)
  have hcases : k = j + 1 ∨ j = k + 1 := by omega
  rcases hcases with rfl | rfl
  · have hd := hv
    rw [v10Upper_eq (by omega : 1 ≤ j + 1)] at hd
    have he := (upper_adj_next_iff hS hj hjD hu).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
    have ht : MergedAt C r j := ⟨he ▸ apexUpper_mem_X hu,
      he ▸ upper_ne_p hS hj hjD (by omega) hu⟩
    exact mem_insOpt.mpr (Or.inr (mem_insOpt.mpr (Or.inl
      (by rw [he]; exact v10RightSlot_merge hS hj hkD ht))))
  · have hd := hu
    rw [v10Upper_eq (by omega : 1 ≤ k + 1)] at hd
    have he := (upper_adj_next_iff hS hk hkD hv).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
    have ht : MergedAt C r k := ⟨he ▸ apexUpper_mem_X hv,
      he ▸ upper_ne_p hS hk hkD (by omega) hv⟩
    exact mem_insOpt.mpr (Or.inl (by rw [he]; exact v10LeftSlot_merge hS hjD ht))

theorem entryPending_upper_slots (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane}
    (hp : u ∈ entryPending C r) (hu : u ∈ v10Upper C r j) : u ∈ v10SlotSet C r j := by
  classical
  obtain ⟨k, hk, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hp).1
  obtain ⟨hk1, hkD⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hv, hU⟩ := Finset.mem_inter.mp hv
  by_cases he : j = k
  · simpa only [he] using hv
  · exact upper_shared_mem_slots hS hj hend hk1 (by omega) he hu hU

theorem entryPending_external_disjoint (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) :
    Disjoint (entryPending C r) (v10Upper C r j \ v10SlotSet C r j) := by
  apply Finset.disjoint_left.mpr
  intro u hp hu
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hu
  exact hn (entryPending_upper_slots hS hj hend hp hu)

#print axioms upper_shared_mem_slots
#print axioms entryPending_upper_slots
#print axioms entryPending_external_disjoint

/-- Oracle-free standard first-column initialization with deterministic canonical slots
and deterministic prefix prepayment. The only added window premise is `SharedEntry`. -/
theorem v10_init_fromFrontier_exact
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : DPRuleCheck.SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F) :
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C (cycShift (numIntervals_pos C) r0 t) 1)
        (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) F.proc) ∧
      F1.pPrev = ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.qPrev = ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.rCur = firstLeftSlot C (cycShift (numIntervals_pos C) r0 t) ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
      PrefixPrepay.SoundPool10Pre F1 F.proc (entryPending C (cycShift (numIntervals_pos C) r0 t))
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt pool) :=
  v10_init_fromFrontier_prepaid hg ht hnm1 hpb hpool hS hend hshared _ entryPending_upper
    (fun _ hu => entryPending_right hS hend hu) entryPending_disjoint_left

theorem firstLeftSlot_not_next (hS : CleanStrip C r) (hend : 4 ≤ intLen C r)
    {u : Plane} (hu : firstLeftSlot C r = some u) : dist (ivQ C r 2) u ≠ 1 := by
  have hL : (effectiveFirst (v10ColState C r 1)).hasL = true := by
    rw [← firstLeftSlot_isSome, hu]
    rfl
  have hL' : (v10ColState C r 1).hasL = true := by
    cases hs : v10ColState C r 1 <;> simp_all [effectiveFirst, V10ColState.hasL]
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (j := 1) (by omega) (by omega)
    (v10_positive_of_slot (Or.inl hL'))
  have hlu : A.l = u := by simpa [firstLeftSlot, hL, v10LeftPoint, hA] using hu
  rw [← hlu]
  exact A.left_not_next hS (by omega) hend hL'

theorem firstLeftSlot_not_merged (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r) (hm : MergedAt C r j)
    {u : Plane} (hu : firstLeftSlot C r = some u) : u ≠ mergedApex C r j := by
  intro he
  by_cases hj1 : j = 1
  · subst j
    apply firstLeftSlot_not_next hS hend hu
    rw [he]
    exact mergedApex_dist_right C r 1
  · have hd := (upper_far_q_right hS (j := 1) (k := j + 1) (by omega) (by omega)
        (by omega) (by omega) (firstLeftSlot_mem hS (by omega) hu)).2.1
    apply hd
    rw [he, dist_comm]
    exact mergedApex_dist_right C r j

/-- All selectable merged apices, starting at `t1`, are reserved before column two. -/
noncomputable def firstMergedReserve (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Finset Plane := by
  classical
  exact M.X.filter fun u => ∃ j, 1 ≤ j ∧ j + 3 ≤ intLen C r ∧ MergedAt C r j ∧ u = mergedApex C r j

/-- Full first-column reservation, including the parent exception at `t1`. Open flanks
are prepaid separately and are not misrepresented as selectable reservations. -/
theorem firstMergedReserve_ok (hS : CleanStrip C r) {F : Frontier M} {F1 : RunFrontier M}
    (hproc : F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc))
    (hq : F1.qPrev = ivQ C r 1) (hr : F1.rCur = firstLeftSlot C r)
    (ht : F1.tPrev = none) (hs : F1.sPrev = none) (hrn : F1.rNext = none)
    (hpre : ∀ j, 1 ≤ j → j + 3 ≤ intLen C r → MergedAt C r j →
      ∀ x ∈ F.proc, dist x (mergedApex C r j) ≠ 1 ∧ x ≠ mergedApex C r j)
    (Wx : Finset Plane)
    (hWx : ∀ j, 1 ≤ j → j + 3 ≤ intLen C r → MergedAt C r j →
      ∀ y ∈ Wx, mergedApex C r j ≠ y) :
    ReserveOK C r (intLen C r) 1 Wx F1 (firstMergedReserve C r) := by
  classical
  intro u hu
  obtain ⟨_, j, hj, hjD, hm, rfl⟩ := Finset.mem_filter.mp hu
  have hh := merged_far_firstProc hS hproc hj (by omega) hm (hpre j hj hjD hm)
  refine ⟨hm.1, hh.1, ?_, ?_, ?_, ?_⟩
  · intro hd
    unfold runDeferred at hd
    simp only [Finset.mem_insert, mem_insOpt, Finset.notMem_empty, or_false] at hd
    rcases hd with hp | hq' | ht' | hs' | hr' | hrn'
    · exact hh.1 (hp ▸ F1.hp_mem)
    · exact hh.1 (hq' ▸ F1.hq_mem)
    · rw [ht] at ht'; contradiction
    · rw [hs] at hs'; contradiction
    · rw [hr] at hr'
      exact firstLeftSlot_not_merged hS hj hjD hm hr' rfl
    · rw [hrn] at hrn'; contradiction
  · intro hw
    exact hWx j hj hjD hm _ hw rfl
  · intro hf
    rcases ((mem_runFutureSet_iff C r _ _).mp hf).2 with ⟨k, _, hk, he⟩ | ⟨k, _, hk, he⟩
    · exact merged_ne_p hS (by omega) hm k hk he
    · exact merged_ne_q hS (by omega) hm k hk he
  · intro x hx hxq _
    rcases hh.2 x hx with ⟨_, he⟩ | he
    · exact False.elim (hxq (he.trans hq.symm))
    · exact he.1

/-- The exact standard init also admits every future merged apex as a selectable
reservation, directly from the window prefix and chord certificate. -/
theorem v10_init_fromFrontier_reserved
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true) {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : DPRuleCheck.SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F) :
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C (cycShift (numIntervals_pos C) r0 t) 1)
        (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) F.proc) ∧
      F1.pPrev = ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.qPrev = ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.rCur = firstLeftSlot C (cycShift (numIntervals_pos C) r0 t) ∧
      MergedProvenance C (cycShift (numIntervals_pos C) r0 t) 1 F1 ∧
      ReserveOK C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 (cleanWx C nodeGeom r0 rule t)
        F1 (firstMergedReserve C (cycShift (numIntervals_pos C) r0 t)) ∧
      PrefixPrepay.SoundPool10Pre F1 F.proc (entryPending C (cycShift (numIntervals_pos C) r0 t))
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt pool) := by
  obtain ⟨F1, hp, hP, hQ, hR, hT, hSprev, hRN, hs⟩ :=
    v10_init_fromFrontier_exact hg ht hnm1 hpb hpool hS hend hshared
  refine ⟨F1, hp, hP, hQ, hR, mergedProvenance_none hT, ?_, hs⟩
  apply firstMergedReserve_ok hS hp hQ hR hT hSprev hRN
  · intro j hj hjD hm x hx
    exact ((merged_far_preBody hg ht hnm1 hhasT hpb hS hj (by omega) hm).2 x hx).2
  · intro j _ hjD hm y hy
    exact (merged_far_cleanWx hg hcf ht hnm1 hhasT hS j hjD hm y hy).2

/-- An upper point adjacent to a closed M1-prefix vertex has already been charged.
The qLeft exception is excluded by separation from the upper point's parent apex. -/
theorem m1_upper_prefix_contact (hS : CleanStrip C r) {F : M1OutFrontier M}
    (hcov : M1OutCov C F (deg3Idx C r)) {j : ℕ} (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r)
    (hqL : ∀ q, F.qLeft = some q → dist (ivQ C r j) q ≠ 1)
    {u : Plane} (hu : u ∈ v10Upper C r j) {x : Plane} (hx : x ∈ F.proc)
    (hd : dist x u = 1) : u ∈ F.charged := by
  classical
  have hp : F.pCur = ivP C r 0 := by simpa only [ivP, intVert_zero] using hcov.hpCur
  have hpu := (upper_far_p_left hS hj hend (by omega : 0 < j) hu).2.1
  have hxp : x ≠ F.pCur := by intro he; exact hpu (by simpa only [he, hp] using hd)
  have hne : u ≠ F.pCur := hp ▸ upper_ne_p hS hj hend (by omega) hu
  have hq : F.qLeft ≠ some u := by
    intro he
    have hu' := hu
    rw [v10Upper_eq hj] at hu'
    exact hqL u he (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu').1).2
  have hh := hcov.hcov_inner x hx hxp (Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, hd⟩)
  rcases Finset.mem_union.mp hh with hh | hh
  · rcases Finset.mem_insert.mp hh with hh | hh
    · exact False.elim (hne hh)
    · exact (mem_insOpt.mp hh).resolve_left hq
  · exact False.elim (hpu (by simpa only [hp] using (Finset.mem_filter.mp hh).2))

/-- Window-independent lower data suffice to construct the prepaid M1 prefix; all
upper-point facts are proved from the clean strip and the original M1 coverage. -/
theorem canonicalM1EntryPrefix_prepaid (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : M1OutFrontier M} (hcov : M1OutCov C F (deg3Idx C r))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧ ivQ C r 0 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hp2 : ivP C r 2 ∉ F.charged)
    (hdeepQ : ∀ j, 1 ≤ j → j < intLen C r →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hqL : ∀ q, F.qLeft = some q → q ≠ ivQ C r 0 ∧ dist (ivP C r 1) q ≠ 1 ∧
      ∀ j, 1 ≤ j → j < intLen C r → dist (ivQ C r j) q ≠ 1) :
    CanonicalM1EntryPrefix C r (prepayM1Frontier F (entryPending C r)) ∧
    (∀ x ∈ F.proc, x ≠ F.pCur → ∀ u ∈ entryPending C r, dist x u = 1 → u ∈ F.charged) := by
  classical
  have hp : F.pCur = ivP C r 0 := by simpa only [ivP, intVert_zero] using hcov.hpCur
  refine ⟨?_, ?_⟩
  · refine ⟨hp, ⟨hp1.1, fun h => hp1.2.1 (Finset.mem_sdiff.mp h).1, hp1.2.2⟩,
      ⟨hq0.1, fun h => hq0.2.1 (Finset.mem_sdiff.mp h).1, hq0.2.2⟩,
      ⟨fun h => (hdeepQ 1 (by omega) (by omega)).1 (Finset.mem_sdiff.mp h).1,
        (hdeepQ 1 (by omega) (by omega)).2⟩,
      fun h => hp2 (Finset.mem_sdiff.mp h).1,
      fun h => (hdeepQ 2 (by omega) (by omega)).1 (Finset.mem_sdiff.mp h).1,
      ?_, fun q hq => ⟨(hqL q hq).1, (hqL q hq).2.1, (hqL q hq).2.2 1 (by omega) (by omega)⟩,
      ?_⟩
    · intro u hu hc
      exact (Finset.mem_sdiff.mp hc).2 (entryPending_right hS hend hu)
    · intro u hu x hx hd
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact m1_upper_prefix_contact hS hcov (by omega) hend
          (fun q hq => (hqL q hq).2.2 1 (by omega) (by omega))
          (firstLeftSlot_mem hS hend hu) hx hd
      · intro hh
        exact Finset.disjoint_left.mp (entryPending_disjoint_left (C := C) (r := r)) hh
          (mem_insOpt.mpr (Or.inl hu))
  · intro x hx _ u hu hd
    obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hu
    exact m1_upper_prefix_contact hS hcov hj hjD
      (fun q hq => (hqL q hq).2.2 j hj (by omega)) hU hx hd

/-- The charged part of the boundary apex's neighborhood lies in its actual external set. -/
theorem m1_first_boundary_charged_subset {F : M1OutFrontier M}
    (H : CanonicalM1EntryPrefix C r F) :
    unitNbs M.X (ivQ C r 0) ∩ (F.charged \ insOpt (firstLeftSlot C r) ∅) ⊆
      unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1} := by
  classical
  intro u hu
  obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
  have hc := (Finset.mem_sdiff.mp hc).1
  refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl | rfl)
  · exact F.hp_not_ch (H.hp ▸ hc)
  · exact H.hp1.2.1 hc
  · exact H.hq1.1 hc

/-- Retaining a boundary-adjacent left flank saves one external charge. -/
theorem m1_first_boundary_left_discount (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : M1OutFrontier M} (H : CanonicalM1EntryPrefix C r F) {u : Plane}
    (hu : firstLeftSlot C r = some u) (hadj : dist (ivQ C r 0) u = 1) :
    (unitNbs M.X (ivQ C r 0) ∩ (F.charged \ insOpt (firstLeftSlot C r) ∅)).card + 1 ≤
      (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card := by
  classical
  let E := unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}
  have hU := firstLeftSlot_mem hS hend hu
  have huE : u ∈ E := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨apexUpper_mem_X hU, hadj⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (he | he | he)
    · exact upper_ne_p hS (by omega) hend (by omega) hU he
    · exact upper_ne_p hS (by omega) hend (by omega) hU he
    · exact (upper_ne_parents (by omega) hU).1 he
  have hs : unitNbs M.X (ivQ C r 0) ∩ (F.charged \ insOpt (firstLeftSlot C r) ∅) ⊆ E.erase u := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, m1_first_boundary_charged_subset H hx⟩
    intro he
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
      (mem_insOpt.mpr (Or.inl (he ▸ hu)))
  have hc := Finset.card_le_card hs
  have he := Finset.card_erase_add_one huE
  change _ ≤ E.card
  omega

/-- Prefix prepayment survives any finite extension whose new selected vertices lie
outside the original prefix. This applies to both branches of M1 entry. -/
theorem paid_from_preSet {base pending preSet T T' pre pre' : Finset Plane} {p : Plane}
    (hset : pending ⊆ preSet) (hX : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist p u ≠ 1)
    (hpreSet : ∀ u ∈ preSet, u ∈ openNbPlane M.X (T.erase p) → u ∈ pre)
    (hsub : T ⊆ T') (hpre : pre \ T' ⊆ pre')
    (hfresh : Disjoint pending T')
    (hback : ∀ x ∈ T', x ∈ base → x ∈ T) : PrefixPrepay.Paid base pending T' pre' := by
  classical
  intro x hx hxbase u hu hdx
  have hxT := hback x hx hxbase
  have hxp : x ≠ p := by intro he; exact hactive u hu (he ▸ hdx)
  have huT' : u ∉ T' := fun h => Finset.disjoint_left.mp hfresh hu h
  apply hpre
  refine Finset.mem_sdiff.mpr ⟨hpreSet u (hset hu) ?_, huT'⟩
  exact Finset.mem_filter.mpr ⟨hX hu, fun h => huT' (hsub (Finset.mem_of_mem_erase h)),
    x, Finset.mem_erase.mpr ⟨hxp, hxT⟩, hdx⟩

theorem init_m1_pre_of_entry {M : MinimalCounterexample19_72}
    {F : M1OutFrontier M} {F' : RunFrontier M} {baseProc pending : Finset Plane}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat} {d : DP14}
    (hd : SoundM1Out F d)
    (hentry : ∀ s ch k sc,
      F.Realizes s (d.get s) →
      NEG < sc →
      initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s (d.get s) ch = some (k, sc) →
      ch ∈ m1Step1Choices →
      PrefixPrepay.RealizesPre F' baseProc pending k sc) :
    PrefixPrepay.SoundDP10Pre F' baseProc pending (initRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext d) := by
  have hinner : ∀ (s : M1State) (chs : List (Option (Bool × Bool))) (acc : DP10),
      (∀ c ∈ chs, c ∈ m1Step1Choices) →
      PrefixPrepay.SoundDP10Pre F' baseProc pending acc →
      PrefixPrepay.SoundDP10Pre F' baseProc pending (chs.foldl (fun a ch =>
        match initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s (d.get s) ch with
        | none => a
        | some (k, sc) => DP10.insertMax k sc a) acc) := by
    intro s chs
    induction chs with
    | nil => intro acc _ hacc; exact hacc
    | cons ch tl ih =>
      intro acc hsub hacc
      simp only [List.foldl_cons]
      apply ih _ (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
      cases heq : initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s (d.get s) ch with
      | none => exact hacc
      | some p =>
        rcases p with ⟨k, sc⟩
        apply PrefixPrepay.SoundDP10Pre.insertMax hacc
        intro hgt
        have hgt0 : NEG < d.get s := by
          by_contra hle; push Not at hle
          cases ch with
          | none => simp [initRunFromM1Entry, hle] at heq
          | some pq => simp [initRunFromM1Entry, hle] at heq
        exact hentry s ch k sc (hd s hgt0) hgt heq (hsub ch (List.mem_cons_self ..))
  have houter : ∀ (ss : List M1State) (acc : DP10),
      PrefixPrepay.SoundDP10Pre F' baseProc pending acc →
      PrefixPrepay.SoundDP10Pre F' baseProc pending (ss.foldl (fun acc s =>
        m1Step1Choices.foldl (fun a ch =>
          match initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s (d.get s) ch with
          | none => a
          | some (k, sc) => DP10.insertMax k sc a) acc) acc) := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (hinner s m1Step1Choices acc (fun _ h => h) hacc)
  exact houter M1State.all [] (fun _ h => by cases h)

theorem init_pre_from_m1_entry {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {baseProc pending : Finset Plane}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat}
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext)
    (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc)
    (s : M1State) (v : ℤ) (ch : Option (Bool × Bool)) (k : State10) (sc : ℤ)
    (hreal : F.Realizes s v)
    (hstep : initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s v ch = some (k, sc)) :
    PrefixPrepay.RealizesPre S.nextFrontier baseProc pending k sc := by
  classical
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hunp, hpreSet, hsc⟩ := hreal
  let Sfl : Finset Plane := insOpt S.r1 ∅
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  cases ch with
  | some pq =>
    rcases pq with ⟨xp1, xq1⟩
    dsimp only [initRunFromM1Entry] at hstep
    have hguard : ((v ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = false := by
      by_contra hg
      have ht : ((v ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = true := Bool.eq_true_of_not_eq_false hg
      simp [ht] at hstep
    simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hk_eq, hsc_eq⟩
    subst hk_eq; subst hsc_eq
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
    obtain ⟨⟨_, hno_p_p1⟩, hno_p1_q1⟩ := hguard
    let Ap : Finset Plane := if xp1 then {S.p1} else ∅
    let Aq : Finset Plane := if xq1 then {S.q1} else ∅
    let T' : Finset Plane := T ∪ (Ap ∪ Aq)
    let pre' : Finset Plane := pre_sw \ T'
    have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
    have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
      intro v hv; rw [Finset.mem_sdiff] at hv
      obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
      exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
    have hmem_T' : ∀ x, x ∈ T' ↔ x ∈ T ∨ (xp1 = true ∧ x = S.p1) ∨ (xq1 = true ∧ x = S.q1) := by
      intro x; simp only [T', Ap, Aq, Finset.mem_union]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · cases hp : xp1 <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
        · cases hq : xq1 <;> simp [hq] at h; exact Or.inr (Or.inr ⟨rfl, h⟩)
      · rintro (h | ⟨hp, rfl⟩ | ⟨hq, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simp [hp]))
        · exact Or.inr (Or.inr (by simp [hq]))
    have hT'_sub : T' ⊆ S.nextFrontier.proc := by
      intro x hx
      rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hT'_ind : IsIndepPlane T' := by
      intro x hx y hy hxy hd1
      rcases (hmem_T' x).mp hx with hxT | ⟨hxp1, rfl⟩ | ⟨hxq1, rfl⟩ <;>
        rcases (hmem_T' y).mp hy with hyT | ⟨hyp1, rfl⟩ | ⟨hyq1, rfl⟩
      · exact hind hxT hyT hxy hd1
      · have hsxp := hxp.mp ((S.hp1_only_p x (hsub hxT) hd1) ▸ hxT); simp [hsxp, hyp1] at hno_p_p1
      · exact S.hq1_no_proc x (hsub hxT) hd1
      · rw [dist_comm] at hd1
        have hsxp := hxp.mp ((S.hp1_only_p y (hsub hyT) hd1) ▸ hyT); simp [hsxp, hxp1] at hno_p_p1
      · exact hxy rfl
      · simp [hxp1, hyq1] at hno_p1_q1
      · rw [dist_comm] at hd1; exact S.hq1_no_proc y (hsub hyT) hd1
      · simp [hyp1, hxq1] at hno_p1_q1
      · exact hxy rfl
    have hT'_ne : (s.ne || xp1 || xq1) = true → T'.Nonempty := by
      intro h
      by_cases h1 : s.ne = true
      · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
      · by_cases h2 : xp1 = true
        · exact ⟨S.p1, (hmem_T' S.p1).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
        · have h3 : xq1 = true := by cases h1' : s.ne <;> cases h2' : xp1 <;> cases h3' : xq1 <;> simp_all
          exact ⟨S.q1, (hmem_T' S.q1).mpr (Or.inr (Or.inr ⟨h3, rfl⟩))⟩
    have hT'_xp : S.p1 ∈ T' ↔ xp1 = true := by
      rw [hmem_T']; constructor
      · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩)
        · exact absurd (hsub hT) S.hp1_fresh.1
        · exact h
        · exact absurd hne'.symm S.hq1_fresh.2.2.1
      · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
    have hT'_xq : S.q1 ∈ T' ↔ xq1 = true := by
      rw [hmem_T']; constructor
      · rintro (hT | ⟨_, hne'⟩ | ⟨h, _⟩)
        · exact absurd (hsub hT) S.hq1_fresh.1
        · exact absurd hne' S.hq1_fresh.2.2.1
        · exact h
      · intro h; exact Or.inr (Or.inr ⟨h, rfl⟩)
    have hT'_cp : S.p1 ∈ openNbPlane M.X T' → (s.xp || xq1) = true ∨ S.p1 ∈ pre' := by
      intro hnb; left
      obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩
      · simp [hxp.mp ((S.hp1_only_p x (hsub hxT) hd1) ▸ hxT)]
      · simp at hd1
      · simp [hxq]
    have hT'_cq : S.q1 ∈ openNbPlane M.X T' → xp1 = true ∨ S.q1 ∈ pre' := by
      intro hnb; left
      obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp1, rfl⟩ | ⟨_, rfl⟩
      · exact absurd hd1 (S.hq1_no_proc x (hsub hxT))
      · exact hxp1
      · simp at hd1
    have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → (has_L1 && xq1) = true ∨ r ∈ pre' := by
      intro r hr hnb
      have hL1 : has_L1 = true := by rw [← S.hr1_eq, hr]; rfl
      obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
      have hx_in : x ∈ insert S.p1 (insert S.q1 F.proc) := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub h))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases (S.hr1_spec r hr).2.2.1 x hx_in hd1 with rfl | ⟨hxP, hrCh⟩
      · left; simp [hL1, hT'_xq.mp hxT']
      · right
        have hxT : x ∈ T := by
          rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩
          · exact h
          · exact absurd (heq ▸ hxP) S.hp1_fresh.1
          · exact absurd (heq ▸ hxP) S.hq1_fresh.1
        have hrnbT : r ∈ openNbPlane M.X T :=
          Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
        have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, hrSfl⟩⟩), hr_not_T'⟩
    have hdisj_TA : Disjoint T (Ap ∪ Aq) := by
      rw [Finset.disjoint_left]; intro x hxT hxA
      simp only [Ap, Aq, Finset.mem_union] at hxA
      rcases hxA with h | h
      · cases hp : xp1 <;> simp [hp] at h; exact S.hp1_fresh.1 (h ▸ hsub hxT)
      · cases hq : xq1 <;> simp [hq] at h; exact S.hq1_fresh.1 (h ▸ hsub hxT)
    have hdisj_pq : Disjoint Ap Aq := by
      rw [Finset.disjoint_left]; intro x h1 h2
      cases hp : xp1 <;> simp [Ap, hp] at h1
      cases hq : xq1 <;> simp [Aq, hq] at h2
      exact S.hq1_fresh.2.2.1 (h2.symm.trans h1)
    have hT'_card : (T'.card : Int) = (T.card : Int) + ((if xp1 then (1 : Int) else 0) + (if xq1 then 1 else 0)) := by
      have c1 := Finset.card_union_of_disjoint hdisj_TA
      have c2 := Finset.card_union_of_disjoint hdisj_pq
      have hAp : (Ap.card : Int) = if xp1 then 1 else 0 := by cases xp1 <;> simp [Ap]
      have hAq : (Aq.card : Int) = if xq1 then 1 else 0 := by cases xq1 <;> simp [Aq]
      have hc : T'.card = T.card + Ap.card + Aq.card := by dsimp only [T']; rw [c1, c2]; omega
      have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aq.card : Int) := by exact_mod_cast hc
      linarith
    let C0 : Finset Plane := openNbPlane M.X T ∩ (insOpt F.qLeft F.charged ∪ pre)
    let Eq1 : Finset Plane := if xq1 then unitNbs M.X S.q1 ∩ ch_sw else ∅
    let Sp : Finset Plane := if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then {F.pCur} else ∅
    let SqB : Finset Plane := if S.qB ∈ openNbPlane M.X T' ∧ S.qB ∉ pre' then {S.qB} else ∅
    have hpre_sw_in_C0 : ∀ v ∈ pre_sw, v ∈ C0 := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvP | hvS
      · exact Finset.mem_inter.mpr ⟨hpre hvP, Finset.mem_union_right _ hvP⟩
      · obtain ⟨hvNb, hvCS⟩ := Finset.mem_inter.mp hvS
        exact Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ (mem_insOpt.mpr (Or.inr (Finset.mem_inter.mp hvCS).1))⟩
    have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆ C0 ∪ (Eq1 ∪ (Sp ∪ SqB)) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · by_cases hvp : v ∈ pre'
        · exact Finset.mem_union_left _ (hpre_sw_in_C0 v (Finset.mem_sdiff.mp hvp).1)
        · obtain ⟨hvCh1, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
          rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SqB, hvNb, hvp])))
          · rcases Finset.mem_insert.mp hv1 with rfl | hvIns
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sp, hvNb, hvp])))
            · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
              rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvIns⟩)
              · rcases mem_insOpt.mp hvIns with hqv | hvOld
                · exact absurd hdxv (S.hp1_no_qL v hqv)
                · have hm : v ∈ unitNbs M.X S.p1 ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩
                  rw [S.hp1_ext] at hm; cases hm
              · rcases mem_insOpt.mp hvIns with hqv | hvOld
                · exact absurd hdxv (S.hq1_no_qL v hqv)
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                    simp only [Eq1, hxq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                    exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩))
      · exact Finset.mem_union_left _ (hpre_sw_in_C0 v (Finset.mem_sdiff.mp hvPre').1)
    have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
    have hEq1_le : (Eq1.card : Int) ≤ if xq1 then (q_ext1 : Int) else 0 := by
      cases hq : xq1 <;> simp [Eq1, hq]; exact_mod_cast S.hq1_ext
    have hSp_le : (Sp.card : Int) ≤ if !s.xp && (s.cp || xp1) then 1 else 0 := by
      by_cases hnb : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre'
      · have hEq : Sp = {F.pCur} := by simp [Sp, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
        have hp_not_pre : F.pCur ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
        have hsxp_f : s.xp = false := by
          cases h : s.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
        rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp1, rfl⟩ | ⟨_, rfl⟩
        · have hpnbT : F.pCur ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
          simp [hsxp_f, (hcp hpnbT).resolve_right hp_not_pre]
        · simp [hsxp_f, hxp1]
        · rw [dist_comm] at hdxp; exact absurd hdxp (S.hq1_no_proc F.pCur F.hp_mem)
      · have hEq : Sp = ∅ := by simp [Sp, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    have hSqB_le : (SqB.card : Int) ≤ if s.xp || s.cs || xp1 || xq1 then 1 else 0 := by
      by_cases hnb : S.qB ∈ openNbPlane M.X T' ∧ S.qB ∉ pre'
      · have hEq : SqB = {S.qB} := by simp [SqB, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨_, _, x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
        rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp1, rfl⟩ | ⟨hxq1, rfl⟩
        · rcases S.hqB_only_proc x (hsub hxT) hdxq with rfl | hqx
          · simp [hxp.mp hxT]
          · simp [(hqT x hqx).mp hxT]
        · simp [hxp1]
        · simp [hxq1]
      · have hEq : SqB = ∅ := by simp [SqB, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    have hC0_le := F.card_insOpt_le hqT hunp
    have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
        (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) +
        (if xq1 then (q_ext1 : Int) else 0) +
        (if !s.xp && (s.cp || xp1) then 1 else 0) +
        (if s.xp || s.cs || xp1 || xq1 then 1 else 0) := by
      have c0 := Finset.card_le_card hsub_all
      have c1 := Finset.card_union_le C0 (Eq1 ∪ (Sp ∪ SqB))
      have c2 := Finset.card_union_le Eq1 (Sp ∪ SqB)
      have c3 := Finset.card_union_le Sp SqB
      have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
          (C0.card : Int) + (Eq1.card : Int) + (Sp.card : Int) + (SqB.card : Int) := by
        exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
          C0.card + Eq1.card + Sp.card + SqB.card)
      linarith
    have hpaid : PrefixPrepay.Paid baseProc pending T' pre' := by
      apply paid_from_preSet hset hpending hactive hpreSet hT_sub_T'
        (fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1,
          (Finset.mem_sdiff.mp h).2⟩) (Finset.disjoint_left.mpr
            (fun _ hu hx => Finset.disjoint_left.mp hfresh hu (hT'_sub hx)))
      intro x hx hxb
      rcases (hmem_T' x).mp hx with hx | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hx
      · exact False.elim (S.hp1_fresh.1 (hbase hxb))
      · exact False.elim (S.hq1_fresh.1 (hbase hxb))
    refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
      by cases s.ne <;> cases xp1 <;> cases xq1 <;> simp,
      hT'_xp, hT'_xq, fun _ h => (by cases h),
      hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), hpaid, ?_⟩
    simp only [RunFrontier.penScorePre]
    have hWN : W_N ≤ 0 := by decide
    have hm := mul_le_mul_of_nonpos_left hcard_all hWN
    rw [bool_if_mul (!s.xp && (s.cp || xp1)) W_N,
        bool_if_mul (s.xp || s.cs || xp1 || xq1) W_N]
    linarith
  | none =>
    dsimp only [initRunFromM1Entry] at hstep
    have hguard : (((v ≤ NEG || !in_m1_sel) || s.cs) || s.xp) = false := by
      by_contra hg
      have ht := Bool.eq_true_of_not_eq_false hg
      simp [ht] at hstep
    simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hk_eq, hsc_eq⟩
    subst hk_eq; subst hsc_eq
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hguard
    obtain ⟨⟨⟨_, hin_t⟩, hcs_f⟩, hxp_f⟩ := hguard
    let T' : Finset Plane := insert S.qB T
    let pre' : Finset Plane := pre_sw \ T'
    have hT_sub_T' : T ⊆ T' := Finset.subset_insert _ _
    have hqB_not_T : S.qB ∉ T := fun h => S.hqB_fresh.1 (hsub h)
    have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
      intro v hv; rw [Finset.mem_sdiff] at hv
      obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
      exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
    have hT'_sub : T' ⊆ S.nextFrontier.proc :=
      Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        (hsub.trans (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))))
    have hT'_ind : IsIndepPlane T' := by
      intro x hx y hy hxy hd1
      simp only [T', Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact hxy rfl
      · rcases S.hqB_only_proc y (hsub hyT) (by rw [dist_comm]; exact hd1) with rfl | hqy
        · have := hxp.mp hyT; simp [hxp_f] at this
        · have := (hqT y hqy).mp hyT; simp [hcs_f] at this
      · rcases S.hqB_only_proc x (hsub hxT) hd1 with rfl | hqx
        · have := hxp.mp hxT; simp [hxp_f] at this
        · have := (hqT x hqx).mp hxT; simp [hcs_f] at this
      · exact hind hxT hyT hxy hd1
    have hT'_xp : S.p1 ∈ T' ↔ false = true := by
      simp only [T', Finset.mem_insert, Bool.false_eq_true, iff_false]; push Not
      exact ⟨S.hp1_fresh.2.2.1, fun h => S.hp1_fresh.1 (hsub h)⟩
    have hT'_xq : S.q1 ∈ T' ↔ false = true := by
      simp only [T', Finset.mem_insert, Bool.false_eq_true, iff_false]; push Not
      exact ⟨S.hq1_fresh.2.2.2.1, fun h => S.hq1_fresh.1 (hsub h)⟩
    have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → st1_is_2 = true ∨ r ∈ pre' := by
      intro r hr hnb
      obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
      rcases Finset.mem_insert.mp hxT' with rfl | hxT
      · exact Or.inl ((S.hr1_spec r hr).2.2.2 hd1)
      · have hx_in : x ∈ insert S.p1 (insert S.q1 F.proc) :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))
        rcases (S.hr1_spec r hr).2.2.1 x hx_in hd1 with rfl | ⟨_, hrCh⟩
        · exact absurd (hsub hxT) S.hq1_fresh.1
        · right
          have hrnbT : r ∈ openNbPlane M.X T :=
            Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
          have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, hrSfl⟩⟩), hr_not_T'⟩
    let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
    let EqB : Finset Plane := unitNbs M.X S.qB ∩ ch_sw
    let QL : Finset Plane := F.qLeft.elim ∅ (fun q => {q})
    have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆ C0 ∪ (EqB ∪ ({F.pCur} ∪ QL)) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · obtain ⟨hvCh1, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
        rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
        · exact absurd (Finset.mem_insert_self S.qB T) (Finset.mem_filter.mp hvNb).2.1
        · rcases Finset.mem_insert.mp hv1 with rfl | hvIns
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
          · rcases mem_insOpt.mp hvIns with hqv | hvOld
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [QL, hqv])))
            · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
              rcases Finset.mem_insert.mp hxT' with rfl | hxT
              · exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩))
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
      · have hvPreSw : v ∈ pre_sw := (Finset.mem_sdiff.mp hvPre').1
        rcases Finset.mem_union.mp hvPreSw with hvPre | hvSw
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
        · obtain ⟨hvNbT, hvCS⟩ := Finset.mem_inter.mp hvSw
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNbT, Finset.mem_union_left _ (Finset.mem_inter.mp hvCS).1⟩)
    have hQL_le : (QL.card : Int) ≤
        (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) + (if s.cq then 1 else 0) := by
      rw [hcs_f]
      cases hq : F.qLeft <;> cases hcq : s.cq <;> simp [QL, hq]
    have hEqB_le : (EqB.card : Int) ≤ (qb_ext : Int) := by exact_mod_cast S.hqB_ext hin_t
    have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
        (if !s.cq && !s.cs && F.qLeft.isSome then (1 : Int) else 0) +
        (qb_ext : Int) + 1 + (if s.cq then 1 else 0) := by
      have c0 := Finset.card_le_card hsub_all
      have c1 := Finset.card_union_le C0 (EqB ∪ ({F.pCur} ∪ QL))
      have c2 := Finset.card_union_le EqB ({F.pCur} ∪ QL)
      have c3 := Finset.card_union_le ({F.pCur} : Finset Plane) QL
      have hp1 : ({F.pCur} : Finset Plane).card = 1 := Finset.card_singleton _
      have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
          (C0.card : Int) + (EqB.card : Int) + 1 + (QL.card : Int) := by
        exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
          C0.card + EqB.card + 1 + QL.card)
      linarith
    have hT'_card : (T'.card : Int) = (T.card : Int) + 1 := by
      simp [T', Finset.card_insert_of_notMem hqB_not_T]
    have hpaid : PrefixPrepay.Paid baseProc pending T' pre' := by
      apply paid_from_preSet hset hpending hactive hpreSet hT_sub_T'
        (fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1,
          (Finset.mem_sdiff.mp h).2⟩) (Finset.disjoint_left.mpr
            (fun _ hu hx => Finset.disjoint_left.mp hfresh hu (hT'_sub hx)))
      intro x hx hxb
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact False.elim (S.hqB_fresh.1 (hbase hxb))
      · exact hx
    refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, fun _ => Finset.insert_nonempty _ _, fun _ => rfl,
      hT'_xp, hT'_xq,
      fun _ h => (by cases h), fun _ => Or.inl rfl, fun _ => Or.inl rfl,
      fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), hpaid, ?_⟩
    simp only [RunFrontier.penScorePre]
    have hWN : W_N ≤ 0 := by decide
    have hm := mul_le_mul_of_nonpos_left hcard_all hWN
    rw [bool_if_mul s.cq W_N]
    linarith

theorem init_pre_from_m1 {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {baseProc pending : Finset Plane}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat} {d : DP14}
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext)
    (hd : SoundM1Out F d) (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier baseProc pending (initRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext d) := by
  classical
  apply init_m1_pre_of_entry hd
  intro s ch k sc hreal _ hstep _
  exact init_pre_from_m1_entry S hbase hset hpending hactive hfresh
    s (d.get s) ch k sc hreal hstep

/-- Paying one neighbor permits forgetting the current-left coverage bit, even when
that flank remains deferred. This is a score transport, not a new geometric assumption. -/
theorem pay_current_left {F : RunFrontier M} {baseProc pending : Finset Plane}
    {s : State10} {v : ℤ} (h : PrefixPrepay.RealizesPre F baseProc pending s v) :
    PrefixPrepay.RealizesPre F baseProc pending { s with cr := false } (v + W_N) := by
  classical
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, _, hcrn, hpaid, hscore⟩ := h
  let A := openNbPlane M.X T ∩ insOpt F.rCur ∅
  let pre' := pre ∪ A
  have hp : pre ⊆ pre' := Finset.subset_union_left
  have hpre' : pre' ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  refine ⟨T, pre', hsub, hpre', hind, hne, hbits, hxp, hxq, hxt,
    fun hn => (hcp hn).imp id (fun hu => hp hu),
    fun hn => (hcq hn).imp id (fun hu => hp hu),
    fun t ht hn => (hct t ht hn).imp id (fun hu => hp hu),
    fun u hu hn => (hcs u hu hn).imp id (fun hv => hp hv),
    ?_, fun u hu hn => (hcrn u hu hn).imp id (fun hv => hp hv),
    fun x hx hxb u hu hd => hp (hpaid x hx hxb u hu hd), ?_⟩
  · intro u hu hn
    exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨hn, mem_insOpt.mpr (Or.inl hu)⟩))
  · have he : openNbPlane M.X T ∩ (F.charged ∪ pre') =
        (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ A := by
      rw [show pre' = pre ∪ A from rfl, ← Finset.union_assoc, Finset.inter_union_distrib_left,
        Finset.inter_eq_right.mpr (show A ⊆ openNbPlane M.X T from Finset.inter_subset_left)]
    have hA : A.card ≤ 1 := by
      have hh := Finset.card_le_card (Finset.inter_subset_right : A ⊆ insOpt F.rCur ∅)
      have ho : (insOpt F.rCur (∅ : Finset Plane)).card ≤ 1 := by
        cases F.rCur <;> simp [insOpt]
      exact hh.trans ho
    have hcard : ((openNbPlane M.X T ∩ (F.charged ∪ pre')).card : ℤ) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : ℤ) + 1 := by
      rw [he]
      exact_mod_cast (Finset.card_union_le _ A).trans (Nat.add_le_add_left hA _)
    simp only [RunFrontier.penScorePre, W_N] at hscore ⊢
    linarith

/-- The M1 selected-apex branch can pay a retained flank from one external allowance.
Its table-facing `st1_is_2` bit remains false while the physical initializer permits contact. -/
theorem init_pre_from_m1_paid_left {F : M1OutFrontier M} {baseProc pending : Finset Plane}
    {in_m1_sel has_L1 : Bool} {qe qb : ℕ} {d : DP14}
    (S : M1RunInitStep F in_m1_sel has_L1 true qe qb)
    (hd : SoundM1Out F d) (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier baseProc pending
      (initRunFromM1 in_m1_sel has_L1 false qe (qb + 1) d) := by
  apply init_m1_pre_of_entry hd
  intro s ch k sc hreal _ hstep _
  cases ch with
  | some pq =>
    exact init_pre_from_m1_entry S hbase hset hpending hactive hfresh
      s (d.get s) (some pq) k sc hreal hstep
  | none =>
    have hg : (((d.get s ≤ NEG || !in_m1_sel) || s.cs) || s.xp) = false := by
      by_contra hn
      have ht := Bool.eq_true_of_not_eq_false hn
      simp [initRunFromM1Entry, ht] at hstep
    simp only [initRunFromM1Entry, hg, Bool.false_eq_true, ite_false,
      Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hout := init_pre_from_m1_entry S hbase hset hpending hactive hfresh
      s (d.get s) none _ _ hreal (by simp only [initRunFromM1Entry, hg, Bool.false_eq_true, ite_false]; rfl)
    have hp := pay_current_left hout
    convert hp using 1; simp only [Nat.cast_add, Nat.cast_one]; ring

/-- Exact table-facing M1 entry conclusion, including the full physical slot layout. -/
def M1EntryResult (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (F : M1OutFrontier M) (selected : Bool) (pool : List DP14) : Prop :=
  ∃ F1 : RunFrontier M,
    F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) ∧
    F1.pPrev = ivP C r 1 ∧ F1.qPrev = ivQ C r 1 ∧ F1.rCur = firstLeftSlot C r ∧
    F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
    PrefixPrepay.SoundPool10Pre F1 F.proc (entryPending C r)
      (poolInitRunFromM1 selected (effectiveFirst (v10ColState C r 1)).hasL
        (decide (v10ColState C r 1 = .st2)) (effectiveFirst (v10ColState C r 1)).qExt
        (if v10ColState C r 1 = .st2 then 1 else 2) pool)

/-- Exact M1 entry from lower-prefix geometry and an actual boundary external bound.
The two physical contact cases both implement the unchanged table initializer. -/
theorem v10_init_fromM1_data_exact (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : M1OutFrontier M} {pool : List DP14} (hpool : SoundPoolM1Out F pool)
    (hcov : M1OutCov C F (deg3Idx C r))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧ ivQ C r 0 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hp2 : ivP C r 2 ∉ F.charged)
    (hdeepQ : ∀ j, 1 ≤ j → j < intLen C r →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hqL : ∀ q, F.qLeft = some q → q ≠ ivQ C r 0 ∧ dist (ivP C r 1) q ≠ 1 ∧
      ∀ j, 1 ≤ j → j < intLen C r → dist (ivQ C r j) q ≠ 1)
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤
        if v10ColState C r 1 = .st2 then 1 else 2) :
    M1EntryResult C r F selected pool := by
  classical
  obtain ⟨H, hcontact⟩ := canonicalM1EntryPrefix_prepaid hS hend hcov hp1 hq0 hp2 hdeepQ hqL
  have hsound := soundPoolM1Out_prepayFrontier (entryPending C r) hpool hcontact
  have hPX : entryPending C r ⊆ M.X := by
    intro u hu
    obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hu
    exact apexUpper_mem_X hU
  have hactive : ∀ u ∈ entryPending C r, dist (prepayM1Frontier F (entryPending C r)).pCur u ≠ 1 := by
    intro u hu
    obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hu
    rw [H.hp]
    exact (upper_far_p_left hS hj hjD (by omega) hU).2.1
  have hfresh : Disjoint (entryPending C r)
      (insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc))) := by
    apply Finset.disjoint_left.mpr
    intro u hu hx
    obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hu
    simp only [Finset.mem_insert] at hx
    rcases hx with he | he | he | hx
    · exact upper_ne_p hS hj hjD (by omega) hU he
    · exact upper_ne_q hS hj hjD (by omega) hU he
    · exact upper_ne_q hS hj hjD (by omega) hU he
    · rw [v10Upper_eq hj] at hU
      exact (hdeepQ j hj (by omega)).2 u hx |>.1
        (by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU).1).2)
  by_cases htwo : v10ColState C r 1 = .st2
  · have hb : selected = true →
        (unitNbs M.X (ivQ C r 0) ∩
          ((prepayM1Frontier F (entryPending C r)).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 1 := by
      intro hs
      exact (Finset.card_le_card (m1_first_boundary_charged_subset H)).trans (by simpa [htwo] using hqb hs)
    let S := canonicalM1InitStep hS hend H selected true 1 hb (fun _ _ _ => rfl)
    refine ⟨S.nextFrontier, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [htwo, decide_true, ite_true]
    apply soundPool_paretoMap (leB := DP10.leBool)
      (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
    intro d hd
    simpa only [htwo] using init_pre_from_m1 S hd (by intro u hu; exact hu) Finset.subset_union_right hPX hactive hfresh
  · by_cases hc : ∃ u, firstLeftSlot C r = some u ∧ dist (ivQ C r 0) u = 1
    · obtain ⟨u, hu, hdu⟩ := hc
      have hb : selected = true →
          (unitNbs M.X (ivQ C r 0) ∩
            ((prepayM1Frontier F (entryPending C r)).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 1 := by
        intro hs
        have hh := m1_first_boundary_left_discount hS hend H hu hdu
        have hq := hqb hs
        simp only [htwo, ite_false] at hq
        omega
      let S := canonicalM1InitStep hS hend H selected true 1 hb (fun _ _ _ => rfl)
      refine ⟨S.nextFrontier, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp only [htwo, decide_false, ite_false]
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_m1_paid_left S hd (by intro u hu; exact hu)
        Finset.subset_union_right hPX hactive hfresh
    · have hb : selected = true →
          (unitNbs M.X (ivQ C r 0) ∩
            ((prepayM1Frontier F (entryPending C r)).charged \ insOpt (firstLeftSlot C r) ∅)).card ≤ 2 := by
        intro hs
        exact (Finset.card_le_card (m1_first_boundary_charged_subset H)).trans (by simpa [htwo] using hqb hs)
      let S := canonicalM1InitStep hS hend H selected false 2 hb
        (fun u hu hd => False.elim (hc ⟨u, hu, hd⟩))
      refine ⟨S.nextFrontier, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp only [htwo, decide_false, ite_false]
      apply soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
      intro d hd
      exact init_pre_from_m1 S hd (by intro u hu; exact hu) Finset.subset_union_right hPX hactive hfresh

private lemma blockOf_lt {nodeGeom : Nat → GeomBlockSpec} {rule : RuleSpec} {t : ℕ}
    (ht : t < rule.nodes.length) :
    blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
  rw [ruleBlocks_length]
  by_cases h : rule.la = 1 <;> simp [blockOf, h] <;> omega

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

/-- Every reserved run vertex of a non-`M1` interval `t` is a non-`q0` `RightEndpoint` of the
current block. -/
private lemma fut_rightEndpoint {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    ∃ kR : EndKind, kR ≠ .q0 ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt ht))
        kR y := by
  obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ 0).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases h1 : j = 1
    · subst h1
      refine ⟨.p1, (by intro h; cases h), ?_⟩
      show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg (blockOf_lt ht))
    · exact ⟨.deep, (by intro h; cases h), interval_p_rightDeep hg ht hnm1 (by omega) hjE⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      show qInt (C.poly.v (intVert C _ j)) (C.poly.v (C.poly.next (intVert C _ j))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact ⟨.deep, (by intro h; cases h), interval_q_rightDeep hg ht hnm1 (by omega) hjE htri⟩

/-- Reserved run vertices are future-selectable vertices of the current block. -/
private lemma fut_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := fut_rightEndpoint hg ht hnm1 hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt ht, kR, le_rfl, hR⟩

private lemma qLeft_sep_right {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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

/-- Oracle-free window-level M1 entry with canonical flanks and exact table budgets.
The boundary-apex external bound is explicit, so callers may use the M1 geometric lemma
appropriate to their incoming junction. -/
theorem v10_init_fromM1_exact {nodeGeom : Nat → GeomBlockSpec}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
          ivP C (cycShift (numIntervals_pos C) r0 t) 1,
          ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2) :
    M1EntryResult C (cycShift (numIntervals_pos C) r0 t) Fm selected P := by
  have htri := hS.htri
  classical
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    rw [ruleBlocks_length]
    by_cases h : rule.la = 1 <;> simp [blockOf, h] <;> omega
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have hn0 : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) 1 := by
    rw [← h0]; exact next_intVert C _ 0
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 (h0 ▸ htri0)
  have hP1eq : ivP C (cycShift (numIntervals_pos C) r0 t) 1 =
      C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by rw [hn0]
  have hQ0eq : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 =
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [hn0, ← h0]
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hm := hinv.hinv.hm1 Fm rfl
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb
    (Or.inl (by
      rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
    hcov hinv.hinv.hown
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot
  have hP1f0 : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈
      runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivP_mem_runFutureSet C _ le_rfl (by omega)
  have hQ0_fut : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨ivQ_mem_X C _ htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0
      (qInt (C.poly.v (intVert C _ 0)) (C.poly.v (intVert C _ 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  -- separation of `qLeft` from every non-`q0` right endpoint of blocks `≥ b`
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
    exact qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hq0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.charged ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 →
        x = Fm.pCur ∨ Fm.qLeft = some x := by
    refine ⟨?_, fun hc => Finset.disjoint_left.mp hdisj hc hQ0_fut, ?_⟩
    · rw [hQ0eq]; exact hqN.1
    · rw [hQ0eq]
      intro x hx hd
      rcases hqN.2.2 rfl x hx hd with h | ⟨Fm', hEq, hx'⟩
      · left; rw [h]; exact hcov.1.hpCur.symm
      · cases hEq; exact Or.inr hx'
  apply v10_init_fromM1_data_exact hS hD hP hcov.1
    ⟨(by rw [hP1eq]; exact hpN.1),
      (fun hc => Finset.disjoint_left.mp hdisj hc (fut_mem_futureSel hg ht hnm1 hP1f0)),
      (by rw [hP1eq, hcov.1.hpCur]; exact hpN.2.2)⟩ hq0
  · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (C.mem_X _)
      (interval_p_rightDeep hg ht hnm1 (j := 2) (by omega) (by omega))).1
  · intro j hj hjD
    have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot
      (ivQ_mem_X C _ (htri j hjD)) (interval_q_rightDeep hg ht hnm1 hj hjD (htri j hjD))
    exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩
  · intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ0eq]; exact hqN.2.1 Fm rfl q hq
    · obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint hg ht hnm1 hP1f0
      rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR).2.1
    · intro j hj hjD
      have hf := ivQ_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (by omega : 0 < j)
        (by omega : j + 1 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (htri j hjD)
      obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint hg ht hnm1 hf
      rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR).2.1
  · exact hqb

private theorem cos_le_on_symmetric_arc {a x : ℝ} (ha : 0 ≤ a) (_hapi : a ≤ Real.pi)
    (hlo : a ≤ x) (hhi : x ≤ 2 * Real.pi - a) : Real.cos x ≤ Real.cos a := by
  by_cases hx : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha hx hlo
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi ha
      (show 2 * Real.pi - x ≤ Real.pi by linarith [not_le.mp hx])
      (show a ≤ 2 * Real.pi - x by linarith)
    simpa only [Real.cos_two_pi_sub] using h

private lemma one_le_cos_add_sqrt3_sin {δ : ℝ} (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    1 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ := by
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve h0 hhi]
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsc := Real.sin_sq_add_cos_sq δ
  have hnn : 0 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ :=
    add_nonneg hcos_nn (mul_nonneg hs3nn hsin_nn)
  have hprod : 0 ≤ 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs3nn) hcos_nn) hsin_nn
  have hexp : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 =
      Real.cos δ ^ 2 + 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ +
        Real.sqrt 3 ^ 2 * Real.sin δ ^ 2 := by ring
  have hsq : 1 ≤ (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 := by
    rw [hexp, hsq3]; linarith [sq_nonneg (Real.sin δ)]
  by_contra hlt
  push Not at hlt
  have h1 : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 ≤
      (Real.cos δ + Real.sqrt 3 * Real.sin δ) * 1 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlt.le hnn
  linarith

/-- The right flank is separated from every merged apex at least two columns earlier.
Only the left flank can interact through the one-column lookahead slot. -/
theorem merged_far_right_flank (hS : CleanStrip C r) {j m : ℕ}
    (hmj : m + 2 ≤ j) (hend : j + 2 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} {a : ℝ} (ha : 0 < a) (hahi : a < 2 * Real.pi / 3)
    (hrep : u = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a)) :
    1 < dist (mergedApex C r m) u := by
  let δ := (walkAngle C (deg3Idx C r) (m + 1) - walkAngle C (deg3Idx C r) j) / 2
  have hs := interval_walkAngle_span C r hS.hT (by omega : m + 1 ≤ j) (by omega)
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith [hs.1]
  have hdhi : δ ≤ 5 * Real.pi / 12 := by dsimp [δ]; linarith [hs.2]
  have hcos0 : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hd0 hdhi]
  have hn : (1 : ℝ) ≤ ((j - (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - (m + 1))
  have hmul := mul_le_mul_of_nonneg_right hn hcos0
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : m + 2 ≤ intLen C r))
  have ht1 := merged_conc_lt_pi_div_three hS (by omega) ht
  have hbase := one_le_cos_add_sqrt3_sin hd0 hdhi
  have hp := monotone_cw_upper_dist_ge C (deg3Idx C r) (by omega : m + 1 ≤ j)
    (α := 2 * Real.pi / 3 + intConc C r m) (β := a)
    (fun k hk hk' => interval_walkAngle_mono C r (by omega) k hk (by omega))
    (by linarith [hs.1]) (hs.2.trans (by linarith [Real.pi_pos]))
  change ((j - (m + 1) : ℕ) : ℝ) * Real.cos δ + Real.sqrt 3 * Real.sin δ +
    Real.cos (a - δ) - Real.cos (2 * Real.pi / 3 + intConc C r m + δ) ≤
    dist (ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) +
      (2 * Real.pi / 3 + intConc C r m)))
      (ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a)) at hp
  rw [← merged_right_rep, ← hrep] at hp
  by_cases hsmall : δ ≤ Real.pi / 6
  · have habs : |a - δ| < 2 * Real.pi / 3 - δ := by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    have hca := Real.strictAntiOn_cos
      (show |a - δ| ∈ Set.Icc 0 Real.pi by constructor; exact abs_nonneg _; linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 - δ ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) habs
    rw [Real.cos_abs] at hca
    have hcb := cos_le_on_symmetric_arc
      (show 0 ≤ 2 * Real.pi / 3 + δ by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 + δ ≤ Real.pi by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 + δ ≤ 2 * Real.pi / 3 + intConc C r m + δ by linarith)
      (show 2 * Real.pi / 3 + intConc C r m + δ ≤ 2 * Real.pi - (2 * Real.pi / 3 + δ) by linarith)
    have hid : Real.cos (2 * Real.pi / 3 - δ) - Real.cos (2 * Real.pi / 3 + δ) =
        Real.sqrt 3 * Real.sin δ := by
      rw [Real.cos_sub, Real.cos_add,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      ring
    have hsin : 0 ≤ Real.sqrt 3 * Real.sin δ := mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos]))
    linarith
  · have hca : 0 < Real.cos (a - δ) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [not_le.mp hsmall]⟩
    have hcb := Real.cos_neg_of_pi_div_two_lt_of_lt
      (show Real.pi / 2 < 2 * Real.pi / 3 + intConc C r m + δ by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 + intConc C r m + δ < Real.pi + Real.pi / 2 by linarith [Real.pi_pos])
    linarith

theorem SpanUpperAngles.right_far_merged (hS : CleanStrip C r) {j m : ℕ}
    (hmj : m + 2 ≤ j) (hend : j + 2 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (hcard : 2 ≤ (v10Upper C r j).card)
    (ht : MergedAt C r m) : 1 < dist (mergedApex C r m) A.s := by
  have ha := A.flank_angles hS (by omega : j - 1 + 3 ≤ intLen C r) hcard
  apply merged_far_right_flank hS hmj hend ht ha.2.2.1 ha.2.2.2
  simpa only [show j - 1 + 1 = j by omega, intApex] using A.hs_rep

theorem mem_deferred {F : RunFrontier M} {u : Plane} :
    u ∈ runDeferred F ↔ u = F.pPrev ∨ u = F.qPrev ∨ F.tPrev = some u ∨
      F.sPrev = some u ∨ F.rCur = some u ∨ F.rNext = some u := by
  classical
  simp [runDeferred, mem_insOpt]

/-- Restore prepaid charges without changing the processed set or any deferred slot. -/
noncomputable def chargePrepaid (F : RunFrontier M) (A : Finset Plane)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F)) : RunFrontier M := by
  classical
  have hnot : ∀ u ∈ runDeferred F, u ∉ A := fun u hu hA => Finset.disjoint_left.mp hdef hA hu
  exact { F with
    charged := F.charged ∪ A
    hcharged_sub := Finset.union_subset F.hcharged_sub hX
    hp_not_ch := by
      simp only [Finset.mem_union, not_or]
      exact ⟨F.hp_not_ch, hnot _ ((mem_deferred (F := F)).mpr (Or.inl rfl))⟩
    hq_not_ch := by
      simp only [Finset.mem_union, not_or]
      exact ⟨F.hq_not_ch, hnot _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl rfl)))⟩
    ht_mem := fun u hu => ⟨(F.ht_mem u hu).1,
      fun h => (Finset.mem_union.mp h).elim (F.ht_mem u hu).2.1
        (hnot _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl hu))))),
      (F.ht_mem u hu).2.2⟩
    hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1,
      fun h => (Finset.mem_union.mp h).elim (F.hs_sub u hu).2.2
        (hnot _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))⟩
    hr_sub := fun u hu => ⟨(F.hr_sub u hu).1, (F.hr_sub u hu).2.1,
      fun h => (Finset.mem_union.mp h).elim (F.hr_sub u hu).2.2
        (hnot _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))))⟩
    hrn_sub := fun u hu => ⟨(F.hrn_sub u hu).1, (F.hrn_sub u hu).2.1,
      fun h => (Finset.mem_union.mp h).elim (F.hrn_sub u hu).2.2
        (hnot _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))))⟩ }

/-- Pending-prefix contacts can be restored at exactly zero score cost. This is the
local completion operation used when an open slot leaves the pending region. -/
theorem realizesPre_chargePrepaid {F : RunFrontier M} {base pending A : Finset Plane}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending)) {s : State10} {v : ℤ}
    (h : PrefixPrepay.RealizesPre F base pending s v) :
    PrefixPrepay.RealizesPre (chargePrepaid F A hX hdef) base pending s v := by
  classical
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hscore⟩ := h
  refine ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, ?_⟩
  have he : openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre) =
      openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    apply Finset.Subset.antisymm
    · intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨hn, ?_⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | ha
        · exact Finset.mem_union_left _ hc
        · obtain ⟨_, _, x, hx, hd⟩ := Finset.mem_filter.mp hn
          rcases hcontact x (hsub hx) u ha hd with hc | ⟨hb, hp⟩
          · exact Finset.mem_union_left _ hc
          · exact Finset.mem_union_right _ (hpaid x hx hb u hp hd)
      · exact Finset.mem_union_right _ hc
    · intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨hn, ?_⟩
      exact (Finset.mem_union.mp hc).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)) (Finset.mem_union_right _)
  simpa only [RunFrontier.penScorePre, chargePrepaid, he] using hscore

theorem soundPool10Pre_chargePrepaid {F : RunFrontier M} {base pending A : Finset Plane}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending)) {pool : List DP10}
    (h : PrefixPrepay.SoundPool10Pre F base pending pool) :
    PrefixPrepay.SoundPool10Pre (chargePrepaid F A hX hdef) base pending pool := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨d, hd, fun s hm hgt => realizesPre_chargePrepaid hX hdef hcontact (hs s hm hgt)⟩

/-- Completion leaves reserve admissibility unchanged because no selected vertex or
active slot changes. Unchargedness is tracked separately by disjointness below. -/
theorem chargePrepaid_preserves_reserve {F : RunFrontier M} {A U Wx : Finset Plane} {E m : ℕ}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (h : ReserveOK C r E m Wx F U) :
    ReserveOK C r E m Wx (chargePrepaid F A hX hdef) U := h

theorem chargePrepaid_preserves_uncharged {F : RunFrontier M} {A U : Finset Plane}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F)) (hAU : Disjoint U A)
    (h : ∀ u ∈ U, u ∉ F.charged) :
    ∀ u ∈ U, u ∉ (chargePrepaid F A hX hdef).charged := by
  intro u hu hc
  exact (Finset.mem_union.mp hc).elim (h u hu) (fun ha => Finset.disjoint_left.mp hAU hu ha)

/-- Coverage advances with prefix prepayments kept explicit. Lookahead slots are
carried to the next current-left slot, exactly as required by a left-star transition. -/
theorem prepaid_col_coverage {F : RunFrontier M} {i : Fin C.poly.verts.length}
    {base pending : Finset Plane} {p : RunColParams}
    (hcov : PrefixPrepay.Coverage C F i pending)
    (S : PrefixPrepay.ColStep F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hpK_eq : S.pK = C.poly.v (C.poly.next i))
    (hrNext_carry : ∀ u, F.rNext = some u → S.rCurNext = some u)
    (hpPrev_cov : unitNbs M.X F.pPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ pending)
    (hqPrev_cov : unitNbs M.X F.qPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ pending)
    (htPrev_cov : ∀ t, F.tPrev = some t →
      unitNbs M.X t ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ pending)
    (htCur_closed_cov : p.closeTNow = true → ∀ t, S.tCur = some t →
      unitNbs M.X t ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier ∪ pending) :
    PrefixPrepay.Coverage C S.nextFrontier (C.poly.next i) pending := by
  classical
  have hpPrev_proc : F.pPrev ∈ DPRun.colNextProc F S.pK S.qK S.tCur := by
    unfold DPRun.colNextProc; simp [mem_insOpt, F.hp_mem]
  have hpPrev_not_fl : F.pPrev ∉ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext := by
    unfold DPRun.colFlanks; intro h
    simp only [mem_insOpt, Finset.notMem_empty, or_false] at h
    rcases h with hs | hr | hrn
    · exact (S.hnext_flanks.1 _ hs).2.1 hpPrev_proc
    · exact (S.hnext_flanks.2.1 _ hr).2.1 hpPrev_proc
    · exact (S.hnext_flanks.2.2 _ hrn).2.1 hpPrev_proc
  have hmem_next : ∀ w, w ∈ DPRun.colNextCharged F S.tCur p.closeTNow →
      w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    by_cases hwfl : w ∈ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext
    · unfold DPRun.colFlanks at hwfl
      simp only [mem_insOpt, Finset.notMem_empty, or_false] at hwfl
      rcases hwfl with hs | hr | hrn
      · exact Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier) (u := w)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
      · exact Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier) (u := w)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · exact Finset.mem_union_right _ ((mem_deferred (F := S.nextFrontier) (u := w)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrn))))))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwfl⟩)
  refine ⟨hpK_eq, ?_, ?_, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpPrev]; exact hpPrev_proc
  · rw [C.poly.prev_next, ← hcov.hpPrev]
    refine Finset.mem_sdiff.mpr ⟨?_, hpPrev_not_fl⟩
    unfold DPRun.colNextCharged
    have hm : F.pPrev ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
      simp [mem_insOpt]
    by_cases hc : p.closeTNow = true <;> simp [mem_insOpt, hm, hc]
  · intro x hx hnotAct v hv
    have hx_cases : S.tCur = some x ∨ x ∈ F.proc := by
      have hm : x ∈ DPRun.colNextProc F S.pK S.qK S.tCur := hx
      unfold DPRun.colNextProc at hm
      simp only [Finset.mem_insert, mem_insOpt] at hm
      rcases hm with rfl | rfl | ht | h
      · exact absurd (Or.inl rfl) hnotAct
      · exact absurd (Or.inr (Or.inl rfl)) hnotAct
      · exact Or.inl ht
      · exact Or.inr h
    rcases hx_cases with htx | hx_old
    · by_cases hcl : p.closeTNow = true
      · exact htCur_closed_cov hcl x htx hv
      · have hclf : p.closeTNow = false := Bool.eq_false_iff.mpr hcl
        have ht_act : S.nextFrontier.tPrev = some x := by simp [PrefixPrepay.ColStep.nextFrontier, hclf, htx]
        exact absurd (Or.inr (Or.inr ht_act)) hnotAct
    · by_cases hact : runIsActive F x
      · rcases hact with rfl | rfl | ht
        · exact hpPrev_cov hv
        · exact hqPrev_cov hv
        · exact htPrev_cov x ht hv
      · have hch_sub : ∀ w, w ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) →
            w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
          intro w hw
          apply hmem_next
          unfold DPRun.colNextCharged
          by_cases hc : p.closeTNow = true <;> simp [mem_insOpt, hw, hc]
        rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hold | hpending
        rotate_left
        · exact Finset.mem_union_right _ hpending
        rcases Finset.mem_union.mp hold with hc | hd
        · exact Finset.mem_union_left _ (hch_sub v (by simp [mem_insOpt, hc]))
        · rcases (mem_deferred (F := F) (u := v)).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact Finset.mem_union_left _ (hch_sub _ (by simp [mem_insOpt]))
          · exact Finset.mem_union_left _ (hch_sub _ (by simp [mem_insOpt]))
          · exact Finset.mem_union_left _ (hch_sub _ (by simp [mem_insOpt, ht]))
          · exact Finset.mem_union_left _ (hch_sub _ (by simp [mem_insOpt, hs]))
          · exact Finset.mem_union_left _ (hch_sub _ (by simp [mem_insOpt, hr]))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_deferred (F := S.nextFrontier)).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrNext_carry v hrn))))))))

#print axioms prepaid_col_coverage

/-- Every column uses its exact geometric external budget after its occupied slots
are excluded. This includes the single middle upper neighbor of a triple column. -/
theorem v10_q_charged_exact (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {ch flanks : Finset Plane}
    (hp : ivP C r j ∉ ch) (hp' : ivP C r (j + 1) ∉ ch)
    (hq : ivQ C r (j - 1) ∉ ch) (hq' : ivQ C r (j + 1) ∉ ch)
    (hslots : ∀ u ∈ v10SlotSet C r j, u ∉ ch ∨ u ∈ flanks) :
    (unitNbs M.X (ivQ C r j) ∩ (ch \ flanks)).card ≤ (v10ColState C r j).qExt := by
  classical
  rw [← v10SlotSet_external_card hS hj hend]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
  obtain ⟨hc, hf⟩ := Finset.mem_sdiff.mp hc
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [v10Upper_eq hj]
    refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact hp hc
    · exact hp' hc
    · exact hq hc
    · exact hq' hc
  · intro hs
    exact (hslots u hs).elim (fun h => h hc) hf

theorem v10RouteAt_charged_without_lookahead (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    {ch : Finset Plane} (hL : Disjoint ch (v10SlotSet C r m))
    (hR : Disjoint ch (v10SlotSet C r (m + 1)))
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hSfresh : (v10RouteAt C r m).uS = true → v10RightPoint C r (m - 1) ∉ ch)
    (hno : (v10RouteAt C r m).uR = false) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ (v10RouteAt C r m).budget.value := by
  classical
  have hthree := v10_merged_charged_three hS hm (by omega) ht hreal hL hR hqL hqR
  by_cases hSS : v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st2
  · have hd := v10_mergedSupport_disjoint hS hm (by omega) ht
      (by simp [hSS.1]) (by simp [hSS.2]) hL hR hqL hqR
    by_cases hsmall : (mergedExternal C r m).card ≤ 2
    · simp only [v10RouteAt, ht, hSS, hsmall, ite_true, FrozenBudget.value]
      exact merged_charged_le_two_of_route hS hm (by omega) ht hd (Or.inl hsmall)
    · simpa [v10RouteAt, ht, hSS, hsmall, FrozenBudget.value] using hthree
  by_cases hRS : v10ColState C r m = .st1R ∧ v10ColState C r (m + 1) = .st2 ∧
      v10ColState C r (m - 1) = .st2
  · have hd := v10_mergedSupport_disjoint hS hm (by omega) ht
      (by simp [hRS.1]) (by simp [hRS.2.1]) hL hR hqL hqR
    by_cases hstar : (mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10RightPoint C r (m - 1)) = 1
    · have hflag : (v10RouteAt C r m).uS = true := by simp [v10RouteAt, ht, hRS, hstar]
      simp only [v10RouteAt, ht, hRS, hstar, decide_true, ite_true, FrozenBudget.value]
      apply merged_charged_le_two_of_route hS hm (by omega) ht hd
      rcases hstar with hs | ha
      · exact Or.inl hs
      · have hm2 : 2 ≤ m := by
          by_contra hn
          have he : m = 1 := by omega
          have hc0 := (v10ColState_st2_iff _).mp hRS.2.2
          have hc1 := ((v10ColState_st1R_iff _).mp hRS.1).1
          simp only [v10Upper, he, Nat.sub_self, Nat.zero_sub] at hc0 hc1
          omega
        have hu := v10RightPoint_mem hS (by omega : 1 ≤ m - 1) (by omega)
          (by simp [hRS.2.2, V10ColState.hasR])
        have hn := upper_before_right_singleton_not_support hS (by omega : 1 ≤ m - 1)
          (by omega) (by simpa only [show m - 1 + 1 = m by omega] using hRS.1) hu
        simp only [show m - 1 + 1 = m by omega] at hn
        exact Or.inr ⟨_, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, ha⟩, hn⟩, hSfresh hflag⟩
    · simpa [v10RouteAt, ht, hSS, hRS, hstar, FrozenBudget.value] using hthree
  by_cases hSL : v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st1L ∧
      frozenMulti (v10ColState C r (m + 2)) = true
  · by_cases hstar : (mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10LeftPoint C r (m + 2)) = 1
    · have hflag : (v10RouteAt C r m).uR = true := by simp [v10RouteAt, ht, hSL, hstar]
      rw [hno] at hflag
      contradiction
    · simpa [v10RouteAt, ht, hSS, hRS, hSL, hstar, FrozenBudget.value] using hthree
  · simpa [v10RouteAt, ht, hSS, hRS, hSL, FrozenBudget.value] using hthree

#print axioms v10_q_charged_exact
#print axioms v10RouteAt_charged_without_lookahead

/-- At a run boundary, a left-star obligation cannot be exported to an unprocessed
lookahead column. The alternative non-star branch is already in the frozen table. -/
def frozenFinishBranch (s : FrozenState) (b : FrozenBranch) : FrozenBranch :=
  if b.uR then
    { b with budget := .three, uR := false, reqNext := false, atR := if s.atR.val = 1 then 2 else 0 }
  else b

theorem frozenFinishBranch_no_lookahead (s : FrozenState) (b : FrozenBranch) :
    (frozenFinishBranch s b).uR = false := by
  cases h : b.uR <;> simp [frozenFinishBranch, h]

theorem frozenFinishBranch_counters (s : FrozenState) (k : ℕ) (c : V10ColState) (b : FrozenBranch) :
    (frozenAdvance s k c (frozenFinishBranch s b)).rClosed = (frozenAdvance s k c b).rClosed ∧
    (frozenAdvance s k c (frozenFinishBranch s b)).rTele = (frozenAdvance s k c b).rTele ∧
    (frozenAdvance s k c (frozenFinishBranch s b)).has60 = (frozenAdvance s k c b).has60 := by
  cases h : b.uR <;> simp [frozenFinishBranch, frozenAdvance, h]

theorem frozenFinishBranch_total (s : FrozenState) (k : ℕ) (c : V10ColState) (b : FrozenBranch) :
    (frozenAdvance s k c (frozenFinishBranch s b)).total = (frozenAdvance s k c b).total := by
  obtain ⟨h1, h2, h3⟩ := frozenFinishBranch_counters s k c b
  simp only [FrozenState.total, h1, h2, h3]

set_option maxHeartbeats 800000 in
theorem frozenBranch_left_star {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (hu : b.uR = true) : s.prev = .st2 ∧ c = .st1L := by
  unfold frozenBranches at hb
  split_ifs at hb <;> simp_all <;> aesop

theorem frozenFinishBranch_mem {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) : frozenFinishBranch s b ∈ frozenBranches s k c := by
  by_cases hu : b.uR = true
  · obtain ⟨hp, rfl⟩ := frozenBranch_left_star hb hu
    simp only [frozenBranches, hp, reduceCtorEq, and_true, and_false, ite_false, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact Or.inr (by simp [frozenFinishBranch])
    · simp at hu
  · simpa [frozenFinishBranch, hu] using hb

theorem frozenFinishBranch_transition {cap : ℕ} {s s' : FrozenState} {k : ℕ}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) :
    (frozenFinishBranch s b, frozenNormalize cap (frozenAdvance s k c (frozenFinishBranch s b))) ∈
      frozenTransitions cap s k c := by
  unfold frozenTransitions at h ⊢
  split_ifs at h with hc
  · obtain ⟨b', hb', he⟩ := List.mem_map.mp h
    have he' := (Prod.mk.inj he).1
    subst b'
    simp only [hc, ite_true]
    obtain ⟨hb, hbudget⟩ := List.mem_filter.mp hb'
    apply List.mem_map.mpr
    refine ⟨frozenFinishBranch s b, List.mem_filter.mpr ⟨frozenFinishBranch_mem hb, ?_⟩, rfl⟩
    simpa only [frozenFinishBranch_total] using hbudget
  · simp at h

/-- The final control step uses an admitted non-lookahead branch, without changing any
concavity counter or requiring geometry beyond the last processed clean column. -/
theorem v10_effective_terminal_table_edge (hS : CleanStrip C r) (T : FixPoolTable)
    (ctrlOf : FrozenState → ℕ) {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C r 1)))
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    let s := v10EffectiveState C r cap n
    let c := v10ColState C r (n + 2)
    let b := frozenFinishBranch s (v10RawBranch C r n)
    (ctrlOf s, ctrlOf (frozenNormalize cap (frozenAdvance s (n + 2) c b)), b.params s c) ∈ T.edges := by
  have ht := v10_effective_trace hS (L := n + 1) (by omega) hcap
  have hr := ht.reachable allowedFirst hfirst (show n ≤ n + 1 by omega)
  exact hcov _ _ hr _ _ _ (frozenFinishBranch_transition (ht.step n (by omega)))

#print axioms frozenFinishBranch_no_lookahead
#print axioms frozenFinishBranch_counters
#print axioms frozenFinishBranch_total
#print axioms frozenBranch_left_star
#print axioms frozenFinishBranch_mem
#print axioms frozenFinishBranch_transition
#print axioms v10_effective_terminal_table_edge

/-- A merge closed on entering a triple column remains remembered by the raw tail
flags. Its optional charge only lowers the raw score, so physically absent slots are sound. -/
theorem closed_merge_tail_entry_le (many hasPrev hasRight hasLeft leave : Bool)
    (s : State10) (v : ℤ) (chooseP : Bool) :
    (extractRunToPbEntry many hasPrev hasRight hasLeft true true leave s v chooseP).1 =
      (extractRunToPbEntry many false hasRight false false true leave s v chooseP).1 ∧
    (extractRunToPbEntry many hasPrev hasRight hasLeft true true leave s v chooseP).2 ≤
      (extractRunToPbEntry many false hasRight false false true leave s v chooseP).2 := by
  by_cases hg : (decide (v ≤ NEG) || (s.xp && chooseP) || (s.xq && chooseP)) = true
  · simp [extractRunToPbEntry, hg]
  · simp only [extractRunToPbEntry, hg, ite_false, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.or_false, Bool.and_true,
      Bool.false_eq_true]
    constructor
    · trivial
    · cases s.xt <;> cases s.ct <;> simp [W_N]

/-- Explicit provenance of every processed vertex in a clean prefix. The fixed base
may contain the incoming M1 boundary apex in addition to the old window prefix. -/
def ProcessedAt (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (base : Finset Plane) (m : ℕ) (x : Plane) : Prop :=
  x ∈ base ∨
    (∃ j, 1 ≤ j ∧ j ≤ m ∧ (x = ivP C r j ∨ x = ivQ C r j)) ∨
    (∃ j, 1 ≤ j ∧ j < m ∧ MergedAt C r j ∧ x = mergedApex C r j)

theorem processedAt_mono {base : Finset Plane} {m n : ℕ} (hmn : m ≤ n) {x : Plane}
    (h : ProcessedAt C r base m x) : ProcessedAt C r base n x := by
  rcases h with h | ⟨j, hj, hjm, hx⟩ | ⟨j, hj, hjm, ht, hx⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, hj, hjm.trans hmn, hx⟩)
  · exact Or.inr (Or.inr ⟨j, hj, hjm.trans_le hmn, ht, hx⟩)

theorem processedAt_next {F : RunFrontier M} {base paidBase pending : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) {p : RunColParams}
    (S : PrefixPrepay.ColStep F paidBase pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hP : S.pK = ivP C r (m + 1)) (hQ : S.qK = ivQ C r (m + 1))
    (hT : ∀ t, S.tCur = some t → MergedAt C r m ∧ t = mergedApex C r m)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r base m x) :
    ∀ x ∈ S.nextFrontier.proc, ProcessedAt C r base (m + 1) x := by
  intro x hx
  change x ∈ colNextProc F S.pK S.qK S.tCur at hx
  simp only [colNextProc, Finset.mem_insert, mem_insOpt] at hx
  rcases hx with rfl | rfl | ht | hx
  · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inl hP⟩)
  · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inr hQ⟩)
  · exact Or.inr (Or.inr ⟨m, hm, by omega, (hT x ht).1, (hT x ht).2⟩)
  · exact processedAt_mono (by omega) (hproc x hx)

/-- A new boundary vertex sees only the preceding boundary vertex and apex. -/
theorem processedAt_p_neighbors (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r)
    (hbase : ∀ x ∈ base, dist x (ivP C r (m + 1)) ≠ 1) {x : Plane}
    (hx : ProcessedAt C r base m x) (hd : dist x (ivP C r (m + 1)) = 1) :
    x = ivP C r m ∨ x = ivQ C r m := by
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, _, hjm, ht, rfl⟩
  · exact False.elim (hbase x hx hd)
  · by_cases he : j = m
    · simpa only [he] using hx
    · rcases hx with rfl | rfl
      · exact False.elim ((interval_p_p_dist_gt_one C r (by omega : j + 2 ≤ m + 1) (by omega)).2.1 hd)
      · exact False.elim ((interval_p_q_dist_gt_one_left C r hS.hT (by omega : j + 2 ≤ m + 1) (by omega)).2.1 hd)
  · exact False.elim ((merged_far_p hS (by omega : j + 2 ≤ m + 1) (by omega) ht).1 hd)

/-- A new inner apex sees only the previous inner apex in the processed clean prefix. -/
theorem processedAt_q_neighbors (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r)
    (hbase : ∀ x ∈ base, dist x (ivQ C r (m + 1)) ≠ 1) {x : Plane}
    (hx : ProcessedAt C r base m x) (hd : dist x (ivQ C r (m + 1)) = 1) :
    x = ivQ C r m := by
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, _, hjm, ht, rfl⟩
  · exact False.elim (hbase x hx hd)
  · rcases hx with rfl | rfl
    · exact False.elim ((interval_p_q_dist_gt_one_right C r hS.hT (by omega : j + 1 ≤ m + 1) (by omega)).2.1 hd)
    · by_cases he : j = m
      · rw [he]
      · exact False.elim ((interval_q_q_dist_gt_one C r hS.hT (by omega : j + 2 ≤ m + 1) (by omega)).2.1 hd)
  · exact False.elim ((merged_far_q hS (by omega : j + 2 ≤ m + 1) (by omega) ht).1 hd)

/-- The only possible processed neighbors of a new merged apex are its left parent
and the immediately preceding merged apex. -/
theorem processedAt_t_neighbors (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (hbase : ∀ x ∈ base, dist x (mergedApex C r m) ≠ 1) {x : Plane}
    (hx : ProcessedAt C r base m x) (hd : dist x (mergedApex C r m) = 1) :
    x = ivQ C r m ∨ (2 ≤ m ∧ MergedAt C r (m - 1) ∧ x = mergedApex C r (m - 1)) := by
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, hj, hjm, htj, rfl⟩
  · exact False.elim (hbase x hx hd)
  · rcases hx with rfl | rfl
    · exact False.elim ((p_far_merged hS hjm hend ht).1 hd)
    · by_cases he : j = m
      · exact Or.inl (by rw [he])
      · exact False.elim ((q_far_merged hS (by omega : j + 1 ≤ m) hend ht).1 hd)
  · by_cases he : j + 1 = m
    · have hj' : j = m - 1 := by omega
      exact Or.inr ⟨by omega, hj' ▸ htj, by rw [hj']⟩
    · exact False.elim ((merged_far_merged hS (by omega : j + 2 ≤ m) hend htj ht).1 hd)

theorem processedAt_p_fresh (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (hbase : ivP C r (m + 1) ∉ base) :
    ¬ ProcessedAt C r base m (ivP C r (m + 1)) := by
  intro hx
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, _, hjm, ht, he⟩
  · exact hbase hx
  · rcases hx with he | he
    · by_cases hj : j = m
      · subst j
        have hd : dist (ivP C r m) (ivP C r (m + 1)) = 1 := by
          simpa only [ivP, next_intVert] using C.edge_dist_one (intVert C r m)
        rw [he, dist_self] at hd
        exact zero_ne_one hd
      · exact (interval_p_p_dist_gt_one C r (by omega : j + 2 ≤ m + 1) (by omega)).2.2 he.symm
    · by_cases hj : j = m
      · subst j
        have hd := (ivQ_dists C r m).2
        rw [he, dist_self] at hd
        exact zero_ne_one hd
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : j + 2 ≤ m + 1) (by omega)).2.2 he.symm
  · exact (merged_far_p hS (by omega : j + 2 ≤ m + 1) (by omega) ht).2 he.symm

theorem processedAt_q_fresh (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (hbase : ivQ C r (m + 1) ∉ base) :
    ¬ ProcessedAt C r base m (ivQ C r (m + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hqq, _⟩ :=
    clean_apex_frame C (deg3Idx C r) m (hS.hdeg (m + 1) (by omega) (by omega))
      (hS.hdeg (m + 2) (by omega) (by omega)) (hS.htri m (by omega))
      (hS.htri (m + 1) (by omega)) (hS.htri (m + 2) (by omega))
  change ivQ C r m ≠ ivQ C r (m + 1) at hqq
  intro hx
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, _, hjm, ht, he⟩
  · exact hbase hx
  · rcases hx with he | he
    · exact (interval_p_q_dist_gt_one_right C r hS.hT (by omega : j + 1 ≤ m + 1) (by omega)).2.2 he.symm
    · by_cases hj : j = m
      · exact hqq (by simpa only [hj] using he.symm)
      · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : j + 2 ≤ m + 1) (by omega)).2.2 he.symm
  · exact (merged_far_q hS (by omega : j + 2 ≤ m + 1) (by omega) ht).2 he.symm

theorem processedAt_q_fresh_endpoint (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (hbase : ivQ C r (m + 1) ∉ base) :
    ¬ ProcessedAt C r base m (ivQ C r (m + 1)) := by
  have hqq : ivQ C r m ≠ ivQ C r (m + 1) := by
    have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1))
      (hS.hdeg (m + 1) (by omega) (by omega))
      (by rw [prev_intVert_succ]; exact hS.htri m (by omega))
      (hS.htri (m + 1) (by omega))).1
    rw [prev_intVert_succ, next_intVert] at h
    exact h
  intro hx
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, _, hjm, ht, he⟩
  · exact hbase hx
  · rcases hx with he | he
    · exact (interval_p_q_dist_gt_one_right C r hS.hT (by omega : j + 1 ≤ m + 1) (by omega)).2.2 he.symm
    · by_cases hj : j = m
      · exact hqq (by simpa only [hj] using he.symm)
      · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : j + 2 ≤ m + 1) (by omega)).2.2 he.symm
  · exact (merged_far_q hS (by omega : j + 2 ≤ m + 1) (by omega) ht).2 he.symm

#print axioms processedAt_q_fresh_endpoint

theorem processedAt_t_fresh (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (hbase : mergedApex C r m ∉ base) : ¬ ProcessedAt C r base m (mergedApex C r m) := by
  intro hx
  rcases hx with hx | ⟨j, _, hjm, hx⟩ | ⟨j, _, hjm, htj, he⟩
  · exact hbase hx
  · rcases hx with he | he
    · exact (p_far_merged hS hjm hend ht).2 he.symm
    · by_cases hj : j = m
      · subst j
        have hd := mergedApex_dist_left C r m
        rw [he, dist_self] at hd
        exact zero_ne_one hd
      · exact (q_far_merged hS (by omega : j + 1 ≤ m) hend ht).2 he.symm
  · have hn := (merged_far_q hS (by omega : j + 2 ≤ m + 1) (by omega) htj).1
    exact hn (by rw [← he, dist_comm]; exact mergedApex_dist_right C r m)

/-- Geometric provenance removes the apparent old-t exception after a triple column
has closed its incoming merged apex. -/
theorem processedAt_t_neighbors_deferred (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m) {F : RunFrontier M}
    (hq : F.qPrev = ivQ C r m)
    (hprev : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1)))
    (hbase : ∀ x ∈ base, dist x (mergedApex C r m) ≠ 1)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r base m x) {x : Plane} (hx : x ∈ F.proc)
    (hd : dist x (mergedApex C r m) = 1) : x = F.qPrev ∨ F.tPrev = some x := by
  rcases processedAt_t_neighbors hS hend ht hbase (hproc x hx) hd with he | ⟨hm, hmrg, he⟩
  · exact Or.inl (he.trans hq.symm)
  · by_cases h3 : v10ColState C r m = .st3
    · exact False.elim (st3_merges_not_adj hS (by omega) hend h3 hmrg ht (he ▸ hd))
    · exact Or.inr (by rw [he]; exact hprev hm hmrg h3)

/-- Charge future pending slots before selecting further merged apices. The filter
keeps every reserved vertex and every active slot fresh; newly processed contacts are
excluded because their payment is still represented by the active state bits. -/
noncomputable def futureSlotCharges (F : RunFrontier M)
    (base pending reserved : Finset Plane) : Finset Plane := by
  classical
  exact pending.filter fun u => u ∉ reserved ∧ u ∉ runDeferred F ∧
    ∀ x ∈ F.proc, x ∉ base → dist x u ≠ 1

theorem futureSlotCharges_subset {F : RunFrontier M} {base pending reserved : Finset Plane} :
    futureSlotCharges F base pending reserved ⊆ pending := Finset.filter_subset _ _

theorem futureSlotCharges_disjoint_deferred {F : RunFrontier M}
    {base pending reserved : Finset Plane} :
    Disjoint (futureSlotCharges F base pending reserved) (runDeferred F) := by
  classical
  exact Finset.disjoint_left.mpr fun _ hu hd => (Finset.mem_filter.mp hu).2.2.1 hd

theorem futureSlotCharges_disjoint_reserved {F : RunFrontier M}
    {base pending reserved : Finset Plane} :
    Disjoint reserved (futureSlotCharges F base pending reserved) := by
  classical
  exact Finset.disjoint_left.mpr fun _ hr hu => (Finset.mem_filter.mp hu).2.1 hr

/-- Restoring these charges has zero score cost: every old selected contact was paid
by the incoming-prefix invariant, and the filter excludes newly selected contacts. -/
theorem futureSlotCharges_sound {F : RunFrontier M} {base pending reserved : Finset Plane}
    (hX : pending ⊆ M.X) {pool : List DP10}
    (h : PrefixPrepay.SoundPool10Pre F base pending pool) :
    PrefixPrepay.SoundPool10Pre
      (chargePrepaid F (futureSlotCharges F base pending reserved)
        (futureSlotCharges_subset.trans hX) futureSlotCharges_disjoint_deferred)
      base pending pool := by
  classical
  apply soundPool10Pre_chargePrepaid _ _ ?_ h
  intro x hx u hu hd
  have hb : x ∈ base := by
    by_contra hn
    exact (Finset.mem_filter.mp hu).2.2.2 x hx hn hd
  exact Or.inr ⟨hb, futureSlotCharges_subset hu⟩

/-- Exact membership exposes the geometric obligations needed for bulk restoration;
no separation of earlier-block vertices from a future open flank is assumed. -/
theorem mem_futureSlotCharges {F : RunFrontier M} {base pending reserved : Finset Plane}
    {u : Plane} :
    u ∈ futureSlotCharges F base pending reserved ↔
      u ∈ pending ∧ u ∉ reserved ∧ u ∉ runDeferred F ∧
        ∀ x ∈ F.proc, x ∉ base → dist x u ≠ 1 := by
  classical
  simp only [futureSlotCharges, Finset.mem_filter]

/-- All restored slots remain charged until a column explicitly defers them. Thus
old merged-apex contacts at untracked future flanks use the ordinary charged branch
of `ColStep.hnext_flanks`, rather than an unsupported non-adjacency assertion. -/
theorem charged_persists_outside_next_flanks {F : RunFrontier M}
    {base pending : Finset Plane} {p : RunColParams}
    (S : PrefixPrepay.ColStep F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    {u : Plane} (hu : u ∈ F.charged)
    (hn : u ∉ colFlanks S.sNext S.rCurNext S.rNextNext) :
    u ∈ S.nextFrontier.charged := by
  classical
  apply Finset.mem_sdiff.mpr
  refine ⟨?_, hn⟩
  unfold colNextCharged
  split <;> simp only [mem_insOpt, Finset.mem_insert] <;> tauto

theorem v10LeftSlot_not_next (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 3 ≤ intLen C r) {u : Plane} (hu : v10LeftSlot C r j = some u) :
    dist (ivQ C r (j + 1)) u ≠ 1 := by
  have hL : (v10ColState C r j).hasL = true := by rw [← v10LeftSlot_isSome, hu]; rfl
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj (by omega) (v10_positive_of_slot (Or.inl hL))
  have he : A.l = u := by simpa [v10LeftSlot, hL, v10LeftPoint, hA] using hu
  rw [← he]
  exact A.left_not_next hS hj hend hL

theorem v10RightSlot_not_prev (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : v10RightSlot C r j = some u) :
    dist (ivQ C r (j - 1)) u ≠ 1 := by
  have hR : (v10ColState C r j).hasR = true := by rw [← v10RightSlot_isSome, hu]; rfl
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj hend (v10_positive_of_slot (Or.inr hR))
  have he : A.s = u := by simpa [v10RightSlot, hR, v10RightPoint, hA] using hu
  rw [← he]
  exact A.right_not_prev hS hj hend hR

/-- An unmerged left slot is never one of the later selectable merged apices. -/
theorem openLeft_not_reserved (hS : CleanStrip C r) {j : ℕ} (hj : 2 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hn : ¬ MergedAt C r (j - 1))
    {u : Plane} (hu : v10LeftSlot C r j = some u) : u ∉ firstMergedReserve C r := by
  classical
  have hU := v10LeftSlot_mem hS (by omega) hend hu
  intro hr
  obtain ⟨_, i, hi, hiD, hm, he⟩ := Finset.mem_filter.mp hr
  by_cases hl : i + 2 ≤ j
  · have hd := (upper_far_q_left hS (by omega) hend hl hU).2.1
    rw [he] at hd
    exact hd (mergedApex_dist_left C r i)
  by_cases hh : j + 1 ≤ i
  · have hd := (upper_far_q_right hS (by omega) hend (show j + 2 ≤ i + 1 by omega) (by omega) hU).2.1
    rw [he, dist_comm] at hd
    exact hd (mergedApex_dist_right C r i)
  have heij : i = j - 1 ∨ i = j := by omega
  rcases heij with rfl | rfl
  · exact hn hm
  · have hd := v10LeftSlot_not_next hS (by omega) hiD hu
    rw [he] at hd
    exact hd (mergedApex_dist_right C r i)

/-- Every canonical slot after the first column belongs to the prepaid region. -/
theorem later_slot_pending (hS : CleanStrip C r) {j : ℕ} (hj : 2 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : u ∈ v10SlotSet C r j) :
    u ∈ entryPending C r := by
  classical
  have hU : u ∈ v10Upper C r j := by
    rcases mem_insOpt.mp hu with hl | hr
    · exact v10LeftSlot_mem hS (by omega) hend hl
    · rcases mem_insOpt.mp hr with hr | hn
      · exact v10RightSlot_mem hS (by omega) hend hr
      · exact False.elim (Finset.notMem_empty _ hn)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_inter.mpr ⟨hu, hU⟩⟩, ?_⟩
  intro h
  rcases mem_insOpt.mp h with hl | he
  · by_cases hj2 : j = 2
    · subst j
      have hd := v10LeftSlot_not_next hS (by omega) (by omega) hl
      rw [v10Upper_eq (by omega : 1 ≤ 2)] at hU
      exact hd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU).1).2
    · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS (j := 1) (by omega) (by omega) hend)
        (v10LeftSlot_mem hS (by omega) (by omega) hl) hU
  · exact Finset.notMem_empty _ he

/-- At the standard entry every later unmerged left slot is restored to charged,
except explicitly reserved additional vertices. This is the gap-two contact case. -/
theorem openLeft_mem_futureSlotCharges (hS : CleanStrip C r) {F : RunFrontier M}
    {base U : Finset Plane} (hproc : F.proc = insert (ivP C r 1) (insert (ivQ C r 1) base))
    (hp : F.pPrev = ivP C r 1) (hq : F.qPrev = ivQ C r 1)
    (hr : F.rCur = firstLeftSlot C r) (ht : F.tPrev = none)
    (hs : F.sPrev = none) (hrn : F.rNext = none)
    {j : ℕ} (hj : 2 ≤ j) (hend : j + 2 ≤ intLen C r)
    (hn : ¬ MergedAt C r (j - 1)) {u : Plane} (hu : v10LeftSlot C r j = some u)
    (hU : u ∉ U) :
    u ∈ futureSlotCharges F base (entryPending C r) (firstMergedReserve C r ∪ U) := by
  classical
  have huu := v10LeftSlot_mem hS (by omega) hend hu
  have hpen := later_slot_pending hS hj hend (mem_insOpt.mpr (Or.inl hu))
  have hpsep := (upper_far_p_left hS (by omega) hend (show 1 + 1 ≤ j by omega) huu).2.1
  have hqsep : dist (ivQ C r 1) u ≠ 1 := by
    by_cases hj2 : j = 2
    · subst j
      exact upper_not_prev_of_unmerged hS (by omega) hend hn huu
    · exact (upper_far_q_left hS (by omega) hend (show 1 + 2 ≤ j by omega) huu).2.1
  rw [mem_futureSlotCharges]
  refine ⟨hpen, ?_, ?_, ?_⟩
  · intro h
    exact (Finset.mem_union.mp h).elim (openLeft_not_reserved hS hj hend hn hu) hU
  · intro h
    rw [mem_deferred, hp, hq, ht, hs, hr, hrn] at h
    rcases h with he | he | he | he | he | he
    · exact upper_ne_p hS (by omega) hend (by omega) huu he
    · exact upper_ne_q hS (by omega) hend (by omega) huu he
    · cases he
    · cases he
    · exact Finset.disjoint_left.mp entryPending_disjoint_left hpen (mem_insOpt.mpr (Or.inl he))
    · cases he
  · intro x hx hxb
    rw [hproc, Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hb
    · exact hpsep
    · exact hqsep
    · exact False.elim (hxb hb)

/-- The unpaid region excludes every upper column already visited. -/
noncomputable def pendingFrom (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (k : ℕ) : Finset Plane := by
  classical
  exact (entryPending C r).filter fun v => ∀ i, 1 ≤ i → i ≤ k → v ∉ v10Upper C r i

theorem mem_pendingFrom {k : ℕ} {u : Plane} :
    u ∈ pendingFrom C r k ↔ u ∈ entryPending C r ∧
      ∀ i, 1 ≤ i → i ≤ k → u ∉ v10Upper C r i := by
  classical
  simp only [pendingFrom, Finset.mem_filter]

theorem pendingFrom_subset (k : ℕ) : pendingFrom C r k ⊆ entryPending C r :=
  fun _ hu => (mem_pendingFrom.mp hu).1

theorem pendingFrom_antitone {k l : ℕ} (hkl : k ≤ l) :
    pendingFrom C r l ⊆ pendingFrom C r k := by
  classical
  intro u hu
  obtain ⟨hu, hn⟩ := mem_pendingFrom.mp hu
  exact mem_pendingFrom.mpr ⟨hu, fun i hi hik => hn i hi (hik.trans hkl)⟩

theorem pendingFrom_disjoint_upper {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Disjoint (pendingFrom C r k) (v10Upper C r i) := by
  classical
  exact Finset.disjoint_left.mpr fun _ hu hv => (mem_pendingFrom.mp hu).2 i hi hik hv

theorem realizesPre_shrink_pending {F : RunFrontier M} {base P Q : Finset Plane}
    {s : State10} {v : ℤ} (hQP : Q ⊆ P) (h : PrefixPrepay.RealizesPre F base P s v) :
    PrefixPrepay.RealizesPre F base Q s v := by
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, hv⟩ := h
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun x hx hb u hu hd => hp x hx hb u (hQP hu) hd, hv⟩

theorem soundDP10Pre_shrink_pending {F : RunFrontier M} {base P Q : Finset Plane}
    {dp : DP10} (hQP : Q ⊆ P) (h : PrefixPrepay.SoundDP10Pre F base P dp) :
    PrefixPrepay.SoundDP10Pre F base Q dp :=
  fun s hs hv => realizesPre_shrink_pending hQP (h s hs hv)

/-- Temporary future charges use the existing external budget. The physical vertices,
choices, flags and next slots are unchanged. -/
noncomputable def colStep_charge_future {F : RunFrontier M}
    {base pending A : Finset Plane} {p : RunColParams}
    (S : PrefixPrepay.ColStep F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te) :
    PrefixPrepay.ColStep (chargePrepaid F A hX hdef) base pending
      p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK := by
  classical
  have hpnot : S.pK ∉ A := fun h => Finset.disjoint_left.mp hfresh h (by simp [colNextProc])
  have hqnot : S.qK ∉ A := fun h => Finset.disjoint_left.mp hfresh h (by simp [colNextProc])
  have htnot : ∀ t, S.tCur = some t → t ∉ A := fun t ht ha =>
    Finset.disjoint_left.mp hfresh ha (by simp [colNextProc, mem_insOpt, ht])
  have hnbs (x : Plane) (hx : ∀ u ∈ A, dist x u ≠ 1) :
      unitNbs M.X x ∩ ((F.charged ∪ A) \ colFlanks S.sNext S.rCurNext S.rNextNext) =
        unitNbs M.X x ∩ (F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hn, hc | ha, hf⟩
      · exact ⟨hn, hc, hf⟩
      · exact False.elim (hx u ha (Finset.mem_filter.mp hn).2)
    · rintro ⟨hn, hc, hf⟩
      exact ⟨hn, Or.inl hc, hf⟩
  refine { S with
    hpK_fresh := ⟨S.hpK_fresh.1, ?_⟩
    hqK_fresh := ⟨S.hqK_fresh.1, ?_, S.hqK_fresh.2.2⟩
    htCur_fresh := fun t ht => ⟨(S.htCur_fresh t ht).1, (S.htCur_fresh t ht).2.1,
      ?_, (S.htCur_fresh t ht).2.2.2⟩
    hpK_ext := ?_
    hqK_ext := ?_
    htCur_ext := ?_
    hnext_flanks := ?_ }
  · exact fun h => (Finset.mem_union.mp h).elim S.hpK_fresh.2 hpnot
  · exact fun h => (Finset.mem_union.mp h).elim S.hqK_fresh.2.1 hqnot
  · exact fun h => (Finset.mem_union.mp h).elim (S.htCur_fresh t ht).2.2.1 (htnot t ht)
  · change unitNbs M.X S.pK ∩ ((F.charged ∪ A) \ _) = ∅
    rw [hnbs S.pK hpA]
    exact S.hpK_ext
  · change (unitNbs M.X S.qK ∩ ((F.charged ∪ A) \ _)).card ≤ p.qExtK
    rw [hnbs S.qK hqA]
    exact S.hqK_ext
  · intro t ht
    apply le_trans (Finset.card_le_card ?_) (htA t ht)
    intro u hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    obtain ⟨hc, hf⟩ := Finset.mem_sdiff.mp hc
    refine Finset.mem_inter.mpr ⟨hn, ?_⟩
    exact (Finset.mem_union.mp hc).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hf⟩)) (Finset.mem_union_right _)
  · have hch : F.charged ⊆ (chargePrepaid F A hX hdef).charged := Finset.subset_union_left
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨hx, hf, hn⟩ := S.hnext_flanks.1 u hu
      refine ⟨hx, hf, ?_⟩
      intro x hxp hd
      rcases hn x hxp hd with h | h | ⟨hxp, hc | hb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hxp, Or.inl (hch hc)⟩)
      · exact Or.inr (Or.inr ⟨hxp, Or.inr hb⟩)
    · intro u hu
      obtain ⟨hx, hf, hn⟩ := S.hnext_flanks.2.1 u hu
      refine ⟨hx, hf, ?_⟩
      intro x hxp hd
      rcases hn x hxp hd with h | ⟨hxp, hr | hc | hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨hxp, Or.inl hr⟩
      · exact Or.inr ⟨hxp, Or.inr (Or.inl (hch hc))⟩
      · exact Or.inr ⟨hxp, Or.inr (Or.inr hb)⟩
    · intro u hu
      obtain ⟨hx, hf, hn⟩ := S.hnext_flanks.2.2 u hu
      refine ⟨hx, hf, ?_⟩
      intro x hxp hd
      rcases hn x hxp hd with h | ⟨hxp, hc | hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨hxp, Or.inl (hch hc)⟩
      · exact Or.inr ⟨hxp, Or.inr hb⟩

/-- Future-flank prepayment is a charge/swap conjugation of the already verified
column step. Its only extra numerical premise is the combined `te` bound, so the
DP table, choices and score are exactly unchanged. The resulting prefix may include
the newly processed merged apex. -/
theorem stepCol_prepay_tCur {F : RunFrontier M}
    {base pending A newBase : Finset Plane} {p : RunColParams}
    (S : PrefixPrepay.ColStep F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te)
    (hfl : Disjoint A (colFlanks S.sNext S.rCurNext S.rNextNext))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending))
    (hbase : base ⊆ F.proc) {dp : DP10}
    (hdp : PrefixPrepay.SoundDP10Pre F base pending dp) :
    let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
    PrefixPrepay.SoundDP10Pre (eraseChargedRun S'.nextFrontier A) newBase A (stepColP p dp) := by
  classical
  let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
  have hdp' : PrefixPrepay.SoundDP10Pre (chargePrepaid F A hX hdef) base pending dp :=
    fun kv hkv hgt => realizesPre_chargePrepaid hX hdef hcontact (hdp kv hkv hgt)
  have hstep := PrefixPrepay.SoundDP10Pre.stepCol S' hbase hdp'
  apply PrefixPrepay.SoundDP10Pre.preSwap hstep.forget hX
  intro _ _ _ u hu _
  apply charged_persists_outside_next_flanks S' (Finset.mem_union_right _ hu)
  exact fun hn => Finset.disjoint_left.mp hfl hu hn

/-- The paid prefix is allowed to grow by exactly the current merged apex. -/
theorem stepCol_prepay_tCur_grows {F : RunFrontier M}
    {base pending A : Finset Plane} {p : RunColParams}
    (S : PrefixPrepay.ColStep F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te)
    (hfl : Disjoint A (colFlanks S.sNext S.rCurNext S.rNextNext))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending))
    (hbase : base ⊆ F.proc) {dp : DP10}
    (hdp : PrefixPrepay.SoundDP10Pre F base pending dp) :
    let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
    PrefixPrepay.SoundDP10Pre (eraseChargedRun S'.nextFrontier A)
      (insOpt S.tCur base) A (stepColP p dp) :=
  stepCol_prepay_tCur S hX hdef hfresh hpA hqA htA hfl hcontact hbase hdp

theorem pendingFrom_upper_after {k : ℕ} {u : Plane} (hu : u ∈ pendingFrom C r k) :
    ∃ j, k < j ∧ 1 ≤ j ∧ j + 2 ≤ intLen C r ∧ u ∈ v10Upper C r j := by
  obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u (pendingFrom_subset k hu)
  have hjk : k < j := by
    by_contra hn
    exact (mem_pendingFrom.mp hu).2 j hj (by omega) hU
  exact ⟨j, hjk, hj, hjD, hU⟩

theorem pendingFrom_subset_X (k : ℕ) : pendingFrom C r k ⊆ M.X := by
  intro u hu
  obtain ⟨j, _, _, _, hU⟩ := pendingFrom_upper_after hu
  exact apexUpper_mem_X hU

theorem pendingFrom_not_p (hS : CleanStrip C r) {k i : ℕ} (hi : i ≤ intLen C r)
    {u : Plane} (hu : u ∈ pendingFrom C r k) : u ≠ ivP C r i := by
  obtain ⟨j, _, hj, hjD, hU⟩ := pendingFrom_upper_after hu
  exact upper_ne_p hS hj hjD hi hU

theorem pendingFrom_not_q (hS : CleanStrip C r) {k i : ℕ} (hi : i < intLen C r)
    {u : Plane} (hu : u ∈ pendingFrom C r k) : u ≠ ivQ C r i := by
  obtain ⟨j, _, hj, hjD, hU⟩ := pendingFrom_upper_after hu
  exact upper_ne_q hS hj hjD hi hU

theorem pendingFrom_not_adj_p (hS : CleanStrip C r) {k i : ℕ} (hi : i ≤ k)
    {u : Plane} (hu : u ∈ pendingFrom C r k) : dist (ivP C r i) u ≠ 1 := by
  obtain ⟨j, hjk, hj, hjD, hU⟩ := pendingFrom_upper_after hu
  exact (upper_far_p_left hS hj hjD (by omega) hU).2.1

theorem pendingFrom_not_adj_q (hS : CleanStrip C r) {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k)
    {u : Plane} (hu : u ∈ pendingFrom C r k) : dist (ivQ C r i) u ≠ 1 := by
  obtain ⟨j, hjk, hj, hjD, hU⟩ := pendingFrom_upper_after hu
  by_cases hgap : i + 2 ≤ j
  · exact (upper_far_q_left hS hj hjD hgap hU).2.1
  have he : j = i + 1 := by omega
  have hi1 : 1 ≤ i := by omega
  intro hd
  have heq : u = mergedApex C r i := by
    have heq := (upper_adj_prev_iff hS hj hjD hU).mp (by simpa [he] using hd)
    simpa [he] using heq
  have hm : MergedAt C r i := ⟨heq ▸ apexUpper_mem_X hU,
    fun hn => upper_ne_p hS hj hjD (by omega) hU (heq.trans hn)⟩
  have hv := merged_mem_v10Upper_left hS hi1 (by omega) hm
  exact (mem_pendingFrom.mp hu).2 i hi1 hi (heq ▸ hv)

/-- Shrinking the pending region makes it disjoint from the entire processed clean
prefix, including all already selected merged apices. -/
theorem pendingFrom_not_processed (hS : CleanStrip C r) {base : Finset Plane} {k : ℕ}
    (hkD : k + 2 ≤ intLen C r)
    (hbase : ∀ u ∈ entryPending C r, u ∉ base) {u : Plane}
    (hu : u ∈ pendingFrom C r k) : ¬ ProcessedAt C r base k u := by
  rintro (hb | ⟨j, _, hj, hp | hq⟩ | ⟨j, hj, hjk, hm, ht⟩)
  · exact hbase u (pendingFrom_subset k hu) hb
  · exact pendingFrom_not_p hS (by omega) hu hp
  · exact pendingFrom_not_q hS (by omega) hu hq
  · have htU := merged_mem_v10Upper_left hS hj (by omega) hm
    exact (mem_pendingFrom.mp hu).2 j hj (by omega) (ht ▸ htU)

/-- The same exact route budget includes every as-yet unvisited pending flank.
The old `uS` slot is excluded because its own upper column has already been visited. -/
theorem v10RouteAt_prepaid_charged (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    {ch : Finset Plane} (hL : Disjoint ch (v10SlotSet C r m))
    (hR : Disjoint ch (v10SlotSet C r (m + 1)))
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hSfresh : (v10RouteAt C r m).uS = true → v10RightPoint C r (m - 1) ∉ ch)
    (hno : (v10RouteAt C r m).uR = false) :
    (unitNbs M.X (mergedApex C r m) ∩ (ch ∪ pendingFrom C r (m + 1))).card ≤
      (v10RouteAt C r m).budget.value := by
  classical
  apply v10RouteAt_charged_without_lookahead hS hm hend hreal ht
  · exact Finset.disjoint_union_left.mpr ⟨hL,
      (pendingFrom_disjoint_upper hm (by omega)).mono_right (v10SlotSet_subset hS hm (by omega))⟩
  · exact Finset.disjoint_union_left.mpr ⟨hR,
      (pendingFrom_disjoint_upper (by omega) le_rfl).mono_right (v10SlotSet_subset hS (by omega) hend)⟩
  · intro h
    exact (Finset.mem_union.mp h).elim hqL (fun h => pendingFrom_not_q hS (by omega) h rfl)
  · intro h
    exact (Finset.mem_union.mp h).elim hqR (fun h => pendingFrom_not_q hS (by omega) h rfl)
  · intro hs hp
    rcases Finset.mem_union.mp hp with hc | ha
    · exact hSfresh hs hc
    · obtain ⟨_, hcol, _, hprev, _⟩ := v10RouteAt_right_star hs
      have hm2 : 2 ≤ m := by
        by_contra hn
        have he : m = 1 := by omega
        have hc0 := (v10ColState_st2_iff _).mp hprev
        have hc1 := ((v10ColState_st1R_iff _).mp hcol).1
        simp only [v10Upper, he, Nat.sub_self, Nat.zero_sub] at hc0 hc1
        omega
      exact (mem_pendingFrom.mp ha).2 (m - 1) (by omega) (by omega)
        (v10RightPoint_mem hS (by omega) (by omega) (by simp [hprev, V10ColState.hasR]))
  · exact hno

/-- Unvisited pending flanks have no contact with vertices introduced in an
already processed clean prefix. Only the original incoming prefix can touch them. -/
theorem pendingFrom_contact_base (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    {x u : Plane} (hx : ProcessedAt C r base m x)
    (hu : u ∈ pendingFrom C r (m + 1)) (hd : dist x u = 1) : x ∈ base := by
  rcases hx with hb | ⟨i, _, hi, rfl | rfl⟩ | ⟨i, _, hi, ht, rfl⟩
  · exact hb
  · exact False.elim (pendingFrom_not_adj_p hS (by omega) hu hd)
  · exact False.elim (pendingFrom_not_adj_q hS (by omega) (by omega) hu hd)
  · obtain ⟨j, hj, _, hjD, hU⟩ := pendingFrom_upper_after hu
    exact False.elim ((merged_far_upper hS (by omega : i + 3 ≤ j) hjD ht hU).ne' hd)

/-- Slot locations suffice for pending/deferred disjointness; no non-adjacency
certificate for an arbitrary upper vertex is required. -/
theorem pendingFrom_disjoint_deferred (hS : CleanStrip C r) {F : RunFrontier M}
    {base : Finset Plane} {m : ℕ} (hend : m + 3 ≤ intLen C r)
    (hbase : ∀ u ∈ entryPending C r, u ∉ base)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r base m x)
    (hslots : ∀ u, F.sPrev = some u ∨ F.rCur = some u ∨ F.rNext = some u →
      ∃ i, 1 ≤ i ∧ i ≤ m + 1 ∧ u ∈ v10Upper C r i) :
    Disjoint (pendingFrom C r (m + 1)) (runDeferred F) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hd
  have hnp : u ∉ F.proc := fun hp =>
    pendingFrom_not_processed hS hend hbase hu (processedAt_mono (by omega) (hproc u hp))
  rcases mem_deferred.mp hd with hp | hq | ht | hs | hr | hrn
  · exact hnp (hp ▸ F.hp_mem)
  · exact hnp (hq ▸ F.hq_mem)
  · exact hnp (F.ht_mem u ht).1
  · obtain ⟨i, hi, him, hU⟩ := hslots u (Or.inl hs)
    exact (mem_pendingFrom.mp hu).2 i hi him hU
  · obtain ⟨i, hi, him, hU⟩ := hslots u (Or.inr (Or.inl hr))
    exact (mem_pendingFrom.mp hu).2 i hi him hU
  · obtain ⟨i, hi, him, hU⟩ := hslots u (Or.inr (Or.inr hrn))
    exact (mem_pendingFrom.mp hu).2 i hi him hU

/-- Without a lookahead slot, both next flanks belong to visited upper columns,
so the new pending set survives the charge/swap step without an extra DP cost. -/
theorem pendingFrom_disjoint_next_flanks {m : ℕ} (hm : 1 ≤ m)
    {sNext rCurNext : Option Plane}
    (hs : ∀ u, sNext = some u → u ∈ v10Upper C r m)
    (hr : ∀ u, rCurNext = some u → u ∈ v10Upper C r (m + 1)) :
    Disjoint (pendingFrom C r (m + 1)) (colFlanks sNext rCurNext none) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hf
  simp only [colFlanks, mem_insOpt, Finset.notMem_empty, or_false] at hf
  rcases hf with hs' | hr' | hn
  · exact (mem_pendingFrom.mp hu).2 m hm (by omega) (hs u hs')
  · exact (mem_pendingFrom.mp hu).2 (m + 1) (by omega) le_rfl (hr u hr')
  · cases hn

#print axioms pendingFrom_contact_base
#print axioms pendingFrom_disjoint_deferred
#print axioms pendingFrom_disjoint_next_flanks

/-- An open left slot after an unmerged pair avoids every earlier upper set.
Consequently it remains in the dynamic pending region until its own column. -/
theorem openLeft_mem_pendingFrom (hS : CleanStrip C r) {j : ℕ} (hj : 2 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hn : ¬ MergedAt C r (j - 1))
    {u : Plane} (hu : v10LeftSlot C r j = some u) :
    u ∈ pendingFrom C r (j - 1) := by
  classical
  have hU := v10LeftSlot_mem hS (by omega) hend hu
  apply mem_pendingFrom.mpr
  refine ⟨later_slot_pending hS hj hend (mem_insOpt.mpr (Or.inl hu)), ?_⟩
  intro i hi hij hv
  by_cases hgap : i + 2 ≤ j
  · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS hi hgap hend) hv hU
  · have hei : i = j - 1 := by omega
    have hd := upper_not_prev_of_unmerged hS (by omega) hend hn hU
    rw [v10Upper_eq hi] at hv
    exact hd (by simpa [hei] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2)

/-- The two extremal upper slots of a triple column are strictly more than unit
separated, even when its left slot is not a merged apex. -/
theorem st3_slots_not_adj (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hst : v10ColState C r j = .st3)
    {u v : Plane} (hu : v10LeftSlot C r j = some u) (hv : v10RightSlot C r j = some v) :
    dist u v ≠ 1 := by
  have hL : (v10ColState C r j).hasL = true := by simp [hst, V10ColState.hasL]
  have hR : (v10ColState C r j).hasR = true := by simp [hst, V10ColState.hasR]
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj hend (v10_positive_of_slot (Or.inl hL))
  have hlu : A.l = u := by simpa [v10LeftSlot, hL, v10LeftPoint, hA] using hu
  have hrv : A.s = v := by simpa [v10RightSlot, hR, v10RightPoint, hA] using hv
  have hcard := (v10ColState_st3_iff hS hj hend).mp hst
  have hg := A.gap
  change ((v10Upper C r j).card - 1 : ℕ) * (Real.pi / 3) ≤ A.aL - A.aR at hg
  rw [hcard] at hg
  norm_num at hg
  have hstrict := A.strict hS (by omega)
  have hsep := uVec_dist_ge_sqrt3
    (θ₁ := walkAngle C (deg3Idx C r) (j - 1 + 1) + A.aR)
    (θ₂ := walkAngle C (deg3Idx C r) (j - 1 + 1) + A.aL)
    (by linarith) (by linarith [Real.pi_pos])
  have hd : Real.sqrt 3 ≤ dist u v := by
    rw [← hlu, ← hrv, A.hl_rep, A.hs_rep, dist_add_left, dist_comm]
    exact hsep
  intro he
  rw [he] at hd
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

/-- Closing the incoming merge at a triple column is compatible with an open left
slot: that slot cannot touch the newly processed outgoing merged apex. -/
theorem st3_left_not_adj_merged (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 3 ≤ intLen C r) (hst : v10ColState C r j = .st3)
    (hm : MergedAt C r j) {u : Plane} (hu : v10LeftSlot C r j = some u) :
    dist u (mergedApex C r j) ≠ 1 :=
  st3_slots_not_adj hS hj (by omega) hst hu (v10RightSlot_merge hS hj hend hm)

/-- Reserving one genuinely external neighbor reduces the charged external count by
one. This supports physical old-flank contacts without changing a frozen table edge. -/
theorem charged_external_discount {t u : Plane} {ch : Finset Plane} {n : ℕ}
    (hu : u ∈ unitNbs M.X t) (hn : u ∉ ch)
    (hcard : (unitNbs M.X t ∩ insert u ch).card ≤ n + 1) :
    (unitNbs M.X t ∩ ch).card ≤ n := by
  classical
  have he : unitNbs M.X t ∩ insert u ch = insert u (unitNbs M.X t ∩ ch) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, rfl | hc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hc⟩
    · rintro (rfl | ⟨hx, hc⟩)
      · exact ⟨hu, Or.inl rfl⟩
      · exact ⟨hx, Or.inr hc⟩
  rw [he, Finset.card_insert_of_notMem (fun h => hn (Finset.mem_inter.mp h).2)] at hcard
  omega

#print axioms openLeft_mem_pendingFrom
#print axioms st3_slots_not_adj
#print axioms st3_left_not_adj_merged
#print axioms charged_external_discount

/-- Degree four excludes every upper neighbor from every interior boundary vertex's
unit neighborhood, including the two boundary vertices directly below its parent. -/
theorem upper_not_adj_interior_p (hS : CleanStrip C r) {j i : ℕ}
    (hj : 1 ≤ j) (hjD : j + 2 ≤ intLen C r) (hi : 1 ≤ i) (hiD : i < intLen C r)
    {u : Plane} (hu : u ∈ v10Upper C r j) : dist (ivP C r i) u ≠ 1 := by
  have hN : unitNbs M.X (ivP C r i) =
      {ivP C r (i - 1), ivP C r (i + 1), ivQ C r (i - 1), ivQ C r i} := by
    have h := (deg4_tri_tri_unitNbs C (intVert C r i) (hS.hdeg i hi hiD)
      (by rw [← show i - 1 + 1 = i by omega, prev_intVert_succ]; exact hS.htri (i - 1) (by omega))
      (hS.htri i hiD)).2.2.2.2.2.2.2
    rw [← show i - 1 + 1 = i by omega, prev_intVert_succ, next_intVert] at h
    simpa only [ivP, ivQ, show i - 1 + 1 = i by omega] using h
  intro hd
  have hmem : u ∈ unitNbs M.X (ivP C r i) := Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, hd⟩
  rw [hN] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hp | hp | hq | hq
  · exact upper_ne_p hS hj hjD (by omega) hu hp
  · exact upper_ne_p hS hj hjD (by omega) hu hp
  · exact upper_ne_q hS hj hjD (by omega) hu hq
  · exact upper_ne_q hS hj hjD hiD hu hq

/-- The next unmerged left slot can see only the immediately preceding processed
merged apex, besides the incoming prefix. That contact is prepaid or tracked. -/
theorem nextLeft_processed_contacts (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (hn : ¬ MergedAt C r m)
    {u x : Plane} (hu : v10LeftSlot C r (m + 1) = some u)
    (hx : ProcessedAt C r base m x) (hd : dist x u = 1) :
    x ∈ base ∨ (2 ≤ m ∧ MergedAt C r (m - 1) ∧ x = mergedApex C r (m - 1)) := by
  have hU := v10LeftSlot_mem hS (by omega) hend hu
  rcases hx with hb | ⟨i, hi, him, rfl | rfl⟩ | ⟨i, hi, him, ht, rfl⟩
  · exact Or.inl hb
  · exact False.elim (upper_not_adj_interior_p hS (by omega) hend hi (by omega) hU hd)
  · by_cases he : i = m
    · subst i
      exact False.elim (upper_not_prev_of_unmerged hS (by omega) hend (by simpa using hn) hU hd)
    · exact False.elim ((upper_far_q_left hS (by omega) hend (show i + 2 ≤ m + 1 by omega) hU).2.1 hd)
  · by_cases he : i = m - 1
    · exact Or.inr ⟨by omega, by simpa [he] using ht, by rw [he]⟩
    · exact False.elim ((merged_far_upper hS (show i + 3 ≤ m + 1 by omega) hend ht hU).ne' hd)

/-- A lookahead left slot has no contact with any processed vertex introduced by the
clean run. The current merged apex, added by the next step, is handled separately. -/
theorem lookaheadLeft_processed_contacts (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hend : m + 4 ≤ intLen C r) {u x : Plane}
    (hu : v10LeftSlot C r (m + 2) = some u)
    (hx : ProcessedAt C r base m x) (hd : dist x u = 1) : x ∈ base := by
  have hU := v10LeftSlot_mem hS (by omega) hend hu
  rcases hx with hb | ⟨i, hi, him, rfl | rfl⟩ | ⟨i, _, him, ht, rfl⟩
  · exact hb
  · exact False.elim (upper_not_adj_interior_p hS (by omega) hend hi (by omega) hU hd)
  · exact False.elim ((upper_far_q_left hS (by omega) hend (show i + 2 ≤ m + 2 by omega) hU).2.1 hd)
  · exact False.elim ((merged_far_upper hS (show i + 3 ≤ m + 2 by omega) hend ht hU).ne' hd)

#print axioms upper_not_adj_interior_p
#print axioms nextLeft_processed_contacts
#print axioms lookaheadLeft_processed_contacts

theorem openRight_card_ge_two (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 2 ≤ intLen C r) (hn : ¬ MergedAt C r m)
    {u : Plane} (hu : v10RightSlot C r m = some u) : 2 ≤ (v10Upper C r m).card := by
  have hR : (v10ColState C r m).hasR = true := by rw [← v10RightSlot_isSome, hu]; rfl
  cases hs : v10ColState C r m <;> simp [hs, V10ColState.hasR] at hR
  · exact ((v10ColState_st2_iff m).mp hs).ge
  · exact False.elim (hn (merged_of_st1R hm hs))
  · have hc := (v10ColState_st3_iff hS hm hend).mp hs
    omega

/-- The current open right slot sees only its parent and the incoming merged apex
inside the processed clean prefix. All older contacts are excluded geometrically. -/
theorem openRight_processed_contacts (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (hn : ¬ MergedAt C r m)
    {u x : Plane} (hu : v10RightSlot C r m = some u)
    (hx : ProcessedAt C r base m x) (hd : dist x u = 1) :
    x ∈ base ∨ x = ivQ C r m ∨
      (2 ≤ m ∧ MergedAt C r (m - 1) ∧ x = mergedApex C r (m - 1)) := by
  have hU := v10RightSlot_mem hS hm hend hu
  rcases hx with hb | ⟨i, hi, him, rfl | rfl⟩ | ⟨i, hi, him, ht, rfl⟩
  · exact Or.inl hb
  · exact False.elim (upper_not_adj_interior_p hS hm hend hi (by omega) hU hd)
  · by_cases he : i = m
    · exact Or.inr (Or.inl (by rw [he]))
    · by_cases he' : i = m - 1
      · exact False.elim ((v10RightSlot_not_prev hS hm hend hu) (by simpa [he'] using hd))
      · exact False.elim ((upper_far_q_left hS hm hend (show i + 2 ≤ m by omega) hU).2.1 hd)
  · by_cases he : i = m - 1
    · exact Or.inr (Or.inr ⟨by omega, by simpa [he] using ht, by rw [he]⟩)
    · have hR : (v10ColState C r m).hasR = true := by rw [← v10RightSlot_isSome, hu]; rfl
      obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hm hend (v10_positive_of_slot (Or.inr hR))
      have heu : A.s = u := by simpa [v10RightSlot, hR, v10RightPoint, hA] using hu
      have hsep := SpanUpperAngles.right_far_merged hS (show i + 2 ≤ m by omega) hend A
        (openRight_card_ge_two hS hm hend hn hu) ht
      rw [heu] at hsep
      exact False.elim (hsep.ne' hd)

#print axioms openRight_card_ge_two
#print axioms openRight_processed_contacts

/-- Every charge originates at entry, at an already processed vertex, or at an
upper slot of a completed column. This is stable under column steps and prepayment. -/
def ChargedAt (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (entryCharged proc : Finset Plane) (m : ℕ) (u : Plane) : Prop :=
  u ∈ entryCharged ∨ u ∈ proc ∨ ∃ i, 1 ≤ i ∧ i < m ∧ u ∈ v10Upper C r i

theorem chargedAt_mono {entryCharged proc proc' : Finset Plane} {m n : ℕ}
    (hp : proc ⊆ proc') (hm : m ≤ n) {u : Plane}
    (h : ChargedAt C r entryCharged proc m u) : ChargedAt C r entryCharged proc' n u := by
  rcases h with h | h | ⟨i, hi, him, hu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (hp h))
  · exact Or.inr (Or.inr ⟨i, hi, him.trans_le hm, hu⟩)

theorem chargedAt_not_p (hS : CleanStrip C r) {entryCharged proc : Finset Plane} {m j : ℕ}
    (hjD : j ≤ intLen C r) (hmD : m + 1 ≤ intLen C r)
    (hch : ivP C r j ∉ entryCharged) (hp : ivP C r j ∉ proc) :
    ¬ ChargedAt C r entryCharged proc m (ivP C r j) := by
  rintro (h | h | ⟨i, hi, him, hU⟩)
  · exact hch h
  · exact hp h
  · exact upper_ne_p hS hi (by omega) hjD hU rfl

theorem chargedAt_not_q (hS : CleanStrip C r) {entryCharged proc : Finset Plane} {m j : ℕ}
    (hjD : j < intLen C r) (hmD : m + 1 ≤ intLen C r)
    (hch : ivQ C r j ∉ entryCharged) (hp : ivQ C r j ∉ proc) :
    ¬ ChargedAt C r entryCharged proc m (ivQ C r j) := by
  rintro (h | h | ⟨i, hi, him, hU⟩)
  · exact hch h
  · exact hp h
  · exact upper_ne_q hS hi (by omega) hjD hU rfl

theorem chargedAt_not_merged (hS : CleanStrip C r) {entryCharged proc : Finset Plane} {m j : ℕ}
    (hmj : m ≤ j) (hjD : j + 3 ≤ intLen C r) (ht : MergedAt C r j)
    (hch : mergedApex C r j ∉ entryCharged) (hp : mergedApex C r j ∉ proc) :
    ¬ ChargedAt C r entryCharged proc m (mergedApex C r j) := by
  rintro (h | h | ⟨i, hi, him, hU⟩)
  · exact hch h
  · exact hp h
  · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS hi (show i + 2 ≤ j + 1 by omega) hjD)
      hU (merged_mem_v10Upper_right hS hjD ht)

theorem chargedAt_not_future_upper (hS : CleanStrip C r)
    {entryCharged proc : Finset Plane} {m j : ℕ} (hmj : m < j)
    (hjD : j + 2 ≤ intLen C r) {u : Plane} (hu : u ∈ v10Upper C r j)
    (hch : u ∉ entryCharged) (hp : u ∉ proc) :
    ¬ ChargedAt C r entryCharged proc m u := by
  rintro (h | h | ⟨i, hi, him, hU⟩)
  · exact hch h
  · exact hp h
  · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS hi (by omega) hjD) hU hu

/-- The current right slot is fresh even though its upper column is not strictly
future: its exclusion from the previous apex prevents an overlap with older uppers. -/
theorem chargedAt_not_right (hS : CleanStrip C r) {entryCharged proc : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) {u : Plane}
    (hu : v10RightSlot C r m = some u) (hch : u ∉ entryCharged) (hp : u ∉ proc) :
    ¬ ChargedAt C r entryCharged proc m u := by
  rintro (h | h | ⟨i, hi, him, hU⟩)
  · exact hch h
  · exact hp h
  · by_cases hgap : i + 2 ≤ m
    · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS hi hgap hend)
        hU (v10RightSlot_mem hS hm hend hu)
    · have he : i = m - 1 := by omega
      have hd := v10RightSlot_not_prev hS hm hend hu
      rw [v10Upper_eq hi] at hU
      exact hd (by simpa [he] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU).1).2)

/-- Closing the old active slots introduces charges only from completed columns.
Shrinking charged sets, including the prepayment swap, preserves this invariant. -/
theorem chargedAt_step {F F' : RunFrontier M} {entryCharged : Finset Plane} {m : ℕ}
    {tCur : Option Plane} {closeNow : Bool}
    (hch : ∀ u ∈ F.charged, ChargedAt C r entryCharged F.proc m u)
    (hproc : F.proc ⊆ F'.proc) (ht : ∀ t, tCur = some t → t ∈ F'.proc)
    (hslots : ∀ u, F.sPrev = some u ∨ F.rCur = some u →
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ u ∈ v10Upper C r i)
    (hch' : F'.charged ⊆ colNextCharged F tCur closeNow) :
    ∀ u ∈ F'.charged, ChargedAt C r entryCharged F'.proc (m + 1) u := by
  intro u hu
  have h := hch' hu
  have hbase : ∀ v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
      (insert F.pPrev (insert F.qPrev F.charged)))), ChargedAt C r entryCharged F'.proc (m + 1) v := by
    intro v hv
    simp only [mem_insOpt, Finset.mem_insert] at hv
    rcases hv with hs | hr | ht' | hp | hq | hc
    · obtain ⟨i, hi, him, hU⟩ := hslots v (Or.inl hs)
      exact Or.inr (Or.inr ⟨i, hi, by omega, hU⟩)
    · obtain ⟨i, hi, him, hU⟩ := hslots v (Or.inr hr)
      exact Or.inr (Or.inr ⟨i, hi, by omega, hU⟩)
    · exact Or.inr (Or.inl (hproc (F.ht_mem v ht').1))
    · exact Or.inr (Or.inl (hproc (hp ▸ F.hp_mem)))
    · exact Or.inr (Or.inl (hproc (hq ▸ F.hq_mem)))
    · exact chargedAt_mono hproc (by omega) (hch v hc)
  unfold colNextCharged at h
  split at h
  · rcases mem_insOpt.mp h with ht' | hb
    · exact Or.inr (Or.inl (ht u ht'))
    · exact hbase u hb
  · exact hbase u h

#print axioms chargedAt_mono
#print axioms chargedAt_not_p
#print axioms chargedAt_not_q
#print axioms chargedAt_not_merged
#print axioms chargedAt_not_future_upper
#print axioms chargedAt_not_right
#print axioms chargedAt_step

theorem initStep1Charged_cases {F : Frontier M} {q : Plane} {merge hasL : Bool} {u : Plane}
    (h : u ∈ initStep1Charged F q merge hasL) :
    u = q ∨ u = F.pCur ∨ F.qCur = some u ∨ F.sCur = some u ∨ u ∈ F.charged := by
  classical
  cases merge <;> cases hasL <;>
    simp only [initStep1Charged, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false, Finset.mem_insert, mem_insOpt] at h <;> tauto

/-- The first-column constructor preserves the erasure of every pending future slot.
Shared incoming slots are disjoint from the pending region by construction. -/
theorem canonicalInit_pending_fresh (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : Frontier M} {P : Finset Plane}
    (H : CanonicalEntryPrefix C r (prepayFrontier F P))
    (hshared : SharedEntry C r F) (hP : UpperPending C r P)
    (hleft : Disjoint P (insOpt (firstLeftSlot C r) ∅)) {u : Plane} (hu : u ∈ P) :
    u ∉ (canonicalInitStep hS hend H (show SharedEntry C r (prepayFrontier F P) from hshared)).nextFrontier.charged := by
  classical
  intro hc
  have h := initStep1Charged_cases (Finset.mem_sdiff.mp hc).1
  obtain ⟨j, hj, hjD, hU⟩ := hP u hu
  change u = ivQ C r 0 ∨ u = F.pCur ∨ F.qCur = some u ∨ F.sCur = some u ∨
    u ∈ F.charged \ P at h
  rcases h with hq | hp | hq | hs | hc
  · exact upper_ne_q hS hj hjD (by omega) hU hq
  · have hp0 : F.pCur = ivP C r 0 := H.hp
    exact upper_ne_p hS hj hjD (by omega) hU (hp.trans hp0)
  · exact upper_ne_q hS hj hjD (by omega) hU (H.hq u hq)
  · exact Finset.disjoint_left.mp hleft hu
      (mem_insOpt.mpr (Or.inl (firstLeftSlot_shared hshared hs)))
  · exact (Finset.mem_sdiff.mp hc).2 hu

/-- Initial charges come only from the incoming charged set and the three boundary
slots which the exact initializer closes. -/
theorem canonicalInit_charged_origin (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : Frontier M} {P : Finset Plane}
    (H : CanonicalEntryPrefix C r (prepayFrontier F P))
    (hshared : SharedEntry C r F) {u : Plane}
    (hu : u ∈ (canonicalInitStep hS hend H
      (show SharedEntry C r (prepayFrontier F P) from hshared)).nextFrontier.charged) :
    u ∈ F.charged ∨ u = ivP C r 0 ∨ u = ivQ C r 0 ∨ F.sCur = some u := by
  have h := initStep1Charged_cases (Finset.mem_sdiff.mp hu).1
  change u = ivQ C r 0 ∨ u = F.pCur ∨ F.qCur = some u ∨ F.sCur = some u ∨
    u ∈ F.charged \ P at h
  rcases h with hq | hp | hq | hs | hc
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inl (hp.trans H.hp))
  · exact Or.inr (Or.inr (Or.inl (H.hq u hq)))
  · exact Or.inr (Or.inr (Or.inr hs))
  · exact Or.inl (Finset.mem_sdiff.mp hc).1

#print axioms initStep1Charged_cases
#print axioms canonicalInit_pending_fresh
#print axioms canonicalInit_charged_origin

theorem future_upper_not_processed (hS : CleanStrip C r) {base : Finset Plane} {m j : ℕ}
    (hmj : m < j) (hjD : j + 2 ≤ intLen C r) {u : Plane}
    (hu : u ∈ v10Upper C r j) (hb : u ∉ base) : ¬ ProcessedAt C r base m u := by
  rintro (h | ⟨i, _, him, hp | hq⟩ | ⟨i, _, him, ht, he⟩)
  · exact hb h
  · exact upper_ne_p hS (by omega) hjD (by omega) hu hp
  · exact upper_ne_q hS (by omega) hjD (by omega) hu hq
  · have hd := (upper_far_q_left hS (by omega) hjD (show i + 2 ≤ j by omega) hu).2.1
    rw [he] at hd
    exact hd (mergedApex_dist_left C r i)

theorem current_right_not_processed (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) {u : Plane}
    (hu : v10RightSlot C r m = some u) (hb : u ∉ base) : ¬ ProcessedAt C r base m u := by
  have hU := v10RightSlot_mem hS hm hend hu
  rintro (h | ⟨i, _, him, hp | hq⟩ | ⟨i, _, him, ht, he⟩)
  · exact hb h
  · exact upper_ne_p hS hm hend (by omega) hU hp
  · exact upper_ne_q hS hm hend (by omega) hU hq
  · by_cases hgap : i + 2 ≤ m
    · have hd := (upper_far_q_left hS hm hend hgap hU).2.1
      rw [he] at hd
      exact hd (mergedApex_dist_left C r i)
    · have hei : i = m - 1 := by omega
      have hd := v10RightSlot_not_prev hS hm hend hu
      rw [he, ← hei] at hd
      exact hd (mergedApex_dist_left C r i)

/-- Exact geometric options introduced by a column. -/
noncomputable def columnMerged (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Option Plane := by
  classical
  exact if MergedAt C r m then some (mergedApex C r m) else none

noncomputable def columnRightOpen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Option Plane := by
  classical
  exact if MergedAt C r m then none else v10RightSlot C r m

noncomputable def columnLeftOpen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Option Plane := by
  classical
  exact if MergedAt C r m then none else v10LeftSlot C r (m + 1)

theorem columnMerged_some {m : ℕ} {t : Plane} :
    columnMerged C r m = some t ↔ MergedAt C r m ∧ t = mergedApex C r m := by
  classical
  simp [columnMerged, eq_comm]

theorem columnRightOpen_some {m : ℕ} {u : Plane} :
    columnRightOpen C r m = some u ↔ ¬ MergedAt C r m ∧ v10RightSlot C r m = some u := by
  classical
  by_cases hm : MergedAt C r m <;> simp [columnRightOpen, hm]

theorem columnLeftOpen_some {m : ℕ} {u : Plane} :
    columnLeftOpen C r m = some u ↔ ¬ MergedAt C r m ∧ v10LeftSlot C r (m + 1) = some u := by
  classical
  by_cases hm : MergedAt C r m <;> simp [columnLeftOpen, hm]

theorem columnRightOpen_pending (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 2 ≤ intLen C r) {u : Plane} (hu : columnRightOpen C r m = some u) :
    u ∈ entryPending C r := by
  obtain ⟨_, hu⟩ := columnRightOpen_some.mp hu
  by_cases hm1 : m = 1
  · subst m
    exact entryPending_right hS hend hu
  · exact later_slot_pending hS (by omega) hend
      (mem_insOpt.mpr (Or.inr (mem_insOpt.mpr (Or.inl hu))))

theorem columnLeftOpen_pending (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) {u : Plane} (hu : columnLeftOpen C r m = some u) :
    u ∈ pendingFrom C r m := by
  obtain ⟨hn, hu⟩ := columnLeftOpen_some.mp hu
  simpa only [Nat.add_sub_cancel] using openLeft_mem_pendingFrom hS (by omega) hend
    (by simpa using hn) hu

#print axioms future_upper_not_processed
#print axioms current_right_not_processed
#print axioms columnMerged_some
#print axioms columnRightOpen_some
#print axioms columnLeftOpen_some
#print axioms columnRightOpen_pending
#print axioms columnLeftOpen_pending

theorem columnRightOpen_spec (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hanchor : anchor ⊆ F.proc) (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hq : F.qPrev = ivQ C r m)
    (hprev : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1)))
    {u : Plane} (hu : columnRightOpen C r m = some u) :
    u ∈ M.X ∧ u ∉ colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) ∧
      ∀ x ∈ colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m),
        dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨
          (x ∈ F.proc ∧ x ∈ anchor ∧ u ∈ entryPending C r) := by
  have hpen := columnRightOpen_pending hS hm (by omega) hu
  obtain ⟨hn, hr⟩ := columnRightOpen_some.mp hu
  have hU := v10RightSlot_mem hS hm (by omega) hr
  have hnone : columnMerged C r m = none := by simp [columnMerged, hn]
  refine ⟨apexUpper_mem_X hU, ?_, ?_⟩
  · intro h
    simp only [colNextProc, hnone, insOpt, Finset.mem_insert] at h
    rcases h with hp | hq' | hx
    · exact upper_ne_p hS hm (by omega) (by omega) hU hp
    · exact upper_ne_q hS hm (by omega) (by omega) hU hq'
    · exact current_right_not_processed hS hm (by omega) hr (hfresh u hpen) (hproc u hx)
  · intro x hx hd
    simp only [colNextProc, hnone, insOpt, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact False.elim (upper_not_adj_interior_p hS hm (by omega) (by omega) (by omega) hU hd)
    · exact False.elim (upper_not_next_of_unmerged hS hm (by omega) hn hU hd)
    · rcases openRight_processed_contacts hS hm (by omega) hn hr (hproc x hx) hd with hb | he | ⟨hm2, ht, he⟩
      · exact Or.inr (Or.inr ⟨hanchor hb, hb, hpen⟩)
      · exact Or.inl (he.trans hq.symm)
      · by_cases h3 : v10ColState C r m = .st3
        · have hl : v10LeftSlot C r m = some (mergedApex C r (m - 1)) := by
            simpa only [show m - 1 + 1 = m by omega] using
              v10LeftSlot_merge hS (by omega : m - 1 + 3 ≤ intLen C r) ht
          exact False.elim (st3_slots_not_adj hS hm (by omega) h3 hl hr (by simpa [he] using hd))
        · exact Or.inr (Or.inl (by rw [he]; exact hprev hm2 ht h3))

theorem columnLeftOpen_spec (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (htrack : 2 ≤ m → MergedAt C r (m - 1) →
      F.rNext = v10LeftSlot C r (m + 1) ∨ mergedApex C r (m - 1) ∈ base)
    {u : Plane} (hu : columnLeftOpen C r m = some u) :
    u ∈ M.X ∧ u ∉ colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) ∧
      ∀ x ∈ colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m),
        dist x u = 1 → x = ivQ C r (m + 1) ∨
          (x ∈ F.proc ∧ (F.rNext = some u ∨ (x ∈ base ∧ u ∈ pendingFrom C r m) ∨
            (x ∈ anchor ∧ u ∈ entryPending C r))) := by
  have hpend := columnLeftOpen_pending hS hm hend hu
  have hpen := pendingFrom_subset m hpend
  obtain ⟨hn, hl⟩ := columnLeftOpen_some.mp hu
  have hU := v10LeftSlot_mem hS (by omega) hend hl
  have hnone : columnMerged C r m = none := by simp [columnMerged, hn]
  refine ⟨apexUpper_mem_X hU, ?_, ?_⟩
  · intro h
    simp only [colNextProc, hnone, insOpt, Finset.mem_insert] at h
    rcases h with hp | hq | hx
    · exact upper_ne_p hS (by omega) hend (by omega) hU hp
    · exact upper_ne_q hS (by omega) hend (by omega) hU hq
    · exact future_upper_not_processed hS (by omega) hend hU (hfresh u hpen) (hproc u hx)
  · intro x hx hd
    simp only [colNextProc, hnone, insOpt, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact False.elim (upper_not_adj_interior_p hS (by omega) hend (by omega) (by omega) hU hd)
    · exact Or.inl rfl
    · right
      refine ⟨hx, ?_⟩
      rcases nextLeft_processed_contacts hS hm hend hn hl (hproc x hx) hd with hb | ⟨hm2, ht, he⟩
      · exact Or.inr (Or.inr ⟨hb, hpen⟩)
      · rcases htrack hm2 ht with hrn | hb
        · exact Or.inl (hrn.trans hl)
        · exact Or.inr (Or.inl ⟨he ▸ hb, hpend⟩)

#print axioms columnRightOpen_spec
#print axioms columnLeftOpen_spec

theorem lookaheadLeft_spec (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 4 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hn : ¬ MergedAt C r (m + 1))
    {u : Plane} (hu : v10LeftSlot C r (m + 2) = some u) :
    u ∈ M.X ∧ u ∉ colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) ∧
      ∀ x ∈ colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m),
        dist x u = 1 → columnMerged C r m = some x ∨
          (x ∈ F.proc ∧ x ∈ anchor ∧ u ∈ entryPending C r) := by
  have hU := v10LeftSlot_mem hS (by omega) hend hu
  have hpen := later_slot_pending hS (by omega) hend (mem_insOpt.mpr (Or.inl hu))
  refine ⟨apexUpper_mem_X hU, ?_, ?_⟩
  · intro h
    simp only [colNextProc, Finset.mem_insert, mem_insOpt] at h
    rcases h with hp | hq | ht | hx
    · exact upper_ne_p hS (by omega) hend (by omega) hU hp
    · exact upper_ne_q hS (by omega) hend (by omega) hU hq
    · obtain ⟨_, he⟩ := columnMerged_some.mp ht
      have hd := (upper_far_q_left hS (by omega) hend (show m + 2 ≤ m + 2 from le_rfl) hU).2.1
      rw [he] at hd
      exact hd (mergedApex_dist_left C r m)
    · exact future_upper_not_processed hS (by omega) hend hU (hfresh u hpen) (hproc u hx)
  · intro x hx hd
    simp only [colNextProc, Finset.mem_insert, mem_insOpt] at hx
    rcases hx with rfl | rfl | ht | hx
    · exact False.elim (upper_not_adj_interior_p hS (by omega) hend (by omega) (by omega) hU hd)
    · have hn' : ¬ MergedAt C r (m + 2 - 1) := by simpa [show m + 2 - 1 = m + 1 by omega] using hn
      exact False.elim (upper_not_prev_of_unmerged hS (by omega) hend hn' hU (by simpa [show m + 2 - 1 = m + 1 by omega] using hd))
    · exact Or.inl ht
    · exact Or.inr ⟨hx, lookaheadLeft_processed_contacts hS hend hu (hproc x hx) hd, hpen⟩

/-- A left-star route has no merge across its singleton-left middle column. -/
theorem v10RouteAt_left_star_next_unmerged (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 4 ≤ intLen C r)
    (hu : (v10RouteAt C r m).uR = true) : ¬ MergedAt C r (m + 1) := by
  intro ht
  have hs := (v10RouteAt_left_star hu).2.2.1
  have hR := (merged_has_slots hS (by omega) hend ht).1
  simp [hs, V10ColState.hasR] at hR

#print axioms lookaheadLeft_spec
#print axioms v10RouteAt_left_star_next_unmerged

theorem charged_future_slots (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor entryCharged : Finset Plane} {m j : ℕ} (hmj : m < j)
    (hend : j + 2 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hch : ∀ x ∈ F.charged, ChargedAt C r entryCharged F.proc m x)
    (hbase : ∀ u ∈ v10SlotSet C r j, u ∉ anchor)
    (hentry : Disjoint entryCharged (v10SlotSet C r j)) :
    Disjoint F.charged (v10SlotSet C r j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hc hu
  have hU := v10SlotSet_subset hS (by omega) hend hu
  exact chargedAt_not_future_upper hS hmj hend hU
    (fun h => Finset.disjoint_left.mp hentry h hu)
    (fun h => future_upper_not_processed hS hmj hend hU (hbase u hu) (hproc u h)) (hch u hc)

theorem charged_current_right (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor entryCharged : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hch : ∀ x ∈ F.charged, ChargedAt C r entryCharged F.proc m x)
    {u : Plane} (hu : v10RightSlot C r m = some u) (hbase : u ∉ anchor) (hentry : u ∉ entryCharged) :
    u ∉ F.charged := by
  intro hc
  exact chargedAt_not_right hS hm hend hu hentry
    (fun h => current_right_not_processed hS hm hend hu hbase (hproc u h)) (hch u hc)

/-- The exact apex budget follows from the charge-origin invariant and initial
freshness of future canonical slots. -/
theorem column_q_budget (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor entryCharged : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hch : ∀ x ∈ F.charged, ChargedAt C r entryCharged F.proc m x)
    (hbase : ∀ u ∈ v10SlotSet C r (m + 1), u ∉ anchor)
    (hentry : Disjoint entryCharged (v10SlotSet C r (m + 1)))
    (hp : ivP C r (m + 1) ∉ F.charged) (hp' : ivP C r (m + 2) ∉ F.charged)
    (hq : F.qPrev = ivQ C r m) (hq' : ivQ C r (m + 2) ∉ F.charged)
    (flanks : Finset Plane) :
    (unitNbs M.X (ivQ C r (m + 1)) ∩ (F.charged \ flanks)).card ≤
      (v10ColState C r (m + 1)).qExt := by
  have hslots := charged_future_slots hS (by omega) hend hproc hch hbase hentry
  refine v10_q_charged_exact hS (by omega) hend hp hp' ?_ hq' ?_
  · simpa only [Nat.add_sub_cancel, ← hq] using F.hq_not_ch
  · intro u hu
    exact Or.inl (fun hc => Finset.disjoint_left.mp hslots hc hu)

#print axioms charged_future_slots
#print axioms charged_current_right
#print axioms column_q_budget

/-- Right-boundary normalization; mid-corner exits retain the geometric state. -/
def effectiveLast : V10ColState → V10ColState
  | .st1R => .st1X
  | c => c

theorem effectiveLast_first_singletons :
    effectiveLast (effectiveFirst .st1L) = .st1X ∧
    effectiveLast (effectiveFirst .st1R) = .st1X := ⟨rfl, rfl⟩

theorem effectiveLast_hasL (c : V10ColState) : (effectiveLast c).hasL = c.hasL := by
  cases c <;> rfl

theorem effectiveLast_compatible (s : FrozenState) (c : V10ColState) :
    frozenCompatible s (effectiveLast c) = frozenCompatible s c := by
  cases c <;> simp [effectiveLast, frozenCompatible, frozenMulti, V10ColState.hasL]

theorem effectiveLast_entry (s : FrozenState) (k : ℕ) (c : V10ColState) :
    frozenEntry s k (effectiveLast c) = frozenEntry s k c := by
  cases c <;> simp [effectiveLast, frozenEntry, frozenMulti]

theorem effectiveLast_branches (s : FrozenState) (k : ℕ) (c : V10ColState) :
    frozenBranches s k (effectiveLast c) = frozenBranches s k c := by
  cases c <;> simp [effectiveLast, frozenBranches, frozenEntry, frozenMulti, V10ColState.hasL]

theorem effectiveLast_advance_total (s : FrozenState) (k : ℕ) (c : V10ColState) (b : FrozenBranch) :
    (frozenAdvance s k (effectiveLast c) b).total = (frozenAdvance s k c b).total := by
  cases c <;> simp [effectiveLast, frozenAdvance, FrozenState.total]

theorem effectiveLast_advance_flanks (s : FrozenState) (k cols : ℕ) (c : V10ColState) (b : FrozenBranch) :
    (frozenAdvance s k (effectiveLast c) b).leftFree cols = (frozenAdvance s k c b).leftFree cols ∧
    (frozenAdvance s k (effectiveLast c) b).rightFree cols = (frozenAdvance s k c b).rightFree cols := by
  cases c <;> simp [effectiveLast, frozenAdvance, FrozenState.leftFree, FrozenState.rightFree]

/-- Terminal normalization selects a genuinely admitted transition at the same defect
budget. It changes the terminal one-external memory, not the geometric concavity trace. -/
theorem effectiveLast_transition {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) :
    (b, frozenNormalize cap (frozenAdvance s k (effectiveLast c) b)) ∈
      frozenTransitions cap s k (effectiveLast c) := by
  obtain ⟨hc, hb, hbudget, _⟩ := frozenTransition_iff.mp h
  apply frozenTransition_iff.mpr
  exact ⟨by simpa only [effectiveLast_compatible] using hc,
    by simpa only [effectiveLast_branches] using hb,
    by simpa only [effectiveLast_advance_total] using hbudget, rfl⟩

theorem effectiveLast_transition_total {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) :
    (frozenNormalize cap (frozenAdvance s k (effectiveLast c) b)).total = s'.total := by
  obtain ⟨_, _, hb, he⟩ := frozenTransition_iff.mp h
  rw [he, frozenNormalize_total cap _ hb,
    frozenNormalize_total cap _ (by simpa only [effectiveLast_advance_total] using hb),
    effectiveLast_advance_total]

theorem effectiveLast_transition_prev {cap k : ℕ} {s : FrozenState}
    {c : V10ColState} {b : FrozenBranch} :
    (frozenNormalize cap (frozenAdvance s k (effectiveLast c) b)).prev = effectiveLast c := by
  rw [frozenNormalize_prev]
  rfl

theorem frozenNormalize_age (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).age = s.age := by
  unfold frozenNormalize
  split_ifs <;> dsimp only <;> split_ifs <;> rfl

theorem effectiveLast_transition_flanks {cap k cols : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) :
    (frozenNormalize cap (frozenAdvance s k (effectiveLast c) b)).leftFree cols = s'.leftFree cols ∧
    (frozenNormalize cap (frozenAdvance s k (effectiveLast c) b)).rightFree cols = s'.rightFree cols := by
  obtain ⟨_, _, hb, he⟩ := frozenTransition_iff.mp h
  subst s'
  have hraw := effectiveLast_advance_flanks s k cols c b
  constructor
  · simpa only [FrozenState.leftFree, frozenNormalize_busy] using hraw.1
  · simpa only [FrozenState.rightFree, frozenNormalize_prev, frozenNormalize_age,
      frozenNormalize_total cap _ hb,
      frozenNormalize_total cap (frozenAdvance s k (effectiveLast c) b)
        (by simpa only [effectiveLast_advance_total] using hb)] using hraw.2

/-- The right-boundary edge combines removal of lookahead with terminal singleton
normalization, and is accepted by the same reachable-state table interface. -/
theorem v10_effectiveLast_table_edge (hS : CleanStrip C r) (T : FixPoolTable)
    (ctrlOf : FrozenState → ℕ) {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C r 1)))
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    (ctrlOf s, ctrlOf (frozenNormalize cap (frozenAdvance s (n + 2) c b)), b.params s c) ∈ T.edges := by
  have ht := v10_effective_trace hS (L := n + 1) (by omega) hcap
  have hr := ht.reachable allowedFirst hfirst (show n ≤ n + 1 by omega)
  exact hcov _ _ hr _ _ _
    (effectiveLast_transition (frozenFinishBranch_transition (ht.step n (by omega))))

#print axioms effectiveLast_transition_prev
#print axioms effectiveLast_transition_flanks
#print axioms v10_effectiveLast_table_edge

theorem effectiveLast_params (s : FrozenState) (b : FrozenBranch) :
    b.params s (effectiveLast .st1R) = { b.params s .st1R with qExtK := 1 } := by
  rfl

theorem effectiveLast_physicalParams (s : FrozenState) (b : FrozenBranch) :
    b.physicalParams s (effectiveLast .st1R) = { b.physicalParams s .st1R with qExtK := 1 } := by
  rfl

theorem effectiveLast_single_right_card {m : ℕ} (hs : v10ColState C r m = .st1R) :
    (v10Upper C r m).card = (effectiveLast (v10ColState C r m)).qExt := by
  rw [hs]
  exact ((v10ColState_st1R_iff m).mp hs).1

/-- At the right boundary the single upper neighbor is charged by the exact external
budget, whether it was already charged or restored from the incoming-prefix ledger. -/
theorem effectiveLast_q_budget {m : ℕ} (hm : 1 ≤ m)
    (hs : v10ColState C r m = .st1R) {ch flanks : Finset Plane}
    (hp : ivP C r m ∉ ch) (hp' : ivP C r (m + 1) ∉ ch)
    (hq : ivQ C r (m - 1) ∉ ch) (hq' : ivQ C r (m + 1) ∉ ch) :
    (unitNbs M.X (ivQ C r m) ∩ (ch \ flanks)).card ≤
      (effectiveLast (v10ColState C r m)).qExt := by
  rw [← effectiveLast_single_right_card hs]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
  have hc := (Finset.mem_sdiff.mp hc).1
  rw [v10Upper_eq hm]
  refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl | rfl | rfl)
  · exact hp hc
  · exact hp' hc
  · exact hq hc
  · exact hq' hc

#print axioms effectiveLast_q_budget
#print axioms effectiveLast_first_singletons
#print axioms effectiveLast_hasL
#print axioms effectiveLast_compatible
#print axioms effectiveLast_entry
#print axioms effectiveLast_branches
#print axioms effectiveLast_advance_total
#print axioms effectiveLast_advance_flanks
#print axioms effectiveLast_transition
#print axioms effectiveLast_transition_total
#print axioms effectiveLast_params
#print axioms effectiveLast_physicalParams
#print axioms effectiveLast_single_right_card

/-- A closed incoming merge at a triple column may be charged. Its non-adjacency
replaces freshness in the exact external-neighbor count. -/
theorem merged_current_slots_accounted (hS : CleanStrip C r) {F : RunFrontier M} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hr : F.rCur = if m = 1 then firstLeftSlot C r else columnLeftOpen C r (m - 1))
    (hprev : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1))) :
    ∀ u ∈ v10SlotSet C r m, u ∉ F.charged ∨ dist (mergedApex C r m) u ≠ 1 := by
  intro u hu
  rcases mem_insOpt.mp hu with hl | hr'
  · by_cases hm1 : m = 1
    · subst m
      have hR := (merged_has_slots hS (by omega) hend ht).1
      have hfirst : firstLeftSlot C r = some u := by
        cases hs : v10ColState C r 1 <;>
          simp_all [firstLeftSlot, v10LeftSlot, effectiveFirst, V10ColState.hasL,
            V10ColState.hasR]
      left
      exact (F.hr_sub u (by simpa [hfirst] using hr)).2.2
    · by_cases hp : MergedAt C r (m - 1)
      · have hL := v10LeftSlot_merge hS (by omega : m - 1 + 3 ≤ intLen C r) hp
        rw [show m - 1 + 1 = m by omega] at hL
        have he : u = mergedApex C r (m - 1) := Option.some.inj (hl.symm.trans hL)
        by_cases h3 : v10ColState C r m = .st3
        · right
          exact fun hd => st3_left_not_adj_merged hS hm hend h3 ht hl (by rwa [dist_comm])
        · left
          rw [he]
          exact (F.ht_mem _ (hprev (by omega) hp h3)).2.1
      · left
        have hru : F.rCur = some u := by
          simpa only [hm1, ite_false, columnLeftOpen, hp, ite_false,
            show m - 1 + 1 = m by omega, hl] using hr
        exact (F.hr_sub u hru).2.2
  · rcases mem_insOpt.mp hr' with hr' | hn
    · have hR := v10RightSlot_merge hS hm hend ht
      have he : u = mergedApex C r m := Option.some.inj (hr'.symm.trans hR)
      right
      simp [he]
    · exact False.elim (Finset.notMem_empty _ hn)

/-- Exact route budgets only require charged modeled slots to be non-neighbors.
This formulation handles the incoming merge already closed at a triple column. -/
theorem v10RouteAt_contact_budget (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    {ch : Finset Plane}
    (hL : ∀ u ∈ v10SlotSet C r m, u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hR : ∀ u ∈ v10SlotSet C r (m + 1), u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hSfresh : (v10RouteAt C r m).uS = true → v10RightPoint C r (m - 1) ∉ ch)
    (hRfresh : (v10RouteAt C r m).uR = true → v10LeftPoint C r (m + 2) ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ (v10RouteAt C r m).budget.value := by
  classical
  have hbound := v10RouteAt_charged hS hm hend hreal ht
    (ch := unitNbs M.X (mergedApex C r m) ∩ ch)
    (Finset.disjoint_left.mpr fun _ hn hs => hL _ hs (Finset.mem_inter.mp hn).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2)
    (Finset.disjoint_left.mpr fun _ hn hs => hR _ hs (Finset.mem_inter.mp hn).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2)
    (fun h => hqL (Finset.mem_inter.mp h).2) (fun h => hqR (Finset.mem_inter.mp h).2)
    (fun hs h => hSfresh hs (Finset.mem_inter.mp h).2)
    (fun hr h => hRfresh hr (Finset.mem_inter.mp h).2)
  simpa only [← Finset.inter_assoc, Finset.inter_self] using hbound

/-- The terminal non-star replacement retains the exact three-neighbor cap without
needing a clean column beyond the interval endpoint. -/
theorem merged_contact_budget_three (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    {ch : Finset Plane}
    (hL : ∀ u ∈ v10SlotSet C r m, u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hR : ∀ u ∈ v10SlotSet C r (m + 1), u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ 3 := by
  classical
  have hbound := v10_merged_charged_three hS hm hend ht hreal
    (ch := unitNbs M.X (mergedApex C r m) ∩ ch)
    (Finset.disjoint_left.mpr fun _ hn hs => hL _ hs (Finset.mem_inter.mp hn).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2)
    (Finset.disjoint_left.mpr fun _ hn hs => hR _ hs (Finset.mem_inter.mp hn).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2)
    (fun h => hqL (Finset.mem_inter.mp h).2) (fun h => hqR (Finset.mem_inter.mp h).2)
  simpa only [← Finset.inter_assoc, Finset.inter_self] using hbound

#print axioms merged_current_slots_accounted
#print axioms v10RouteAt_contact_budget
#print axioms merged_contact_budget_three

/-- The terminal single-right state has exactly the outgoing merged apex as its
upper set, although that apex is not selectable inside this clean run. -/
theorem singleRight_upper_eq {m : ℕ} (hs : v10ColState C r m = .st1R) :
    v10Upper C r m = {mergedApex C r m} := by
  have h := (v10ColState_st1R_iff m).mp hs
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h.1
  have he : mergedApex C r m = u := by simpa only [hu, Finset.mem_singleton] using h.2.2
  simpa only [he] using hu

/-- The outgoing singleton has no contact with vertices processed by this run before
its terminal column. Any earlier contact belongs to the original incoming prefix. -/
theorem singleRight_prefix_contacts (hS : CleanStrip C r) {base : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (hs : v10ColState C r m = .st1R)
    {u x : Plane} (hu : u ∈ v10Upper C r m)
    (hx : ProcessedAt C r base (m - 1) x) (hd : dist x u = 1) : x ∈ base := by
  rw [singleRight_upper_eq hs, Finset.mem_singleton] at hu
  subst u
  have ht := merged_of_st1R hm hs
  rcases hx with hb | ⟨i, _, him, rfl | rfl⟩ | ⟨i, _, him, hti, rfl⟩
  · exact hb
  · exact False.elim ((p_far_merged hS (by omega) hend ht).1 hd)
  · exact False.elim ((q_far_merged hS (by omega) hend ht).1 hd)
  · exact False.elim ((merged_far_merged hS (by omega) hend hti ht).1 hd)

/-- The outgoing singleton is among the slots prepaid at interval entry. This also
covers the one-column interval. -/
theorem singleRight_upper_pending (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (hs : v10ColState C r m = .st1R) :
    v10Upper C r m ⊆ entryPending C r := by
  intro u hu
  have hr : v10RightSlot C r m = some u := by
    have hslot : v10RightSlot C r m = some (v10RightPoint C r m) := by
      simp [v10RightSlot, hs, V10ColState.hasR]
    have hp := v10RightSlot_mem hS hm hend hslot
    rw [singleRight_upper_eq hs, Finset.mem_singleton] at hp hu
    simpa only [hp, hu] using hslot
  by_cases he : m = 1
  · subst m
    exact entryPending_right hS (by omega) hr
  · exact later_slot_pending hS (by omega) hend
      (mem_insOpt.mpr (Or.inr (mem_insOpt.mpr (Or.inl hr))))

/-- The right singleton has no incoming merged apex. -/
theorem singleRight_not_incoming (hS : CleanStrip C r) {m : ℕ}
    (hm : 2 ≤ m) (hend : m + 2 ≤ intLen C r) (hs : v10ColState C r m = .st1R) :
    ¬ MergedAt C r (m - 1) := by
  intro ht
  have hmem := merged_mem_v10Upper_right hS (by omega : m - 1 + 3 ≤ intLen C r) ht
  rw [show m - 1 + 1 = m by omega] at hmem
  exact ((v10ColState_st1R_iff m).mp hs).2.1 hmem

/-- The terminal singleton can be restored without changing a deferred slot. -/
theorem singleRight_upper_disjoint_deferred (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor : Finset Plane} {m : ℕ} (hm : 2 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hs : v10ColState C r m = .st1R)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor (m - 1) x)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hsPrev : ∀ u, F.sPrev = some u → ∃ j, 1 ≤ j ∧ j < m ∧ u ∈ v10Upper C r j)
    (hrCur : ∀ u, F.rCur = some u → ∃ j, 1 ≤ j ∧ j < m ∧ u ∈ v10Upper C r j)
    (hrNext : F.rNext = none) :
    Disjoint (v10Upper C r m) (runDeferred F) := by
  apply Finset.disjoint_left.mpr
  intro u hu hd
  have hnot : u ∉ F.proc := fun h => future_upper_not_processed hS (by omega) hend hu
    (hfresh u (singleRight_upper_pending hS (by omega) hend hs hu)) (hproc u h)
  have ht := merged_of_st1R (by omega : 1 ≤ m) hs
  have he : u = mergedApex C r m := by
    simpa only [singleRight_upper_eq hs, Finset.mem_singleton] using hu
  have hupper : ∀ j, 1 ≤ j → j < m → u ∈ v10Upper C r j → False := by
    intro j hj hjm hU
    have hn : dist (ivQ C r j) u = 1 := by
      rw [v10Upper_eq hj] at hU
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU).1).2
    rw [he] at hn
    exact (q_far_merged hS (by omega) hend ht).1 hn
  rcases mem_deferred.mp hd with hp | hq | ht | hs | hr | hrn
  · exact hnot (hp ▸ F.hp_mem)
  · exact hnot (hq ▸ F.hq_mem)
  · exact hnot (F.ht_mem u ht).1
  · obtain ⟨j, hj, hjm, hU⟩ := hsPrev u hs
    exact hupper j hj hjm hU
  · obtain ⟨j, hj, hjm, hU⟩ := hrCur u hr
    exact hupper j hj hjm hU
  · rw [hrNext] at hrn
    cases hrn

#print axioms singleRight_not_incoming
#print axioms singleRight_upper_disjoint_deferred
#print axioms singleRight_upper_eq
#print axioms singleRight_prefix_contacts
#print axioms singleRight_upper_pending

/-- Contact-aware exact budgets still include the pending region. Closed modeled
vertices need not be fresh when geometry excludes their contact with the new apex. -/
theorem v10RouteAt_prepaid_contacts (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    {ch : Finset Plane}
    (hL : ∀ u ∈ v10SlotSet C r m, u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hR : ∀ u ∈ v10SlotSet C r (m + 1), u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hSfresh : (v10RouteAt C r m).uS = true → v10RightPoint C r (m - 1) ∉ ch)
    (hno : (v10RouteAt C r m).uR = false) :
    (unitNbs M.X (mergedApex C r m) ∩ (ch ∪ pendingFrom C r (m + 1))).card ≤
      (v10RouteAt C r m).budget.value := by
  classical
  have hbound := v10RouteAt_prepaid_charged hS hm hend hreal ht
    (ch := unitNbs M.X (mergedApex C r m) ∩ ch)
    (Finset.disjoint_left.mpr fun _ hn hs => hL _ hs (Finset.mem_inter.mp hn).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2)
    (Finset.disjoint_left.mpr fun _ hn hs => hR _ hs (Finset.mem_inter.mp hn).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2)
    (fun h => hqL (Finset.mem_inter.mp h).2) (fun h => hqR (Finset.mem_inter.mp h).2)
    (fun hs h => hSfresh hs (Finset.mem_inter.mp h).2) hno
  simpa only [Finset.inter_union_distrib_left, ← Finset.inter_assoc, Finset.inter_self] using hbound

/-- An open right flank from the preceding column is external to the current merge,
independently of whether the current column is a right singleton. -/
theorem upper_before_unmerged_not_support (hS : CleanStrip C r) {m : ℕ}
    (hm : 2 ≤ m) (hend : m + 3 ≤ intLen C r) (hn : ¬ MergedAt C r (m - 1))
    {u : Plane} (hu : u ∈ v10Upper C r (m - 1)) : u ∉ mergedSupport C r m := by
  intro hv
  simp only [mergedSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with ((he | he) | hv) | hv
  · exact upper_ne_q hS (by omega) (by omega) (by omega) hu he
  · exact upper_ne_q hS (by omega) (by omega) (by omega) hu he
  · have hd := upper_not_next_of_unmerged hS (by omega) (by omega) hn hu
    rw [show m - 1 + 1 = m by omega] at hd
    rw [v10Upper_eq (by omega : 1 ≤ m)] at hv
    exact hd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  · exact Finset.disjoint_left.mp
      (upper_disjoint_of_gap hS (by omega) (show m - 1 + 2 ≤ m + 1 by omega) hend) hu hv

/-- A physically adjacent old open flank uses the same frozen budget: track it by
`uS` and reduce the external count by one, including all newly prepaid neighbors. -/
theorem old_flank_prepaid_discount (hS : CleanStrip C r) {m : ℕ} (hm : 2 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    (hn : ¬ MergedAt C r (m - 1)) {ch : Finset Plane} {u : Plane}
    (hu : u ∈ v10Upper C r (m - 1)) (huCh : u ∉ ch)
    (huAdj : dist (mergedApex C r m) u = 1)
    (hL : ∀ v ∈ v10SlotSet C r m, v ∈ ch → dist (mergedApex C r m) v ≠ 1)
    (hR : ∀ v ∈ v10SlotSet C r (m + 1), v ∈ ch → dist (mergedApex C r m) v ≠ 1)
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hnoS : (v10RouteAt C r m).uS = false) (hnoR : (v10RouteAt C r m).uR = false) :
    (unitNbs M.X (mergedApex C r m) ∩ (ch ∪ pendingFrom C r (m + 1))).card ≤
      (v10RouteAt C r m).budget.value - 1 := by
  classical
  have hnot := upper_before_unmerged_not_support hS hm hend hn hu
  have hbound := v10RouteAt_prepaid_contacts hS (by omega : 1 ≤ m) hend hreal ht
    (ch := insert u ch) (fun v hv hc => ?_) (fun v hv hc => ?_)
    (fun hc => ?_) (fun hc => ?_) (fun hs => by rw [hnoS] at hs; cases hs) hnoR
  · apply charged_external_discount (Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, huAdj⟩)
      (fun hc => (Finset.mem_union.mp hc).elim huCh
        (fun hp => (mem_pendingFrom.mp hp).2 (m - 1) (by omega) (by omega) hu))
    have he : insert u ch ∪ pendingFrom C r (m + 1) = insert u (ch ∪ pendingFrom C r (m + 1)) := by
      ext v; simp only [Finset.mem_union, Finset.mem_insert, or_assoc]
    rw [he] at hbound
    exact hbound.trans (by omega)
  · rcases Finset.mem_insert.mp hc with rfl | hc
    · exact False.elim (hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (v10SlotSet_subset hS (by omega) (by omega) hv))))
    · exact hL v hv hc
  · rcases Finset.mem_insert.mp hc with rfl | hc
    · exact False.elim (hnot (Finset.mem_union_right _ (v10SlotSet_subset hS (by omega) hend hv)))
    · exact hR v hv hc
  · rcases Finset.mem_insert.mp hc with he | hc
    · exact upper_ne_q hS (by omega) (by omega) (by omega) hu he.symm
    · exact hqL hc
  · rcases Finset.mem_insert.mp hc with he | hc
    · exact upper_ne_q hS (by omega) (by omega) (by omega) hu he.symm
    · exact hqR hc

#print axioms v10RouteAt_prepaid_contacts
#print axioms upper_before_unmerged_not_support
#print axioms old_flank_prepaid_discount

/-- Exact physical routing when there is no lookahead. An incidental contact with
the old right flank is paid by tracking that flank and discounting `te`, preserving
the unchanged frozen table's score. -/
theorem physical_noLookahead_budget (hS : CleanStrip C r) {F : RunFrontier M} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3)
    (ht : MergedAt C r m) {ch : Finset Plane} (hch : ch ⊆ F.charged)
    (hprev : ∀ u, F.sPrev = some u → 2 ≤ m ∧ u ∈ v10Upper C r (m - 1) ∧
      ¬ MergedAt C r (m - 1))
    (hL : ∀ u ∈ v10SlotSet C r m, u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hR : ∀ u ∈ v10SlotSet C r (m + 1), u ∈ ch → dist (mergedApex C r m) u ≠ 1)
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hSfresh : (v10RouteAt C r m).uS = true → v10RightPoint C r (m - 1) ∉ ch)
    (hnoR : (v10RouteAt C r m).uR = false) :
    ∃ us : Bool, ∃ te : ℕ,
      (us = false → ∀ u, F.sPrev = some u → dist (mergedApex C r m) u ≠ 1) ∧
      (unitNbs M.X (mergedApex C r m) ∩ (ch ∪ pendingFrom C r (m + 1))).card ≤ te ∧
      ((us = (v10RouteAt C r m).uS ∧ te = (v10RouteAt C r m).budget.value) ∨
        ((v10RouteAt C r m).uS = false ∧ us = true ∧ te + 1 = (v10RouteAt C r m).budget.value)) := by
  classical
  by_cases hs : (v10RouteAt C r m).uS = true
  · exact ⟨true, _, by simp, v10RouteAt_prepaid_contacts hS hm hend hreal ht hL hR hqL hqR hSfresh hnoR,
      Or.inl ⟨hs.symm, rfl⟩⟩
  · have hs : (v10RouteAt C r m).uS = false := Bool.eq_false_iff.mpr hs
    by_cases hc : ∃ u, F.sPrev = some u ∧ dist (mergedApex C r m) u = 1
    · obtain ⟨u, hu, hd⟩ := hc
      obtain ⟨hm2, hU, hn⟩ := hprev u hu
      have hbound := old_flank_prepaid_discount hS hm2 hend hreal ht hn hU
        (fun hv => (F.hs_sub u hu).2.2 (hch hv)) hd hL hR hqL hqR hs hnoR
      have hpos : 0 < (v10RouteAt C r m).budget.value := by
        have he := (v10RouteAt_exists_iff m).mpr ht
        cases hb : (v10RouteAt C r m).budget <;> simp_all [FrozenBudget.exists, FrozenBudget.value]
      exact ⟨true, _, by simp, hbound, Or.inr ⟨hs, rfl, by omega⟩⟩
    · exact ⟨false, _, fun _ u hu hd => hc ⟨u, hu, hd⟩,
        v10RouteAt_prepaid_contacts hS hm hend hreal ht hL hR hqL hqR hSfresh hnoR,
        Or.inl ⟨hs.symm, rfl⟩⟩

#print axioms physical_noLookahead_budget

/-- The same old-flank discount applies with an active lookahead slot. The two
reserved flanks are distinct because their upper columns are separated by three. -/
theorem old_flank_lookahead_discount (hS : CleanStrip C r) {m : ℕ} (hm : 2 ≤ m)
    (hend : m + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    (hn : ¬ MergedAt C r (m - 1)) {ch : Finset Plane} {u : Plane}
    (hu : u ∈ v10Upper C r (m - 1)) (huCh : u ∉ ch)
    (huAdj : dist (mergedApex C r m) u = 1)
    (hL : ∀ v ∈ v10SlotSet C r m, v ∈ ch → dist (mergedApex C r m) v ≠ 1)
    (hR : ∀ v ∈ v10SlotSet C r (m + 1), v ∈ ch → dist (mergedApex C r m) v ≠ 1)
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hnoS : (v10RouteAt C r m).uS = false)
    (hRfresh : (v10RouteAt C r m).uR = true → v10LeftPoint C r (m + 2) ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ (v10RouteAt C r m).budget.value - 1 := by
  classical
  have hnot := upper_before_unmerged_not_support hS hm (by omega) hn hu
  have hbound := v10RouteAt_contact_budget hS (by omega : 1 ≤ m) hend hreal ht
    (ch := insert u ch) (fun v hv hc => ?_) (fun v hv hc => ?_)
    (fun hc => ?_) (fun hc => ?_) (fun hs => by rw [hnoS] at hs; cases hs) (fun hs hc => ?_)
  · exact charged_external_discount (Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, huAdj⟩)
      huCh (hbound.trans (by omega))
  · rcases Finset.mem_insert.mp hc with rfl | hc
    · exact False.elim (hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (v10SlotSet_subset hS (by omega) (by omega) hv))))
    · exact hL v hv hc
  · rcases Finset.mem_insert.mp hc with rfl | hc
    · exact False.elim (hnot (Finset.mem_union_right _ (v10SlotSet_subset hS (by omega) (by omega) hv)))
    · exact hR v hv hc
  · rcases Finset.mem_insert.mp hc with he | hc
    · exact upper_ne_q hS (by omega) (by omega) (by omega) hu he.symm
    · exact hqL hc
  · rcases Finset.mem_insert.mp hc with he | hc
    · exact upper_ne_q hS (by omega) (by omega) (by omega) hu he.symm
    · exact hqR hc
  · rcases Finset.mem_insert.mp hc with he | hc
    · have hmulti := (v10RouteAt_left_star hs).2.2.2.1
      have hh : (v10ColState C r (m + 2)).hasL = true := by
        cases hc : v10ColState C r (m + 2) <;> simp_all [frozenMulti, V10ColState.hasL]
      have hU := v10LeftPoint_mem hS (by omega) hend hh
      exact Finset.disjoint_left.mp
        (upper_disjoint_of_gap hS (by omega) (show m - 1 + 2 ≤ m + 2 by omega) hend) hu (he ▸ hU)
    · exact hRfresh hs hc

#print axioms old_flank_lookahead_discount

/-! Keep the initial prefix's payments in the same existential witness while the
active pending region shrinks and the dynamically paid prefix grows. -/
namespace AnchoredPrepay

def Paid (baseProc pending T pre : Finset Plane) : Prop :=
  ∀ x ∈ T, x ∈ baseProc → ∀ u ∈ pending, dist x u = 1 → u ∈ pre

def RealizesPre (anchorBase anchorPending : Finset Plane) {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (baseProc pending : Finset Plane) (s : State10) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (s.ne = true → T.Nonempty) ∧
    ((s.xp || s.xq || s.xt) = true → s.ne = true) ∧
    (F.pPrev ∈ T ↔ s.xp = true) ∧
    (F.qPrev ∈ T ↔ s.xq = true) ∧
    (∀ t, F.tPrev = some t → (t ∈ T ↔ s.xt = true)) ∧
    (F.pPrev ∈ openNbPlane M.X T → s.cp = true ∨ F.pPrev ∈ pre) ∧
    (F.qPrev ∈ openNbPlane M.X T → s.cq = true ∨ F.qPrev ∈ pre) ∧
    (∀ t, F.tPrev = some t → t ∈ openNbPlane M.X T → s.ct = true ∨ t ∈ pre) ∧
    (∀ u, F.sPrev = some u → u ∈ openNbPlane M.X T → s.cs = true ∨ u ∈ pre) ∧
    (∀ u, F.rCur = some u → u ∈ openNbPlane M.X T → s.cr = true ∨ u ∈ pre) ∧
    (∀ u, F.rNext = some u → u ∈ openNbPlane M.X T → s.crPre = true ∨ u ∈ pre) ∧
    Paid baseProc pending T pre ∧
    Paid anchorBase anchorPending T pre ∧
    val ≤ F.penScorePre T pre

def SoundDP10Pre (anchorBase anchorPending : Finset Plane) {M : MinimalCounterexample19_72} (F : RunFrontier M) (baseProc pending : Finset Plane) (dp : DP10) : Prop :=
  ∀ p ∈ dp, NEG < p.2 → RealizesPre anchorBase anchorPending F baseProc pending p.1 p.2

variable {anchorBase anchorPending : Finset Plane}

theorem SoundDP10Pre.nil {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane} (F : RunFrontier M) :
    SoundDP10Pre anchorBase anchorPending F baseProc pending [] := by
  intro p hp; cases hp

theorem SoundDP10Pre.insertMax {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane} {F : RunFrontier M}
    {dp : DP10} {k : State10} {v : Int}
    (hdp : SoundDP10Pre anchorBase anchorPending F baseProc pending dp) (hv : NEG < v → RealizesPre anchorBase anchorPending F baseProc pending k v) :
    SoundDP10Pre anchorBase anchorPending F baseProc pending (DP10.insertMax k v dp) := by
  induction dp with
  | nil =>
    intro p hp hgt
    dsimp only [DP10.insertMax] at hp
    by_cases hle : v ≤ NEG
    · simp [hle] at hp
    · simp only [hle, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hv hgt
  | cons hd tl ih =>
    intro p hp hgt
    dsimp only [DP10.insertMax] at hp
    have hhd : NEG < hd.2 → RealizesPre anchorBase anchorPending F baseProc pending hd.1 hd.2 := fun h => hdp hd (List.mem_cons_self ..) h
    have htl : SoundDP10Pre anchorBase anchorPending F baseProc pending tl := fun q hq => hdp q (List.mem_cons_of_mem _ hq)
    by_cases heq : (k == hd.1) = true
    · simp only [heq, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · have hkeq : k = hd.1 := eq_of_beq heq
        rcases le_total v hd.2 with hle | hle
        · rw [max_eq_right hle] at hgt ⊢; exact hhd hgt
        · rw [max_eq_left hle] at hgt ⊢; exact hkeq ▸ hv hgt
      · exact htl p hmem hgt
    · have hf : (k == hd.1) = false := Bool.eq_false_iff.mpr heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hhd hgt
      · exact ih htl p hmem hgt

theorem SoundDP10Pre.merge {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane} {F : RunFrontier M}
    {d₁ d₂ : DP10} (h1 : SoundDP10Pre anchorBase anchorPending F baseProc pending d₁) (h2 : SoundDP10Pre anchorBase anchorPending F baseProc pending d₂) :
    SoundDP10Pre anchorBase anchorPending F baseProc pending (DP10.merge d₁ d₂) := by
  unfold DP10.merge
  induction d₁ generalizing d₂ with
  | nil => exact h2
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
    exact SoundDP10Pre.insertMax h2 (fun h => h1 hd (List.mem_cons_self ..) h)

/-- Fold induction helper for `DP10.stepCol`: pointwise soundness of `stepColEntry` implies
global soundness of `DP10.stepCol`! -/
theorem SoundDP10Pre.stepCol_of_entry {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane}
    {F F' : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (hdp : SoundDP10Pre anchorBase anchorPending F baseProc pending dp)
    (hentry : ∀ s sc_p ch s' sc',
      RealizesPre anchorBase anchorPending F baseProc pending s sc_p → NEG < sc_p →
      ch ∈ DP10.colChoices t_ex →
      DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k s sc_p ch = some (s', sc') →
      NEG < sc' →
      RealizesPre anchorBase anchorPending F' baseProc pending s' sc') :
    SoundDP10Pre anchorBase anchorPending F' baseProc pending
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  unfold DP10.stepCol
  have hinner : ∀ (acc : DP10) (kv : State10 × Int) (chs : List (Bool × Bool × Bool)),
      SoundDP10Pre anchorBase anchorPending F' baseProc pending acc →
      (NEG < kv.2 → RealizesPre anchorBase anchorPending F baseProc pending kv.1 kv.2) →
      (∀ ch ∈ chs, ch ∈ DP10.colChoices t_ex) →
      SoundDP10Pre anchorBase anchorPending F' baseProc pending (chs.foldl (fun a ch =>
        match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
            te q_ext_k kv.1 kv.2 ch with
        | none => a
        | some (s', sc') => DP10.insertMax s' sc' a) acc) := by
    intro acc kv chs hacc hkv hchs
    induction chs generalizing acc with
    | nil => exact hacc
    | cons ch tl ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
      cases hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
          te q_ext_k kv.1 kv.2 ch with
      | none => exact hacc
      | some res =>
        apply SoundDP10Pre.insertMax hacc
        intro hgt'
        have hkv_gt : NEG < kv.2 := by
          by_contra hle; push Not at hle
          simp [DP10.stepColEntry, hle] at hstep
        exact hentry kv.1 kv.2 ch res.1 res.2 (hkv hkv_gt) hkv_gt (hchs ch (List.mem_cons_self ..)) hstep hgt'
  have houter : ∀ (l acc : DP10),
      SoundDP10Pre anchorBase anchorPending F baseProc pending l → SoundDP10Pre anchorBase anchorPending F' baseProc pending acc →
      SoundDP10Pre anchorBase anchorPending F' baseProc pending (l.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch =>
          match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
              te q_ext_k kv.1 kv.2 ch with
          | none => a2
          | some (s', sc') => DP10.insertMax s' sc' a2) a) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact hinner acc kv (DP10.colChoices t_ex) hacc (fun h => hl kv (List.mem_cons_self ..) h) (fun _ hc => hc)
  exact houter dp [] hdp (SoundDP10Pre.nil F')

theorem SoundDP10Pre.stepCol_transport_of_entry {M : MinimalCounterexample19_72} {baseProc pending nextBase nextPending : Finset Plane}
    {F F' : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (hdp : SoundDP10Pre anchorBase anchorPending F baseProc pending dp)
    (hentry : ∀ s sc_p ch s' sc',
      RealizesPre anchorBase anchorPending F baseProc pending s sc_p → NEG < sc_p →
      ch ∈ DP10.colChoices t_ex →
      DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k s sc_p ch = some (s', sc') →
      NEG < sc' →
      RealizesPre anchorBase anchorPending F' nextBase nextPending s' sc') :
    SoundDP10Pre anchorBase anchorPending F' nextBase nextPending
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  unfold DP10.stepCol
  have hinner : ∀ (acc : DP10) (kv : State10 × Int) (chs : List (Bool × Bool × Bool)),
      SoundDP10Pre anchorBase anchorPending F' nextBase nextPending acc →
      (NEG < kv.2 → RealizesPre anchorBase anchorPending F baseProc pending kv.1 kv.2) →
      (∀ ch ∈ chs, ch ∈ DP10.colChoices t_ex) →
      SoundDP10Pre anchorBase anchorPending F' nextBase nextPending (chs.foldl (fun a ch =>
        match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
            te q_ext_k kv.1 kv.2 ch with
        | none => a
        | some (s', sc') => DP10.insertMax s' sc' a) acc) := by
    intro acc kv chs hacc hkv hchs
    induction chs generalizing acc with
    | nil => exact hacc
    | cons ch tl ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
      cases hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
          te q_ext_k kv.1 kv.2 ch with
      | none => exact hacc
      | some res =>
        apply SoundDP10Pre.insertMax hacc
        intro hgt'
        have hkv_gt : NEG < kv.2 := by
          by_contra hle; push Not at hle
          simp [DP10.stepColEntry, hle] at hstep
        exact hentry kv.1 kv.2 ch res.1 res.2 (hkv hkv_gt) hkv_gt (hchs ch (List.mem_cons_self ..)) hstep hgt'
  have houter : ∀ (l acc : DP10),
      SoundDP10Pre anchorBase anchorPending F baseProc pending l → SoundDP10Pre anchorBase anchorPending F' nextBase nextPending acc →
      SoundDP10Pre anchorBase anchorPending F' nextBase nextPending (l.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch =>
          match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
              te q_ext_k kv.1 kv.2 ch with
          | none => a2
          | some (s', sc') => DP10.insertMax s' sc' a2) a) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact hinner acc kv (DP10.colChoices t_ex) hacc (fun h => hl kv (List.mem_cons_self ..) h) (fun _ hc => hc)
  exact houter dp [] hdp (SoundDP10Pre.nil F')

#print axioms SoundDP10Pre.stepCol_transport_of_entry

structure ColStep (anchorBase anchorPending : Finset Plane) {M : MinimalCounterexample19_72} (F : RunFrontier M) (baseProc pending : Finset Plane)
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) where
  pK : Plane
  qK : Plane
  tCur : Option Plane
  sNext : Option Plane
  rCurNext : Option Plane
  rNextNext : Option Plane
  ht_prev_eq : F.tPrev.isSome = t_km2_ex
  ht_cur_eq : tCur.isSome = t_ex
  hs_prev_eq : F.sPrev.isSome = s_km2_op
  hr_cur_eq : F.rCur.isSome = r_km1_op
  hs_next_eq : sNext.isSome = s_km1_op
  hr_next_eq : rCurNext.isSome = r_k_op
  hrn_next_eq : rNextNext.isSome = u_r
  hpK_X : pK ∈ M.X
  hqK_X : qK ∈ M.X
  hpK_fresh : pK ∉ F.proc ∧ pK ∉ F.charged
  hqK_fresh : qK ∉ F.proc ∧ qK ∉ F.charged ∧ qK ≠ pK
  htCur_fresh : ∀ t, tCur = some t → t ∈ M.X ∧ t ∉ F.proc ∧ t ∉ F.charged ∧ t ≠ pK ∧ t ≠ qK
  hpK_nbs_proc : ∀ x ∈ F.proc, dist x pK = 1 → x = F.pPrev ∨ x = F.qPrev
  hqK_nbs_proc : ∀ x ∈ F.proc, dist x qK = 1 → x = F.qPrev
  htCur_nbs_proc : ∀ t, tCur = some t → ∀ x ∈ F.proc, dist x t = 1 → x = F.qPrev ∨ F.tPrev = some x
  htCur_not_pK : ∀ t, tCur = some t → dist pK t ≠ 1
  hpK_ext : unitNbs M.X pK ∩ (F.charged \ colFlanks sNext rCurNext rNextNext) = ∅
  hqK_ext : (unitNbs M.X qK ∩ (F.charged \ colFlanks sNext rCurNext rNextNext)).card ≤ q_ext_k
  htCur_ext : ∀ t, tCur = some t → (unitNbs M.X t ∩ (F.charged \ colFlanks sNext rCurNext rNextNext)).card ≤ te
  hpPrev_not_qK : dist F.pPrev qK ≠ 1
  hpPrev_not_tCur : ∀ t, tCur = some t → dist F.pPrev t ≠ 1
  htPrev_not_pK : ∀ t0, F.tPrev = some t0 → dist t0 pK ≠ 1
  htPrev_not_qK : ∀ t0, F.tPrev = some t0 → dist t0 qK ≠ 1
  hsPrev_not_pKqK : ∀ u, F.sPrev = some u → dist pK u ≠ 1 ∧ dist qK u ≠ 1 ∧
    (u_s = false → ∀ t, tCur = some t → dist t u ≠ 1)
  hrCur_not_pKqK : ∀ u, F.rCur = some u → dist pK u ≠ 1 ∧ dist qK u ≠ 1 ∧
    (st_km1_is3 = true → ∀ t, tCur = some t → dist t u ≠ 1)
  hnext_flanks :
    (∀ u, sNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ F.proc ∧ (u ∈ F.charged ∨ ((x ∈ baseProc ∧ u ∈ pending) ∨ (x ∈ anchorBase ∧ u ∈ anchorPending))))) ∧
    (∀ u, rCurNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → x = qK ∨ (x ∈ F.proc ∧ (F.rNext = some u ∨ (u ∈ F.charged ∨ ((x ∈ baseProc ∧ u ∈ pending) ∨ (x ∈ anchorBase ∧ u ∈ anchorPending)))))) ∧
    (∀ u, rNextNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → tCur = some x ∨ (x ∈ F.proc ∧ (u ∈ F.charged ∨ ((x ∈ baseProc ∧ u ∈ pending) ∨ (x ∈ anchorBase ∧ u ∈ anchorPending)))))
  hnew_ne_old_flanks :
    (∀ u, F.rCur = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t) ∧
    (∀ u, F.sPrev = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t)

noncomputable def ColStep.nextFrontier {M : MinimalCounterexample19_72} {F : RunFrontier M} {baseProc pending : Finset Plane}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat}
    (S : ColStep anchorBase anchorPending F baseProc pending st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k) :
    RunFrontier M := by
  classical
  have hch3_sub : insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) ⊆ M.X :=
    insOpt_subset
      (insOpt_subset
        (insOpt_subset
          (Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.insert_subset (F.hproc_sub F.hq_mem) F.hcharged_sub))
          (fun t0 ht0 => F.hproc_sub (F.ht_mem t0 ht0).1))
        (fun u hu => (F.hr_sub u hu).1))
      (fun u hu => (F.hs_sub u hu).1)
  have hnot_ch3 : ∀ z, z ∉ F.proc → z ∉ F.charged →
      (∀ u, F.rCur = some u → u ≠ z) → (∀ u, F.sPrev = some u → u ≠ z) →
      z ∉ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
    intro z hzp hzch hzr hzs
    refine notMem_insOpt (notMem_insOpt (notMem_insOpt ?_ (fun t0 ht0 h => hzp (h ▸ (F.ht_mem t0 ht0).1))) hzr) hzs
    rw [Finset.mem_insert, Finset.mem_insert]; push Not
    exact ⟨fun h => hzp (h ▸ F.hp_mem), fun h => hzp (h ▸ F.hq_mem), hzch⟩
  exact
    { proc := colNextProc F S.pK S.qK S.tCur
      hproc_sub := Finset.insert_subset S.hpK_X (Finset.insert_subset S.hqK_X
        (insOpt_subset F.hproc_sub (fun t ht => (S.htCur_fresh t ht).1)))
      charged := colNextCharged F S.tCur close_t_now \ colFlanks S.sNext S.rCurNext S.rNextNext
      hcharged_sub := by
        refine Finset.sdiff_subset.trans ?_
        unfold colNextCharged
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte]
          exact insOpt_subset hch3_sub (fun t ht => (S.htCur_fresh t ht).1)
        · simp only [hcl]; exact hch3_sub
      pPrev := S.pK
      qPrev := S.qK
      hp_mem := Finset.mem_insert_self S.pK _
      hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self S.qK _)
      hp_not_ch := by
        intro hmem
        have h3 := hnot_ch3 S.pK S.hpK_fresh.1 S.hpK_fresh.2
          (fun u hu => (S.hnew_ne_old_flanks.1 u hu).1) (fun u hu => (S.hnew_ne_old_flanks.2 u hu).1)
        have h1 := (Finset.mem_sdiff.mp hmem).1
        unfold colNextCharged at h1
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte] at h1
          exact notMem_insOpt h3 (fun t ht => (S.htCur_fresh t ht).2.2.2.1) h1
        · simp only [hcl] at h1; exact h3 h1
      hq_not_ch := by
        intro hmem
        have h3 := hnot_ch3 S.qK S.hqK_fresh.1 S.hqK_fresh.2.1
          (fun u hu => (S.hnew_ne_old_flanks.1 u hu).2.1) (fun u hu => (S.hnew_ne_old_flanks.2 u hu).2.1)
        have h1 := (Finset.mem_sdiff.mp hmem).1
        unfold colNextCharged at h1
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte] at h1
          exact notMem_insOpt h3 (fun t ht => (S.htCur_fresh t ht).2.2.2.2) h1
        · simp only [hcl] at h1; exact h3 h1
      hpq_ne := S.hqK_fresh.2.2.symm
      tPrev := if close_t_now then none else S.tCur
      ht_mem := fun t ht => by
        by_cases hcl : close_t_now = true
        · simp [hcl] at ht
        · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
          simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht
          have htf := S.htCur_fresh t ht
          have h3 := hnot_ch3 t htf.2.1 htf.2.2.1
            (fun u hu => (S.hnew_ne_old_flanks.1 u hu).2.2 t ht)
            (fun u hu => (S.hnew_ne_old_flanks.2 u hu).2.2 t ht)
          refine ⟨?_, ?_, htf.2.2.2.1, htf.2.2.2.2⟩
          · unfold colNextProc insOpt
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [ht]; exact Finset.mem_insert_self _ _))
          · intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
            unfold colNextCharged at h1; simp only [hclf, Bool.false_eq_true, ↓reduceIte] at h1; exact h3 h1
      sPrev := S.sNext
      rCur := S.rCurNext
      rNext := S.rNextNext
      hs_sub := fun u hu => ⟨(S.hnext_flanks.1 u hu).1, (S.hnext_flanks.1 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by unfold colFlanks; simp [insOpt, hu])⟩
      hr_sub := fun u hu => ⟨(S.hnext_flanks.2.1 u hu).1, (S.hnext_flanks.2.1 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by
          unfold colFlanks
          cases hs : S.sNext <;> simp [insOpt, hu])⟩
      hrn_sub := fun u hu => ⟨(S.hnext_flanks.2.2 u hu).1, (S.hnext_flanks.2.2 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by
          unfold colFlanks
          cases hs : S.sNext <;> cases hr : S.rCurNext <;> simp [insOpt, hu])⟩ }

private noncomputable def optSet (o : Option Plane) : Finset Plane :=
  by classical exact match o with | some v => {v} | none => ∅

private noncomputable def optNb (X : Finset Plane) (o : Option Plane) : Finset Plane :=
  by classical exact match o with | some v => unitNbs X v | none => ∅

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

theorem SoundDP10Pre.stepCol {M : MinimalCounterexample19_72} {F : RunFrontier M} {baseProc pending : Finset Plane}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (S : ColStep anchorBase anchorPending F baseProc pending st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k)
    (hprefix : baseProc ⊆ F.proc)
    (hanchorPrefix : anchorBase ⊆ F.proc)
    (hdp : SoundDP10Pre anchorBase anchorPending F baseProc pending dp) :
    SoundDP10Pre anchorBase anchorPending S.nextFrontier baseProc pending
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  classical
  apply SoundDP10Pre.stepCol_of_entry hdp
  intro s sc_p ch s' sc' hreal hsc_gt _ hstep _
  rcases ch with ⟨xp_k, xq_k, xt_km1⟩
  dsimp only [DP10.stepColEntry] at hstep
  have hnot_neg : ¬ (sc_p ≤ NEG) := not_le.mpr hsc_gt
  simp only [hnot_neg, ↓reduceIte] at hstep
  by_cases hg1 : ((s.xp && xp_k) || (s.xq && xp_k)) = true
  · simp [hg1] at hstep
  have hg1f : ((s.xp && xp_k) || (s.xq && xp_k)) = false := Bool.eq_false_iff.mpr hg1
  simp only [hg1f, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg2 : ((xp_k && xq_k) || (s.xq && xq_k)) = true
  · simp [hg2] at hstep
  have hg2f : ((xp_k && xq_k) || (s.xq && xq_k)) = false := Bool.eq_false_iff.mpr hg2
  simp only [hg2f, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg3 : (xt_km1 && (!t_ex || s.xq || xq_k || s.xt)) = true
  · simp [hg3] at hstep
  have hg3f : (xt_km1 && (!t_ex || s.xq || xq_k || s.xt)) = false := Bool.eq_false_iff.mpr hg3
  simp only [hg3f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
  rcases hstep with ⟨hs'_eq, hsc'_eq⟩
  subst hs'_eq; subst hsc'_eq
  -- Unpack the realization of `s` on `F`:
  rcases hreal with ⟨T, pre, hT_sub, hpre, hT_ind, hT_ne, _, hT_xp, hT_xq, hT_xt, hT_cp, hT_cq, hT_ct, hT_cs, hT_cr, hT_crPre, hpaid, hanchor, hsc_le⟩
  -- Guard consequences:
  have hxp_no_pPrev : xp_k = true → s.xp = false := by
    intro h; cases hs : s.xp with | false => rfl | true => simp [h, hs] at hg1f
  have hxp_no_qPrev : xp_k = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg1f
  have hxq_no_xp : xq_k = true → xp_k = false := by
    intro h; cases hp : xp_k with | false => rfl | true => simp [h, hp] at hg2f
  have hxq_no_qPrev : xq_k = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg2f
  have hxt_tex : xt_km1 = true → t_ex = true := by
    intro h; cases ht : t_ex with | true => rfl | false => simp [h, ht] at hg3f
  have hxt_no_qPrev : xt_km1 = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg3f
  have hxt_no_xq : xt_km1 = true → xq_k = false := by
    intro h; cases hq : xq_k with | false => rfl | true => simp [h, hq] at hg3f
  have hxt_no_tPrev : xt_km1 = true → s.xt = false := by
    intro h; cases hs : s.xt with | false => rfl | true => simp [h, hs] at hg3f
  -- Construct `T' = T ∪ A`:
  let Ap : Finset Plane := if xp_k then {S.pK} else ∅
  let Aq : Finset Plane := if xq_k then {S.qK} else ∅
  let At : Finset Plane := if xt_km1 then optSet S.tCur else ∅
  let A : Finset Plane := Ap ∪ (Aq ∪ At)
  let T' : Finset Plane := T ∪ A
  let Sfl : Finset Plane := colFlanks S.sNext S.rCurNext S.rNextNext
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hmem_T' : ∀ x, x ∈ T' ↔ x ∈ T ∨ (xp_k = true ∧ x = S.pK) ∨ (xq_k = true ∧ x = S.qK) ∨ (xt_km1 = true ∧ S.tCur = some x) := by
    intro x
    simp only [T', A, Ap, Aq, At, Finset.mem_union]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · cases hp : xp_k with
        | false => simp [hp] at h
        | true => simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · cases hq : xq_k with
        | false => simp [hq] at h
        | true => simp [hq] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · cases ht : xt_km1 with
        | false => simp [ht] at h
        | true =>
          simp only [ht, ↓reduceIte, optSet] at h
          cases htc : S.tCur with
          | none => simp [htc] at h
          | some v => simp [htc] at h; subst h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (h | ⟨hp, rfl⟩ | ⟨hq, rfl⟩ | ⟨ht, htc⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [hp]))
      · exact Or.inr (Or.inr (Or.inl (by simp [hq])))
      · exact Or.inr (Or.inr (Or.inr (by simp [ht, optSet, htc])))
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    intro x hx
    change x ∈ colNextProc F S.pK S.qK S.tCur
    unfold colNextProc
    rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, htc⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (hT_sub hxT))))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl htc)))
  have hT'_ind : IsIndepPlane T' := by
    intro x hx y hy hne hd
    rcases (hmem_T' x).mp hx with hxT | ⟨hxp, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, htcx⟩ <;>
      rcases (hmem_T' y).mp hy with hyT | ⟨hyp, rfl⟩ | ⟨hyq, rfl⟩ | ⟨hyt, htcy⟩
    · exact hT_ind hxT hyT hne hd
    · rcases S.hpK_nbs_proc x (hT_sub hxT) hd with rfl | rfl
      · exact absurd (hT_xp.mp hxT) (by simp [hxp_no_pPrev hyp])
      · exact absurd (hT_xq.mp hxT) (by simp [hxp_no_qPrev hyp])
    · have hxq_eq := S.hqK_nbs_proc x (hT_sub hxT) hd
      subst hxq_eq; exact absurd (hT_xq.mp hxT) (by simp [hxq_no_qPrev hyq])
    · rcases S.htCur_nbs_proc y htcy x (hT_sub hxT) hd with rfl | htp
      · exact absurd (hT_xq.mp hxT) (by simp [hxt_no_qPrev hyt])
      · exact absurd ((hT_xt x htp).mp hxT) (by simp [hxt_no_tPrev hyt])
    · rw [dist_comm] at hd
      rcases S.hpK_nbs_proc y (hT_sub hyT) hd with rfl | rfl
      · exact absurd (hT_xp.mp hyT) (by simp [hxp_no_pPrev hxp])
      · exact absurd (hT_xq.mp hyT) (by simp [hxp_no_qPrev hxp])
    · exact hne rfl
    · exact absurd hxp (by simp [hxq_no_xp hyq])
    · exact S.htCur_not_pK y htcy hd
    · rw [dist_comm] at hd
      have hyq_eq := S.hqK_nbs_proc y (hT_sub hyT) hd
      subst hyq_eq; exact absurd (hT_xq.mp hyT) (by simp [hxq_no_qPrev hxq])
    · exact absurd hyp (by simp [hxq_no_xp hxq])
    · exact hne rfl
    · exact absurd hxq (by simp [hxt_no_xq hyt])
    · rw [dist_comm] at hd
      rcases S.htCur_nbs_proc x htcx y (hT_sub hyT) hd with rfl | htp
      · exact absurd (hT_xq.mp hyT) (by simp [hxt_no_qPrev hxt])
      · exact absurd ((hT_xt y htp).mp hyT) (by simp [hxt_no_tPrev hxt])
    · rw [dist_comm] at hd; exact S.htCur_not_pK x htcx hd
    · exact absurd hyq (by simp [hxt_no_xq hxt])
    · rw [htcx] at htcy; cases htcy; exact hne rfl
  have hT'_ne : (s.ne || xp_k || xq_k || xt_km1) = true → T'.Nonempty := by
    intro h
    by_cases h1 : s.ne = true
    · obtain ⟨v, hv⟩ := hT_ne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
    · by_cases h2 : xp_k = true
      · exact ⟨S.pK, (hmem_T' S.pK).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · by_cases h3 : xq_k = true
        · exact ⟨S.qK, (hmem_T' S.qK).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
        · have h4 : xt_km1 = true := by
            cases hs1 : s.ne <;> cases hs2 : xp_k <;> cases hs3 : xq_k <;> cases hs4 : xt_km1 <;> simp_all
          have his : S.tCur.isSome = true := by rw [S.ht_cur_eq]; exact hxt_tex h4
          cases htc : S.tCur with
          | none => simp [htc] at his
          | some t => exact ⟨t, (hmem_T' t).mpr (Or.inr (Or.inr (Or.inr ⟨h4, htc⟩)))⟩
  have hT'_xp : S.pK ∈ T' ↔ xp_k = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨h, _⟩ | ⟨_, hne⟩ | ⟨_, htc⟩)
      · exact absurd (hT_sub hT) S.hpK_fresh.1
      · exact h
      · exact absurd hne.symm S.hqK_fresh.2.2
      · exact absurd rfl (S.htCur_fresh S.pK htc).2.2.2.1
    · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
  have hT'_xq : S.qK ∈ T' ↔ xq_k = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨_, hne⟩ | ⟨h, _⟩ | ⟨_, htc⟩)
      · exact absurd (hT_sub hT) S.hqK_fresh.1
      · exact absurd hne S.hqK_fresh.2.2
      · exact h
      · exact absurd rfl (S.htCur_fresh S.qK htc).2.2.2.2
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  have hT'_xt : ∀ t, (if close_t_now then none else S.tCur) = some t →
      (t ∈ T' ↔ (if close_t_now then false else xt_km1) = true) := by
    intro t ht
    by_cases hcl : close_t_now = true
    · simp [hcl] at ht
    · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      have htf := S.htCur_fresh t ht
      rw [hmem_T']; constructor
      · rintro (hT | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨h, _⟩)
        · exact absurd (hT_sub hT) htf.2.1
        · exact absurd heq htf.2.2.2.1
        · exact absurd heq htf.2.2.2.2
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, ht⟩))
  have hT'_cp : S.pK ∈ openNbPlane M.X T' → (s.xp || s.xq || xq_k) = true ∨ S.pK ∈ pre' := by
    intro hnb; left
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨_, htc⟩
    · rcases S.hpK_nbs_proc x (hT_sub hxT) hd with rfl | rfl
      · simp [hT_xp.mp hxT]
      · simp [hT_xq.mp hxT]
    · simp at hd
    · simp [hxq]
    · rw [dist_comm] at hd; exact absurd hd (S.htCur_not_pK x htc)
  have hT'_cq : S.qK ∈ openNbPlane M.X T' → (xp_k || s.xq || xt_km1) = true ∨ S.qK ∈ pre' := by
    intro hnb; left
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, _⟩
    · have heq := S.hqK_nbs_proc x (hT_sub hxT) hd
      subst heq; simp [hT_xq.mp hxT]
    · simp [hxp]
    · simp at hd
    · simp [hxt]
  have hcov_tCur : ∀ t, S.tCur = some t → t ∈ openNbPlane M.X T' → (t_ex && (s.xq || xq_k || s.xt)) = true := by
    intro t ht hnb
    have htex : t_ex = true := by rw [← S.ht_cur_eq, ht]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨_, htcx⟩
    · rcases S.htCur_nbs_proc t ht x (hT_sub hxT) hd with rfl | htp
      · simp [htex, hT_xq.mp hxT]
      · simp [htex, (hT_xt x htp).mp hxT]
    · exact absurd hd (S.htCur_not_pK t ht)
    · simp [htex, hxq]
    · rw [ht] at htcx; cases htcx; simp at hd
  have hT'_ct : ∀ t, (if close_t_now then none else S.tCur) = some t →
      t ∈ openNbPlane M.X T' → (if close_t_now then false else t_ex && (s.xq || xq_k || s.xt)) = true ∨ t ∈ pre' := by
    intro t ht hnb; left
    by_cases hcl : close_t_now = true
    · simp [hcl] at ht
    · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      exact hcov_tCur t ht hnb
  have hT'_cs : ∀ u, S.sNext = some u → u ∈ openNbPlane M.X T' → (s_km1_op && (s.xq || s.xt)) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hso : s_km1_op = true := by rw [← S.hs_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.1 u hu).2.2 x (hT'_sub hxT') hd with rfl | htp | ⟨hxP, huCh⟩
    · left
      have hxT : F.qPrev ∈ T := by
        rcases (hmem_T' F.qPrev).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ F.hq_mem) S.hpK_fresh.1
        · exact absurd (heq ▸ F.hq_mem) S.hqK_fresh.1
        · exact absurd F.hq_mem (S.htCur_fresh F.qPrev htc).2.1
      simp [hso, hT_xq.mp hxT]
    · left
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ (F.ht_mem x htp).1) S.hpK_fresh.1
        · exact absurd (heq ▸ (F.ht_mem x htp).1) S.hqK_fresh.1
        · exact absurd (F.ht_mem x htp).1 (S.htCur_fresh x htc).2.1
      simp [hso, (hT_xt x htp).mp hxT]
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      rcases huCh with huCh | hpaidContact
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (hpaidContact.elim (fun h => hpaid x hxT h.1 u h.2 hd)
            (fun h => hanchor x hxT h.1 u h.2 hd)), hu_not_T'⟩
  have hT'_cr : ∀ u, S.rCurNext = some u → u ∈ openNbPlane M.X T' → (r_k_op && (s.crPre || xq_k)) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hro : r_k_op = true := by rw [← S.hr_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.2.1 u hu).2.2 x (hT'_sub hxT') hd with rfl | ⟨hxP, hrn | huCh⟩
    · left; simp [hro, hT'_xq.mp hxT']
    · have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunb : u ∈ openNbPlane M.X T := by
        simp only [openNbPlane, Finset.mem_filter]
        exact ⟨huX, fun h => (F.hrn_sub u hrn).2.1 (hT_sub h), x, hxT, hd⟩
      rcases hT_crPre u hrn hunb with hcrp | hupre
      · left; simp [hro, hcrp]
      · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hupre, hu_not_T'⟩
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      rcases huCh with huCh | hpaidContact
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (hpaidContact.elim (fun h => hpaid x hxT h.1 u h.2 hd)
            (fun h => hanchor x hxT h.1 u h.2 hd)), hu_not_T'⟩
  have hT'_crPre : ∀ u, S.rNextNext = some u → u ∈ openNbPlane M.X T' → (u_r && xt_km1) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hur : u_r = true := by rw [← S.hrn_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.2.2 u hu).2.2 x (hT'_sub hxT') hd with htcx | ⟨hxP, huCh⟩
    · left
      have htf := S.htCur_fresh x htcx
      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hxt, _⟩
      · exact absurd (hT_sub hxT) htf.2.1
      · exact absurd heq htf.2.2.2.1
      · exact absurd heq htf.2.2.2.2
      · simp [hur, hxt]
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      rcases huCh with huCh | hpaidContact
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (hpaidContact.elim (fun h => hpaid x hxT h.1 u h.2 hd)
            (fun h => hanchor x hxT h.1 u h.2 hd)), hu_not_T'⟩
  -- Exact cardinality `|T'| = |T| + nSel`:
  have hdisj_TA : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro x hxT hxA
    have hxP := hT_sub hxT
    simp only [A, Ap, Aq, At, Finset.mem_union] at hxA
    rcases hxA with h | h | h
    · cases hp : xp_k <;> simp [hp] at h; exact S.hpK_fresh.1 (h ▸ hxP)
    · cases hq : xq_k <;> simp [hq] at h; exact S.hqK_fresh.1 (h ▸ hxP)
    · cases ht : xt_km1 <;> simp [ht, optSet] at h
      cases htc : S.tCur with
      | none => simp [htc] at h
      | some v => simp [htc] at h; exact (S.htCur_fresh v htc).2.1 (h ▸ hxP)
  have hdisj_p_qt : Disjoint Ap (Aq ∪ At) := by
    rw [Finset.disjoint_left]
    intro x hxp hqt
    cases hp : xp_k <;> simp [Ap, hp] at hxp; subst hxp
    simp only [Aq, At, Finset.mem_union] at hqt
    rcases hqt with h | h
    · cases hq : xq_k <;> simp [hq] at h; exact S.hqK_fresh.2.2 h.symm
    · cases ht : xt_km1 <;> simp [ht, optSet] at h
      cases htc : S.tCur with
      | none => simp [htc] at h
      | some v => simp [htc] at h; exact (S.htCur_fresh v htc).2.2.2.1 h.symm
  have hdisj_q_t : Disjoint Aq At := by
    rw [Finset.disjoint_left]
    intro x hxq hxt
    cases hq : xq_k <;> simp [Aq, hq] at hxq; subst hxq
    cases ht : xt_km1 <;> simp [At, ht, optSet] at hxt
    cases htc : S.tCur with
    | none => simp [htc] at hxt
    | some v => simp [htc] at hxt; exact (S.htCur_fresh v htc).2.2.2.2 hxt.symm
  have hAp_c : (Ap.card : Int) = if xp_k then 1 else 0 := by cases xp_k <;> simp [Ap]
  have hAq_c : (Aq.card : Int) = if xq_k then 1 else 0 := by cases xq_k <;> simp [Aq]
  have hAt_c : (At.card : Int) = if xt_km1 then 1 else 0 := by
    cases ht : xt_km1 with
    | false => simp [At, ht]
    | true =>
      have his : S.tCur.isSome = true := by rw [S.ht_cur_eq]; exact hxt_tex ht
      cases htc : S.tCur with
      | none => simp [htc] at his
      | some v => simp [At, ht, optSet, htc]
  have hT'_card : (T'.card : Int) = (T.card : Int) +
      ((if xp_k then (1 : Int) else 0) + (if xq_k then 1 else 0) + (if xt_km1 then 1 else 0)) := by
    have hc1 : T'.card = T.card + A.card := Finset.card_union_of_disjoint hdisj_TA
    have hc2 : A.card = Ap.card + (Aq ∪ At).card := Finset.card_union_of_disjoint hdisj_p_qt
    have hc3 : (Aq ∪ At).card = Aq.card + At.card := Finset.card_union_of_disjoint hdisj_q_t
    have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aq.card : Int) + (At.card : Int) := by
      exact_mod_cast (by omega : T'.card = T.card + Ap.card + Aq.card + At.card)
    linarith
  -- Bound `openNbPlane M.X T' ∩ (ch_sw ∪ pre')`:
  have hch_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      ((if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)) := by
    let EqS : Finset Plane := if xq_k then unitNbs M.X S.qK ∩ ch_sw else ∅
    let EtS : Finset Plane := if xt_km1 then optNb M.X S.tCur ∩ ch_sw else ∅
    have hsub : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ (openNbPlane M.X T ∩ (ch_sw ∪ pre_sw)) ∪ (EqS ∪ EtS) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · simp only [openNbPlane, Finset.mem_filter] at hvNb
        obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := hvNb
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, htcx⟩
        · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ hvCh⟩)
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hvX, fun h => hv_not_T' ((hmem_T' v).mpr (Or.inl h)), x, hxT, hdxv⟩
        · have hmem : v ∈ unitNbs M.X S.pK ∩ ch_sw :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩
          rw [S.hpK_ext] at hmem; cases hmem
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [EqS, hxq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, hdxv⟩, hvCh⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [EtS, hxt, ↓reduceIte, optNb, htcx, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, hdxv⟩, hvCh⟩
      · have hvPre : v ∈ pre_sw := (Finset.mem_sdiff.mp hvPre').1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre_sw_sub hvPre, Finset.mem_union_right _ hvPre⟩)
    have hsw_eq : openNbPlane M.X T ∩ (ch_sw ∪ pre_sw) = openNbPlane M.X T ∩ (F.charged ∪ pre) :=
      openNb_inter_preSwap_run
    rw [hsw_eq] at hsub
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) (EqS ∪ EtS)
    have hc3 := Finset.card_union_le EqS EtS
    have hEq_le : (EqS.card : Int) ≤ if xq_k then (q_ext_k : Int) else 0 := by
      cases hq : xq_k with
      | false => simp [EqS, hq]
      | true => simp only [EqS, hq, ↓reduceIte]; exact_mod_cast S.hqK_ext
    have hEt_le : (EtS.card : Int) ≤ if xt_km1 then (te : Int) else 0 := by
      cases ht : xt_km1 with
      | false => simp [EtS, ht]
      | true =>
        simp only [EtS, ht, ↓reduceIte, optNb]
        cases htc : S.tCur with
        | none => simp
        | some t => exact_mod_cast S.htCur_ext t htc
    have hci : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (EqS.card : Int) + (EtS.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card ≤
        (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + EqS.card + EtS.card)
    linarith
  -- Bound the 6 newly closed vertices (ignoring vertices already in `pre'`!):
  let S1 : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
  let S2 : Finset Plane := if F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre' then {F.qPrev} else ∅
  let S3 : Finset Plane := F.tPrev.elim ∅ (fun t0 => if t0 ∈ openNbPlane M.X T' ∧ t0 ∉ pre' then {t0} else ∅)
  let S4 : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let S5 : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let S6 : Finset Plane := if close_t_now then S.tCur.elim ∅ (fun t => if t ∈ openNbPlane M.X T' ∧ t ∉ pre' then {t} else ∅) else ∅
  have hS1_le : (S1.card : Int) ≤ if !s.xp && (s.cp || xp_k) then 1 else 0 := by
    by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
    · have hEq : S1 = {F.pPrev} := by simp [S1, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with
        | false => rfl
        | true => exact absurd ((hmem_T' F.pPrev).mpr (Or.inl (hT_xp.mpr h))) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, htc⟩
      · have hpnbT : F.pPrev ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hpX, fun h => hp_not_T' ((hmem_T' F.pPrev).mpr (Or.inl h)), x, hxT, hdxp⟩
        simp [hsxp_f, (hT_cp hpnbT).resolve_right hp_not_pre]
      · simp [hsxp_f, hxp]
      · rw [dist_comm] at hdxp; exact absurd hdxp S.hpPrev_not_qK
      · rw [dist_comm] at hdxp; exact absurd hdxp (S.hpPrev_not_tCur x htc)
    · have hEq : S1 = ∅ := by simp [S1, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]
      cases (!s.xp && (s.cp || xp_k)) <;> decide
  have hS2_le : (S2.card : Int) ≤ if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then 1 else 0 := by
    by_cases hnb : F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre'
    · have hEq : S2 = {F.qPrev} := by simp [S2, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
      have hq_not_pre : F.qPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
      have hsxq_f : s.xq = false := by
        cases h : s.xq with
        | false => rfl
        | true => exact absurd ((hmem_T' F.qPrev).mpr (Or.inl (hT_xq.mpr h))) hq_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, _⟩
      · have hqnbT : F.qPrev ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hqX, fun h => hq_not_T' ((hmem_T' F.qPrev).mpr (Or.inl h)), x, hxT, hdxq⟩
        simp [hsxq_f, (hT_cq hqnbT).resolve_right hq_not_pre]
      · simp [hsxq_f, hxp]
      · simp [hsxq_f, hxq]
      · simp [hsxq_f, hxt]
    · have hEq : S2 = ∅ := by simp [S2, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]
      cases (!s.xq && (s.cq || xp_k || xq_k || xt_km1)) <;> decide
  have hS3_le : (S3.card : Int) ≤ if t_km2_ex && !s.xt && (s.ct || xt_km1) then 1 else 0 := by
    cases ht0 : F.tPrev with
    | none =>
      simp only [S3, ht0, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (t_km2_ex && !s.xt && (s.ct || xt_km1)) <;> decide
    | some t0 =>
      have htkm : t_km2_ex = true := by rw [← S.ht_prev_eq, ht0]; rfl
      by_cases hnb : t0 ∈ openNbPlane M.X T' ∧ t0 ∉ pre'
      · have hEq : S3 = {t0} := by simp [S3, ht0, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨htX, ht_not_T', x, hxT', hdxt⟩ := Finset.mem_filter.mp hnb.1
        have ht_not_pre : t0 ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, ht_not_T'⟩)
        have hsxt_f : s.xt = false := by
          cases h : s.xt with
          | false => rfl
          | true => exact absurd ((hmem_T' t0).mpr (Or.inl ((hT_xt t0 ht0).mpr h))) ht_not_T'
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, _⟩
        · have htnbT : t0 ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨htX, fun h => ht_not_T' ((hmem_T' t0).mpr (Or.inl h)), x, hxT, hdxt⟩
          simp [htkm, hsxt_f, (hT_ct t0 ht0 htnbT).resolve_right ht_not_pre]
        · rw [dist_comm] at hdxt; exact absurd hdxt (S.htPrev_not_pK t0 ht0)
        · rw [dist_comm] at hdxt; exact absurd hdxt (S.htPrev_not_qK t0 ht0)
        · simp [htkm, hsxt_f, hxt]
      · have hEq : S3 = ∅ := by simp [S3, ht0, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (t_km2_ex && !s.xt && (s.ct || xt_km1)) <;> decide
  have hS4_le : (S4.card : Int) ≤ if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then 1 else 0 := by
    cases hr : F.rCur with
    | none =>
      simp only [S4, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) <;> decide
    | some u =>
      have hro : r_km1_op = true := by rw [← S.hr_cur_eq, hr]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : S4 = {u} := by simp [S4, hr, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, htcx⟩
        · have hunbT : u ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨huX, fun h => hu_not_T' ((hmem_T' u).mpr (Or.inl h)), x, hxT, hdxu⟩
          simp [hro, (hT_cr u hr hunbT).resolve_right hu_not_pre]
        · exact absurd hdxu (S.hrCur_not_pKqK u hr).1
        · exact absurd hdxu (S.hrCur_not_pKqK u hr).2.1
        · have hstf : st_km1_is3 = false := by
            cases hst : st_km1_is3 with
            | false => rfl
            | true => exact absurd hdxu ((S.hrCur_not_pKqK u hr).2.2 hst x htcx)
          simp [hro, hxt, hstf]
      · have hEq : S4 = ∅ := by simp [S4, hr, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) <;> decide
  have hS5_le : (S5.card : Int) ≤ if s_km2_op && (s.cs || (u_s && xt_km1)) then 1 else 0 := by
    cases hs : F.sPrev with
    | none =>
      simp only [S5, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (s_km2_op && (s.cs || (u_s && xt_km1))) <;> decide
    | some u =>
      have hso : s_km2_op = true := by rw [← S.hs_prev_eq, hs]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : S5 = {u} := by simp [S5, hs, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, htcx⟩
        · have hunbT : u ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨huX, fun h => hu_not_T' ((hmem_T' u).mpr (Or.inl h)), x, hxT, hdxu⟩
          simp [hso, (hT_cs u hs hunbT).resolve_right hu_not_pre]
        · exact absurd hdxu (S.hsPrev_not_pKqK u hs).1
        · exact absurd hdxu (S.hsPrev_not_pKqK u hs).2.1
        · have hus : u_s = true := by
            cases hu_eq : u_s with
            | true => rfl
            | false => exact absurd hdxu ((S.hsPrev_not_pKqK u hs).2.2 hu_eq x htcx)
          simp [hso, hus, hxt]
      · have hEq : S5 = ∅ := by simp [S5, hs, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (s_km2_op && (s.cs || (u_s && xt_km1))) <;> decide
  have hS6_le : (S6.card : Int) ≤
      if close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt)) then 1 else 0 := by
    cases hcl : close_t_now with
    | false =>
      simp only [S6, hcl, Bool.false_eq_true, ↓reduceIte, Finset.card_empty, Nat.cast_zero, Bool.false_and]
      decide
    | true =>
      cases htc : S.tCur with
      | none =>
        simp only [S6, hcl, htc, Option.elim_none, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        cases (true && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) <;> decide
      | some t =>
        by_cases hnb : t ∈ openNbPlane M.X T' ∧ t ∉ pre'
        · have hEq : S6 = {t} := by simp [S6, hcl, htc, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          have htex : t_ex = true := by rw [← S.ht_cur_eq, htc]; rfl
          have hcov := hcov_tCur t htc hnb.1
          have hxtf : xt_km1 = false := by
            cases hx : xt_km1 with
            | false => rfl
            | true =>
              exact absurd ((hmem_T' t).mpr (Or.inr (Or.inr (Or.inr ⟨hx, htc⟩)))) (Finset.mem_filter.mp hnb.1).2.1
          rw [htex] at hcov
          simp only [Bool.true_and] at hcov
          simp [htex, hxtf, hcov]
        · have hEq : S6 = ∅ := by simp [S6, hcl, htc, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]
          cases (true && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) <;> decide
  -- Partition `openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')`:
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
      · have hvS : v ∈ colNextCharged F S.tCur close_t_now ∧ v ∉ Sfl := Finset.mem_sdiff.mp hvCh
        obtain ⟨hvCh1, hvNotSfl⟩ := hvS
        unfold colNextCharged at hvCh1
        have hch3_case : v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) →
            v ∈ (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))) := by
          intro hv3
          rcases mem_insOpt_iff.mp hv3 with hs | hv2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S5, hs, hvNb, hvp]))))))
          · rcases mem_insOpt_iff.mp hv2 with hr | hv1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S4, hr, hvNb, hvp])))))
            · rcases mem_insOpt_iff.mp hv1 with ht0 | hv0
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (by simp [S3, ht0, hvNb, hvp]))))
              · rcases Finset.mem_insert.mp hv0 with rfl | hv0'
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S1, hvNb, hvp]))
                · rcases Finset.mem_insert.mp hv0' with rfl | hvF
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S2, hvNb, hvp])))
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvF, hvNotSfl⟩)⟩)
        cases hcl : close_t_now with
        | false =>
          simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hvCh1
          exact hch3_case hvCh1
        | true =>
          simp only [hcl, ↓reduceIte] at hvCh1
          rcases mem_insOpt_iff.mp hvCh1 with htc | hv3
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [S6, hcl, htc, hvNb, hvp]))))))
          · exact hch3_case hv3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) +
      (S1.card : Int) + (S2.card : Int) + (S3.card : Int) + (S4.card : Int) + (S5.card : Int) + (S6.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6)))))
    have c2 := Finset.card_union_le S1 (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))
    have c3 := Finset.card_union_le S2 (S3 ∪ (S4 ∪ (S5 ∪ S6)))
    have c4 := Finset.card_union_le S3 (S4 ∪ (S5 ∪ S6))
    have c5 := Finset.card_union_le S4 (S5 ∪ S6)
    have c6 := Finset.card_union_le S5 S6
    exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card + S1.card + S2.card + S3.card + S4.card + S5.card + S6.card)
  have hpaid' : Paid baseProc pending T' pre' := by
    intro x hx hxPrefix u hu hd
    have hxOld : x ∈ T := by
      rcases (hmem_T' x).mp hx with hx | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
      · exact hx
      · exact False.elim (S.hpK_fresh.1 (heq ▸ hprefix hxPrefix))
      · exact False.elim (S.hqK_fresh.1 (heq ▸ hprefix hxPrefix))
      · exact False.elim ((S.htCur_fresh x htc).2.1 (hprefix hxPrefix))
    have hupre := hpaid x hxOld hxPrefix u hu hd
    have hunot : u ∉ T' := by
      intro huT
      exact hT'_ind hx huT (fun he => by simp [he] at hd) hd
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hupre, hunot⟩
  have hanchor' : Paid anchorBase anchorPending T' pre' := by
    intro x hx hxPrefix u hu hd
    have hxOld : x ∈ T := by
      rcases (hmem_T' x).mp hx with hx | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
      · exact hx
      · exact False.elim (S.hpK_fresh.1 (heq ▸ hanchorPrefix hxPrefix))
      · exact False.elim (S.hqK_fresh.1 (heq ▸ hanchorPrefix hxPrefix))
      · exact False.elim ((S.htCur_fresh x htc).2.1 (hanchorPrefix hxPrefix))
    have hupre := hanchor x hxOld hxPrefix u hu hd
    have hunot : u ∉ T' := by
      intro huT
      exact hT'_ind hx huT (fun he => by simp [he] at hd) hd
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hupre, hunot⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
    by cases s.ne <;> cases xp_k <;> cases xq_k <;> cases xt_km1 <;> cases close_t_now <;> simp,
    hT'_xp, hT'_xq, hT'_xt, hT'_cp, hT'_cq, hT'_ct, hT'_cs, hT'_cr, hT'_crPre, hpaid', hanchor', ?_⟩
  simp only [RunFrontier.penScorePre] at hsc_le ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_bound : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      ((if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)) +
      (if !s.xp && (s.cp || xp_k) then (1 : Int) else 0) +
      (if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then (1 : Int) else 0) +
      (if t_km2_ex && !s.xt && (s.ct || xt_km1) then (1 : Int) else 0) +
      (if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then (1 : Int) else 0) +
      (if s_km2_op && (s.cs || (u_s && xt_km1)) then (1 : Int) else 0) +
      (if close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt)) then (1 : Int) else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_bound hWN
  rw [bool_if_mul (!s.xp && (s.cp || xp_k)) W_N,
      bool_if_mul (!s.xq && (s.cq || xp_k || xq_k || xt_km1)) W_N,
      bool_if_mul (t_km2_ex && !s.xt && (s.ct || xt_km1)) W_N,
      bool_if_mul (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) W_N,
      bool_if_mul (s_km2_op && (s.cs || (u_s && xt_km1))) W_N,
      bool_if_mul (close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) W_N]
  linarith

theorem RealizesPre.forget {F : RunFrontier M} {baseProc pending : Finset Plane}
    {s : State10} {v : Int} (h : RealizesPre anchorBase anchorPending F baseProc pending s v) : F.Realizes s v := by
  rcases h with ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, h15⟩
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem SoundDP10Pre.forget {F : RunFrontier M} {baseProc pending : Finset Plane}
    {dp : DP10} (h : SoundDP10Pre anchorBase anchorPending F baseProc pending dp) : SoundDP10 F dp :=
  fun p hp hv => RealizesPre.forget (h p hp hv)

theorem RealizesPre.to_prefix {F : RunFrontier M} {base pending : Finset Plane}
    {s : State10} {v : ℤ} (h : RealizesPre anchorBase anchorPending F base pending s v) :
    PrefixPrepay.RealizesPre F base pending s v := by
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, _, hv⟩ := h
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, hv⟩

theorem RealizesPre.to_anchor {F : RunFrontier M} {base pending : Finset Plane}
    {s : State10} {v : ℤ} (h : RealizesPre anchorBase anchorPending F base pending s v) :
    PrefixPrepay.RealizesPre F anchorBase anchorPending s v := by
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, hp, hv⟩ := h
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, hv⟩

theorem RealizesPre.of_initial {F : RunFrontier M} {base P Q : Finset Plane}
    {s : State10} {v : ℤ} (hQP : Q ⊆ P) (h : PrefixPrepay.RealizesPre F base P s v) :
    RealizesPre base P F base Q s v := by
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, hv⟩ := h
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun x hx hb u hu hd => hp x hx hb u (hQP hu) hd, hp, hv⟩

theorem RealizesPre.charge_supported {F : RunFrontier M} {base pending A : Finset Plane}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending) ∨ (x ∈ anchorBase ∧ u ∈ anchorPending)) {s : State10} {v : ℤ}
    (h : RealizesPre anchorBase anchorPending F base pending s v) :
    RealizesPre anchorBase anchorPending (chargePrepaid F A hX hdef) base pending s v := by
  classical
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hanchor, hscore⟩ := h
  refine ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hanchor, ?_⟩
  have he : openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre) =
      openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    apply Finset.Subset.antisymm
    · intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨hn, ?_⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | ha
        · exact Finset.mem_union_left _ hc
        · obtain ⟨_, _, x, hx, hd⟩ := Finset.mem_filter.mp hn
          rcases hcontact x (hsub hx) u ha hd with hc | ⟨hb, hp⟩ | ⟨hb, hp⟩
          · exact Finset.mem_union_left _ hc
          · exact Finset.mem_union_right _ (hpaid x hx hb u hp hd)
          · exact Finset.mem_union_right _ (hanchor x hx hb u hp hd)
      · exact Finset.mem_union_right _ hc
    · intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨hn, ?_⟩
      exact (Finset.mem_union.mp hc).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)) (Finset.mem_union_right _)
  simpa only [RunFrontier.penScorePre, chargePrepaid, he] using hscore

theorem RealizesPre.charge_future {F : RunFrontier M} {base pending A : Finset Plane}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending)) {s : State10} {v : ℤ}
    (h : RealizesPre anchorBase anchorPending F base pending s v) :
    RealizesPre anchorBase anchorPending (chargePrepaid F A hX hdef) base pending s v := by
  classical
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hanchor, hscore⟩ := h
  refine ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hanchor, ?_⟩
  have he : openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre) =
      openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    apply Finset.Subset.antisymm
    · intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨hn, ?_⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | ha
        · exact Finset.mem_union_left _ hc
        · obtain ⟨_, _, x, hx, hd⟩ := Finset.mem_filter.mp hn
          rcases hcontact x (hsub hx) u ha hd with hc | ⟨hb, hp⟩
          · exact Finset.mem_union_left _ hc
          · exact Finset.mem_union_right _ (hpaid x hx hb u hp hd)
      · exact Finset.mem_union_right _ hc
    · intro u hu
      obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨hn, ?_⟩
      exact (Finset.mem_union.mp hc).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)) (Finset.mem_union_right _)
  simpa only [RunFrontier.penScorePre, chargePrepaid, he] using hscore

/-- Restore the outgoing singleton before paying the terminal column's external
allowance; original-prefix contacts are already prepaid in this same witness. -/
theorem SoundDP10Pre.restore_terminal_singleRight {F : RunFrontier M}
    {anchor base pending : Finset Plane} {m : ℕ} {dp : DP10}
    (hS : CleanStrip C r) (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hs : v10ColState C r m = .st1R)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor (m - 1) x)
    (hdef : Disjoint (v10Upper C r m) (runDeferred F))
    (hd : SoundDP10Pre anchor (entryPending C r) F base pending dp) :
    SoundDP10Pre anchor (entryPending C r)
      (chargePrepaid F (v10Upper C r m) (fun _ hu => apexUpper_mem_X hu) hdef)
      base pending dp := by
  intro kv hkv hgt
  apply RealizesPre.charge_supported _ hdef ?_ (hd kv hkv hgt)
  intro x hx u hu hxu
  exact Or.inr (Or.inr ⟨singleRight_prefix_contacts hS hm hend hs hu (hproc x hx) hxu,
    singleRight_upper_pending hS hm hend hs hu⟩)

#print axioms RealizesPre.charge_supported
#print axioms SoundDP10Pre.restore_terminal_singleRight

theorem RealizesPre.shrink {F : RunFrontier M} {base P Q : Finset Plane}
    {s : State10} {v : ℤ} (hQP : Q ⊆ P)
    (h : RealizesPre anchorBase anchorPending F base P s v) :
    RealizesPre anchorBase anchorPending F base Q s v := by
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, ha, hv⟩ := h
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun x hx hb u hu hd => hp x hx hb u (hQP hu) hd, ha, hv⟩

theorem RealizesPre.mono {F : RunFrontier M} {base P : Finset Plane}
    {s : State10} {v w : ℤ} (hvw : v ≤ w)
    (h : RealizesPre anchorBase anchorPending F base P s w) :
    RealizesPre anchorBase anchorPending F base P s v := by
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, ha, hv⟩ := h
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, ha, hvw.trans hv⟩

/-- Charge transfer preserves the incoming-prefix ledger in the same witness and
records payments for the enlarged dynamic prefix. -/
theorem SoundDP10Pre.preSwap {F : RunFrontier M} {base pending newBase A : Finset Plane}
    {dp : DP10} (hd : SoundDP10Pre anchorBase anchorPending F base pending dp) (hX : A ⊆ M.X)
    (hcov : ∀ x ∈ F.proc, x ∈ newBase → ∀ u ∈ A, dist x u = 1 → u ∈ F.charged) :
    SoundDP10Pre anchorBase anchorPending (eraseChargedRun F A) newBase A dp := by
  classical
  intro p hp hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hne2, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, hcrp, _, ha, hsc⟩ := hd p hp hgt
  let pre' := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ A))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hne2, hxp, hxq, hxt,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun h => (hcq h).imp id (fun hp => hpre_sub hp),
    fun t ht h => (hct t ht h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcr u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcrp u hu h).imp id (fun hp => hpre_sub hp), ?_, ?_, ?_⟩
  · intro x hx hxBase u hu hd
    have hunot : u ∉ T := fun huT => hind hx huT (fun he => by simp [he] at hd) hd
    have hunb : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hX hu, hunot, x, hx, hd⟩
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨hunb, Finset.mem_inter.mpr ⟨hcov x (hsub hx) hxBase u hu hd, hu⟩⟩)
  · exact fun x hx hb u hu hd => hpre_sub (ha x hx hb u hu hd)
  · simpa [RunFrontier.penScorePre, eraseChargedRun, pre', openNb_inter_preSwap] using hsc

noncomputable def colStep_charge_future {F : RunFrontier M}
    {base pending A : Finset Plane} {p : RunColParams}
    (S : ColStep anchorBase anchorPending F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te) :
    ColStep anchorBase anchorPending (chargePrepaid F A hX hdef) base pending
      p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK := by
  classical
  have hpnot : S.pK ∉ A := fun h => Finset.disjoint_left.mp hfresh h (by simp [colNextProc])
  have hqnot : S.qK ∉ A := fun h => Finset.disjoint_left.mp hfresh h (by simp [colNextProc])
  have htnot : ∀ t, S.tCur = some t → t ∉ A := fun t ht ha =>
    Finset.disjoint_left.mp hfresh ha (by simp [colNextProc, mem_insOpt, ht])
  have hnbs (x : Plane) (hx : ∀ u ∈ A, dist x u ≠ 1) :
      unitNbs M.X x ∩ ((F.charged ∪ A) \ colFlanks S.sNext S.rCurNext S.rNextNext) =
        unitNbs M.X x ∩ (F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hn, hc | ha, hf⟩
      · exact ⟨hn, hc, hf⟩
      · exact False.elim (hx u ha (Finset.mem_filter.mp hn).2)
    · rintro ⟨hn, hc, hf⟩
      exact ⟨hn, Or.inl hc, hf⟩
  refine { S with
    hpK_fresh := ⟨S.hpK_fresh.1, ?_⟩
    hqK_fresh := ⟨S.hqK_fresh.1, ?_, S.hqK_fresh.2.2⟩
    htCur_fresh := fun t ht => ⟨(S.htCur_fresh t ht).1, (S.htCur_fresh t ht).2.1,
      ?_, (S.htCur_fresh t ht).2.2.2⟩
    hpK_ext := ?_
    hqK_ext := ?_
    htCur_ext := ?_
    hnext_flanks := ?_ }
  · exact fun h => (Finset.mem_union.mp h).elim S.hpK_fresh.2 hpnot
  · exact fun h => (Finset.mem_union.mp h).elim S.hqK_fresh.2.1 hqnot
  · exact fun h => (Finset.mem_union.mp h).elim (S.htCur_fresh t ht).2.2.1 (htnot t ht)
  · change unitNbs M.X S.pK ∩ ((F.charged ∪ A) \ _) = ∅
    rw [hnbs S.pK hpA]
    exact S.hpK_ext
  · change (unitNbs M.X S.qK ∩ ((F.charged ∪ A) \ _)).card ≤ p.qExtK
    rw [hnbs S.qK hqA]
    exact S.hqK_ext
  · intro t ht
    apply le_trans (Finset.card_le_card ?_) (htA t ht)
    intro u hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    obtain ⟨hc, hf⟩ := Finset.mem_sdiff.mp hc
    refine Finset.mem_inter.mpr ⟨hn, ?_⟩
    exact (Finset.mem_union.mp hc).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hf⟩)) (Finset.mem_union_right _)
  · have hch : F.charged ⊆ (chargePrepaid F A hX hdef).charged := Finset.subset_union_left
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨hx, hf, hn⟩ := S.hnext_flanks.1 u hu
      refine ⟨hx, hf, ?_⟩
      intro x hxp hd
      rcases hn x hxp hd with h | h | ⟨hxp, hc | hb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hxp, Or.inl (hch hc)⟩)
      · exact Or.inr (Or.inr ⟨hxp, Or.inr hb⟩)
    · intro u hu
      obtain ⟨hx, hf, hn⟩ := S.hnext_flanks.2.1 u hu
      refine ⟨hx, hf, ?_⟩
      intro x hxp hd
      rcases hn x hxp hd with h | ⟨hxp, hr | hc | hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨hxp, Or.inl hr⟩
      · exact Or.inr ⟨hxp, Or.inr (Or.inl (hch hc))⟩
      · exact Or.inr ⟨hxp, Or.inr (Or.inr hb)⟩
    · intro u hu
      obtain ⟨hx, hf, hn⟩ := S.hnext_flanks.2.2 u hu
      refine ⟨hx, hf, ?_⟩
      intro x hxp hd
      rcases hn x hxp hd with h | ⟨hxp, hc | hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨hxp, Or.inl (hch hc)⟩
      · exact Or.inr ⟨hxp, Or.inr hb⟩

theorem charged_persists_outside_next_flanks {F : RunFrontier M}
    {base pending : Finset Plane} {p : RunColParams}
    (S : ColStep anchorBase anchorPending F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    {u : Plane} (hu : u ∈ F.charged)
    (hn : u ∉ colFlanks S.sNext S.rCurNext S.rNextNext) :
    u ∈ S.nextFrontier.charged := by
  classical
  apply Finset.mem_sdiff.mpr
  refine ⟨?_, hn⟩
  unfold colNextCharged
  split <;> simp only [mem_insOpt, Finset.mem_insert] <;> tauto

/-- Prepayment changes only the charged set of the physical next frontier, and can
only remove charges there. All selected vertices and canonical slot identities agree. -/
theorem prepay_next_layout {F : RunFrontier M}
    {base pending A : Finset Plane} {p : RunColParams}
    (S : ColStep anchorBase anchorPending F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te) :
    let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
    let F' := eraseChargedRun S'.nextFrontier A
    F'.proc = S.nextFrontier.proc ∧ F'.pPrev = S.pK ∧ F'.qPrev = S.qK ∧
      F'.tPrev = S.nextFrontier.tPrev ∧ F'.sPrev = S.sNext ∧
      F'.rCur = S.rCurNext ∧ F'.rNext = S.rNextNext ∧ F'.charged ⊆ S.nextFrontier.charged := by
  classical
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro u hu
  change u ∈ ((colNextCharged (chargePrepaid F A hX hdef) S.tCur p.closeTNow \
    colFlanks S.sNext S.rCurNext S.rNextNext) \ A) at hu
  change u ∈ colNextCharged F S.tCur p.closeTNow \ colFlanks S.sNext S.rCurNext S.rNextNext
  obtain ⟨hu, hA⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hu, hf⟩ := Finset.mem_sdiff.mp hu
  refine Finset.mem_sdiff.mpr ⟨?_, hf⟩
  have he : colNextCharged (chargePrepaid F A hX hdef) S.tCur p.closeTNow =
      colNextCharged F S.tCur p.closeTNow ∪ A := by
    ext v
    by_cases hb : p.closeTNow = true <;>
      simp [colNextCharged, chargePrepaid, hb, mem_insOpt, or_assoc, or_left_comm, or_comm]
  rw [he] at hu
  exact (Finset.mem_union.mp hu).resolve_right hA

/-- Arbitrary reserve admissibility is invariant under the temporary charge/swap
operation, since it leaves the processed set and every deferred slot unchanged. -/
theorem prepay_next_reserve {F : RunFrontier M}
    {base pending A U Wx : Finset Plane} {p : RunColParams} {E m : ℕ}
    (S : ColStep anchorBase anchorPending F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te)
    (h : ReserveOK C r E m Wx S.nextFrontier U) :
    let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
    ReserveOK C r E m Wx (eraseChargedRun S'.nextFrontier A) U := h

#print axioms prepay_next_layout
#print axioms prepay_next_reserve

/-- The frozen column and its exact score remain unchanged under future prepayment.
Both the permanent entry ledger and the growing merged-apex ledger are retained. -/
theorem stepCol_prepay_tCur {F : RunFrontier M}
    {base pending A : Finset Plane} {p : RunColParams}
    (S : ColStep anchorBase anchorPending F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F))
    (hfresh : Disjoint A (colNextProc F S.pK S.qK S.tCur))
    (hpA : ∀ u ∈ A, dist S.pK u ≠ 1) (hqA : ∀ u ∈ A, dist S.qK u ≠ 1)
    (htA : ∀ t, S.tCur = some t →
      (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ p.te)
    (hfl : Disjoint A (colFlanks S.sNext S.rCurNext S.rNextNext))
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pending))
    (hbase : base ⊆ F.proc) (hanchor : anchorBase ⊆ F.proc) {dp : DP10}
    (hdp : SoundDP10Pre anchorBase anchorPending F base pending dp) :
    let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
    SoundDP10Pre anchorBase anchorPending (eraseChargedRun S'.nextFrontier A)
      (insOpt S.tCur base) A (stepColP p dp) := by
  classical
  let S' := colStep_charge_future S hX hdef hfresh hpA hqA htA
  have hdp' : SoundDP10Pre anchorBase anchorPending (chargePrepaid F A hX hdef) base pending dp :=
    fun kv hkv hgt => RealizesPre.charge_future hX hdef hcontact (hdp kv hkv hgt)
  have hstep := SoundDP10Pre.stepCol S' hbase hanchor hdp'
  apply SoundDP10Pre.preSwap hstep hX
  intro _ _ _ u hu _
  apply charged_persists_outside_next_flanks S' (Finset.mem_union_right _ hu)
  exact fun hn => Finset.disjoint_left.mp hfl hu hn

theorem old_flank_contact_step_sound {F : RunFrontier M} {baseProc pending : Finset Plane}
    (p : RunColParams) (n : ℕ) (hte : p.te = n + 1) (hbase : baseProc ⊆ F.proc) (hanchor : anchorBase ⊆ F.proc)
    (S : ColStep anchorBase anchorPending F baseProc pending p.stKm1Is3 p.tKm2Ex p.tEx true p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow n p.qExtK)
    {d : DP10} (hd : SoundDP10Pre anchorBase anchorPending F baseProc pending d) :
    SoundDP10Pre anchorBase anchorPending S.nextFrontier baseProc pending (stepColP p d) := by
  apply SoundDP10Pre.stepCol_of_entry hd
  intro x v ch y w hx hv hch he hw
  obtain ⟨w', he', hww⟩ := old_flank_contact_entry_le p n hte x v ch he
  have hsingle : SoundDP10Pre anchorBase anchorPending F baseProc pending [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  have hout := SoundDP10Pre.stepCol S hbase hanchor hsingle
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 p.tKm2Ex p.tEx true p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow n p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact RealizesPre.mono (hww.trans hle)
    (hout (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

#print axioms old_flank_contact_step_sound

#print axioms colStep_charge_future
#print axioms charged_persists_outside_next_flanks
#print axioms RealizesPre.charge_future
#print axioms RealizesPre.shrink
#print axioms RealizesPre.mono
#print axioms SoundDP10Pre.preSwap
#print axioms stepCol_prepay_tCur

#print axioms SoundDP10Pre.stepCol
#print axioms RealizesPre.to_prefix
#print axioms RealizesPre.to_anchor
#print axioms RealizesPre.of_initial

theorem SoundDP10Pre.mono_leBool {F : RunFrontier M} {baseProc pending : Finset Plane}
    {d₁ d₂ : DP10} (hle : DP10.leBool d₁ d₂ = true)
    (h : SoundDP10Pre anchorBase anchorPending F baseProc pending d₂) :
    SoundDP10Pre anchorBase anchorPending F baseProc pending d₁ :=
  AssocDP.sound_of_leBool (Realizes := RealizesPre anchorBase anchorPending F baseProc pending)
    (fun _ _ _ h hR => RealizesPre.mono h hR) hle h

#print axioms SoundDP10Pre.mono_leBool

theorem SoundDP10Pre.of_leShiftZero {F : RunFrontier M} {baseProc pending : Finset Plane}
    {d w : DP10} (hle : DP10.leShiftBool 0 w d = true)
    (h : SoundDP10Pre anchorBase anchorPending F baseProc pending d) : SoundDP10Pre anchorBase anchorPending F baseProc pending w := by
  intro kv hkv hgt
  obtain ⟨z, hz, hzle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle kv hkv)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, add_zero] at hzle
  have hreal := h z hz (lt_of_lt_of_le hgt hzle.2)
  rw [hzle.1.1] at hreal
  exact RealizesPre.mono hzle.2 hreal

theorem remembered_merge_step_sound {F : RunFrontier M} {baseProc pending : Finset Plane} (p : RunColParams)
    (hbase : baseProc ⊆ F.proc) (hanchor : anchorBase ⊆ F.proc)
    (S : ColStep anchorBase anchorPending F baseProc pending p.stKm1Is3 false p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    {d : DP10} (hd : SoundDP10Pre anchorBase anchorPending F baseProc pending d) : SoundDP10Pre anchorBase anchorPending S.nextFrontier baseProc pending (stepColP p d) := by
  apply SoundDP10Pre.stepCol_of_entry hd
  intro x v ch y w hx hv hch he hw
  obtain ⟨w', he', hww⟩ := remembered_merge_entry_le p x v ch he
  have hsingle : SoundDP10Pre anchorBase anchorPending F baseProc pending [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  have hout := SoundDP10Pre.stepCol S hbase hanchor hsingle
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 false p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact RealizesPre.mono (hww.trans hle)
    (hout (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

theorem frozen_raw_step_sound {F : RunFrontier M} {baseProc pending : Finset Plane} (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch)
    (hbase : baseProc ⊆ F.proc) (hanchor : anchorBase ⊆ F.proc)
    (S : ColStep anchorBase anchorPending F baseProc pending (b.physicalParams s c).stKm1Is3 (b.physicalParams s c).tKm2Ex
      (b.physicalParams s c).tEx (b.physicalParams s c).uS (b.physicalParams s c).uR
      (b.physicalParams s c).sKm2Op (b.physicalParams s c).sKm1Op
      (b.physicalParams s c).rKm1Op (b.physicalParams s c).rKOp
      (b.physicalParams s c).closeTNow (b.physicalParams s c).te (b.physicalParams s c).qExtK)
    {d : DP10} (hd : SoundDP10Pre anchorBase anchorPending F baseProc pending d) :
    SoundDP10Pre anchorBase anchorPending S.nextFrontier baseProc pending (stepColP (b.params s c) d) := by
  by_cases h : s.prev = .st3
  · have ht : (b.physicalParams s c).tKm2Ex = false := by
      simp [FrozenBranch.physicalParams, FrozenState.deferred, h, V10ColState.is3]
    have H := remembered_merge_step_sound (anchorBase := anchorBase) (anchorPending := anchorPending) (F := F) (pending := pending) (b.params s c) hbase hanchor
    have hp : b.physicalParams s c = { b.params s c with tKm2Ex := false } := by
      exact congrArg (fun z => { b.params s c with tKm2Ex := z }) ht
    generalize he : b.physicalParams s c = p at S ⊢
    have he' : p = { b.params s c with tKm2Ex := false } := he.symm.trans hp
    clear he
    cases he'
    exact H S hd
  · rw [← frozen_params_eq_of_not_three s c b h]
    exact SoundDP10Pre.stepCol S hbase hanchor hd

def SoundPool10Pre (anchorBase anchorPending : Finset Plane) (F : RunFrontier M)
    (base pending : Finset Plane) (pool : List DP10) : Prop :=
  ∃ d ∈ pool, SoundDP10Pre anchorBase anchorPending F base pending d

theorem SoundPool10Pre.to_anchor {F : RunFrontier M} {base pending : Finset Plane} {pool : List DP10}
    (h : SoundPool10Pre anchorBase anchorPending F base pending pool) :
    PrefixPrepay.SoundPool10Pre F anchorBase anchorPending pool := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨d, hd, fun s hm hv => (hs s hm hv).to_anchor⟩

theorem SoundPool10Pre.of_initial {F : RunFrontier M} {base P Q : Finset Plane} {pool : List DP10}
    (hQP : Q ⊆ P) (h : PrefixPrepay.SoundPool10Pre F base P pool) :
    SoundPool10Pre base P F base Q pool := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨d, hd, fun s hm hv => RealizesPre.of_initial hQP (hs s hm hv)⟩

/-- The table checker transports a physical trace with changing dynamic prefix and
pending region. Its permanent incoming-prefix ledger survives to the final frontier. -/
theorem frozen_reachable_fixpoint_run (T : FixPoolTable) (hT : T.closedOK = true)
    (ctrlOf : FrozenState → ℕ) {cap L : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    {cols : ℕ → V10ColState} {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (htrace : FrozenTrace cap cols states branches L) (hfirst : allowedFirst (cols 0))
    (F : ℕ → RunFrontier M) (base pending : ℕ → Finset Plane)
    (hP : SoundPool10Pre anchorBase anchorPending (F 0) (base 0) (pending 0)
      (T.poolAt (ctrlOf (states 0))))
    (hstep : ∀ i < L, ∀ dp,
      SoundDP10Pre anchorBase anchorPending (F i) (base i) (pending i) dp →
      SoundDP10Pre anchorBase anchorPending (F (i + 1)) (base (i + 1)) (pending (i + 1))
        (stepColP ((branches i).params (states i) (cols (i + 1))) dp)) :
    SoundPool10Pre anchorBase anchorPending (F L) (base L) (pending L)
      (T.poolAt (ctrlOf (states L))) := by
  suffices ∀ i ≤ L, SoundPool10Pre anchorBase anchorPending (F i) (base i) (pending i)
      (T.poolAt (ctrlOf (states i))) from this L le_rfl
  intro i hi
  induction i with
  | zero => exact hP
  | succ i ih =>
    obtain ⟨d, hd, hs⟩ := ih (by omega)
    have hre := htrace.reachable allowedFirst hfirst (show i ≤ L by omega)
    have hedge := hcov _ _ hre _ _ _ (htrace.step i (by omega))
    have hc := T.edge_sound hT hedge
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    exact ⟨w, hw, SoundDP10Pre.of_leShiftZero hle (hstep i (by omega) d hs)⟩

#print axioms SoundDP10Pre.of_leShiftZero
#print axioms remembered_merge_step_sound
#print axioms frozen_raw_step_sound
#print axioms SoundPool10Pre.to_anchor
#print axioms SoundPool10Pre.of_initial
#print axioms frozen_reachable_fixpoint_run

/-- The prepay step advances the geometric processed-set invariant. -/
theorem processedAt_next {F : RunFrontier M} {anchor base pending : Finset Plane} {m : ℕ}
    (hm : 1 ≤ m) {p : RunColParams}
    (S : ColStep anchor (entryPending C r) F base pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hP : S.pK = ivP C r (m + 1)) (hQ : S.qK = ivQ C r (m + 1))
    (hT : ∀ t, S.tCur = some t → MergedAt C r m ∧ t = mergedApex C r m)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x) :
    ∀ x ∈ S.nextFrontier.proc, ProcessedAt C r anchor (m + 1) x := by
  intro x hx
  change x ∈ colNextProc F S.pK S.qK S.tCur at hx
  simp only [colNextProc, Finset.mem_insert, mem_insOpt] at hx
  rcases hx with rfl | rfl | ht | hx
  · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inl hP⟩)
  · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inr hQ⟩)
  · exact Or.inr (Or.inr ⟨m, hm, by omega, (hT x ht).1, (hT x ht).2⟩)
  · exact processedAt_mono (by omega) (hproc x hx)

/-- All nonnumeric prepayment obligations follow from the clean-strip geometry.
The result retains arbitrary reservations and exact merged-apex provenance. -/
theorem geometric_prepaid_step (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    {p : RunColParams}
    (S : ColStep anchor (entryPending C r) F base (pendingFrom C r m)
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
      G.charged ⊆ S.nextFrontier.charged ∧
      (∀ x ∈ G.proc, ProcessedAt C r anchor (m + 1) x) ∧
      MergedProvenance C r (m + 1) G ∧ insOpt S.tCur base ⊆ G.proc ∧
      (∀ dp, SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        SoundDP10Pre anchor (entryPending C r) G (insOpt S.tCur base)
          (pendingFrom C r (m + 1)) (stepColP p dp)) ∧
      (∀ E Wx U, ReserveOK C r E (m + 1) Wx S.nextFrontier U →
        ReserveOK C r E (m + 1) Wx G U) := by
  classical
  let A := pendingFrom C r (m + 1)
  have hX : A ⊆ M.X := pendingFrom_subset_X _
  have hdef : Disjoint A (runDeferred F) := pendingFrom_disjoint_deferred hS hend hfresh hproc hslots
  have hnew := processedAt_next hm S hP hQ hT hproc
  have hn : Disjoint A (colNextProc F S.pK S.qK S.tCur) :=
    Finset.disjoint_left.mpr fun _ hu hx => pendingFrom_not_processed hS hend hfresh hu (hnew _ hx)
  have hpA : ∀ u ∈ A, dist S.pK u ≠ 1 := by
    rw [hP]; exact fun _ hu => pendingFrom_not_adj_p hS le_rfl hu
  have hqA : ∀ u ∈ A, dist S.qK u ≠ 1 := by
    rw [hQ]; exact fun _ hu => pendingFrom_not_adj_q hS (by omega) le_rfl hu
  have hfl : Disjoint A (colFlanks S.sNext S.rCurNext S.rNextNext) := by
    rw [hrn]; exact pendingFrom_disjoint_next_flanks hm hs hr
  have hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ pendingFrom C r m) := by
    intro x hx u hu hd
    exact Or.inr ⟨ha (pendingFrom_contact_base hS (hproc x hx) hu hd),
      pendingFrom_antitone (by omega : m ≤ m + 1) hu⟩
  let S' := colStep_charge_future S hX hdef hn hpA hqA hTE
  let G := eraseChargedRun S'.nextFrontier A
  have hlay := prepay_next_layout S hX hdef hn hpA hqA hTE
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, hrn, hlay.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact hnew
  · intro x hx
    change (if p.closeTNow then none else S.tCur) = some x at hx
    split at hx
    · cases hx
    · simpa only [Nat.add_sub_cancel] using And.intro (by omega : 2 ≤ m + 1) (hT x hx)
  · intro x hx
    change x ∈ colNextProc F S.pK S.qK S.tCur
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    rcases mem_insOpt.mp hx with ht | hx
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr (hb hx)))
  · exact fun _ hd => stepCol_prepay_tCur S hX hdef hn hpA hqA hTE hfl hcontact hb (ha.trans hb) hd
  · intro E Wx U hu
    exact prepay_next_reserve S hX hdef hn hpA hqA hTE hu

#print axioms processedAt_next
#print axioms geometric_prepaid_step

/-- Cost domination transports the exact physical step even when prepayment changes
the paid prefix and pending region. The geometric target frontier remains fixed. -/
theorem discounted_step_transport {F G : RunFrontier M}
    {base pending nextBase nextPending : Finset Plane} (p : RunColParams) (n : ℕ)
    (hte : p.te = n + 1)
    (hphysical : ∀ d, SoundDP10Pre anchorBase anchorPending F base pending d →
      SoundDP10Pre anchorBase anchorPending G nextBase nextPending
        (DP10.stepCol p.stKm1Is3 p.tKm2Ex p.tEx true p.uR p.sKm2Op p.sKm1Op
          p.rKm1Op p.rKOp p.closeTNow n p.qExtK d)) :
    ∀ d, SoundDP10Pre anchorBase anchorPending F base pending d →
      SoundDP10Pre anchorBase anchorPending G nextBase nextPending (stepColP p d) := by
  intro d hd
  apply SoundDP10Pre.stepCol_transport_of_entry hd
  intro x v ch y w hx _ hch he hw
  obtain ⟨w', he', hww⟩ := old_flank_contact_entry_le p n hte x v ch he
  have hsingle : SoundDP10Pre anchorBase anchorPending F base pending [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 p.tKm2Ex p.tEx true p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow n p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact RealizesPre.mono (hww.trans hle)
    (hphysical _ hsingle (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

theorem remembered_step_transport {F G : RunFrontier M}
    {base pending nextBase nextPending : Finset Plane} (p : RunColParams)
    (hphysical : ∀ d, SoundDP10Pre anchorBase anchorPending F base pending d →
      SoundDP10Pre anchorBase anchorPending G nextBase nextPending
        (DP10.stepCol p.stKm1Is3 false p.tEx p.uS p.uR p.sKm2Op p.sKm1Op
          p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK d)) :
    ∀ d, SoundDP10Pre anchorBase anchorPending F base pending d →
      SoundDP10Pre anchorBase anchorPending G nextBase nextPending (stepColP p d) := by
  intro d hd
  apply SoundDP10Pre.stepCol_transport_of_entry hd
  intro x v ch y w hx _ hch he hw
  obtain ⟨w', he', hww⟩ := remembered_merge_entry_le p x v ch he
  have hsingle : SoundDP10Pre anchorBase anchorPending F base pending [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 false p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact RealizesPre.mono (hww.trans hle)
    (hphysical _ hsingle (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

#print axioms discounted_step_transport
#print axioms remembered_step_transport

end AnchoredPrepay

/-- Assemble an actual physical column from the canonical geometric options.
External bounds and charge freshness are separated from the contact proofs so the
same constructor serves both ordinary and prepaid steps. -/
noncomputable def geometricColStepWithQBudget (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x) (hanchor : anchor ⊆ F.proc)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hp : F.pPrev = ivP C r m) (hq : F.qPrev = ivQ C r m)
    (hprev : MergedProvenance C r m F)
    (hprevActive : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1)))
    (hsPrev : ∀ u, F.sPrev = some u → 2 ≤ m ∧ v10RightSlot C r (m - 1) = some u)
    (hrCur : ∀ u, F.rCur = some u → v10LeftSlot C r m = some u)
    (htrack : 2 ≤ m → MergedAt C r (m - 1) →
      F.rNext = v10LeftSlot C r (m + 1) ∨ mergedApex C r (m - 1) ∈ base)
    (hbaseP : ∀ x ∈ anchor, dist x (ivP C r (m + 1)) ≠ 1 ∧ x ≠ ivP C r (m + 1))
    (hbaseQ : ∀ x ∈ anchor, dist x (ivQ C r (m + 1)) ≠ 1 ∧ x ≠ ivQ C r (m + 1))
    (hbaseT : MergedAt C r m → ∀ x ∈ anchor,
      dist x (mergedApex C r m) ≠ 1 ∧ x ≠ mergedApex C r m)
    (hpCh : ivP C r (m + 1) ∉ F.charged) (hqCh : ivQ C r (m + 1) ∉ F.charged)
    (hp2Ch : ivP C r (m + 2) ∉ F.charged) (_hq2Ch : ivQ C r (m + 2) ∉ F.charged)
    (htCh : MergedAt C r m → mergedApex C r m ∉ F.charged)
    (look : Option Plane)
    (hlook : ∀ u, look = some u → m + 4 ≤ intLen C r ∧
      v10LeftSlot C r (m + 2) = some u ∧ ¬ MergedAt C r (m + 1))
    (us closeNow : Bool) (te qExt : ℕ)
    (hQE : (unitNbs M.X (ivQ C r (m + 1)) ∩
      (F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) look)).card ≤ qExt)
    (hnoS : us = false → ∀ u, F.sPrev = some u → MergedAt C r m →
      dist (mergedApex C r m) u ≠ 1)
    (hTE : MergedAt C r m →
      (unitNbs M.X (mergedApex C r m) ∩
        (F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) look)).card ≤ te) :
    AnchoredPrepay.ColStep anchor (entryPending C r) F base (pendingFrom C r m)
      (v10ColState C r m).is3 F.tPrev.isSome (columnMerged C r m).isSome us look.isSome
      F.sPrev.isSome (columnRightOpen C r m).isSome F.rCur.isSome (columnLeftOpen C r m).isSome
      closeNow te qExt := by
  classical
  have hpFresh : ivP C r (m + 1) ∉ F.proc := fun h =>
    processedAt_p_fresh hS (by omega) (fun hb => (hbaseP _ hb).2 rfl) (hproc _ h)
  have hqFresh : ivQ C r (m + 1) ∉ F.proc := fun h =>
    processedAt_q_fresh hS hend (fun hb => (hbaseQ _ hb).2 rfl) (hproc _ h)
  have hqp : ivQ C r (m + 1) ≠ ivP C r (m + 1) := by
    intro he
    have hd := (ivQ_dists C r (m + 1)).1
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  refine {
    pK := ivP C r (m + 1), qK := ivQ C r (m + 1), tCur := columnMerged C r m
    sNext := columnRightOpen C r m, rCurNext := columnLeftOpen C r m, rNextNext := look
    ht_prev_eq := rfl, ht_cur_eq := rfl, hs_prev_eq := rfl, hr_cur_eq := rfl
    hs_next_eq := rfl, hr_next_eq := rfl, hrn_next_eq := rfl
    hpK_X := C.mem_X _, hqK_X := ivQ_mem_X C r (hS.htri (m + 1) (by omega))
    hpK_fresh := ⟨hpFresh, hpCh⟩, hqK_fresh := ⟨hqFresh, hqCh, hqp⟩
    htCur_fresh := ?_, hpK_nbs_proc := ?_, hqK_nbs_proc := ?_, htCur_nbs_proc := ?_
    htCur_not_pK := ?_, hpK_ext := ?_, hqK_ext := ?_, htCur_ext := ?_
    hpPrev_not_qK := ?_, hpPrev_not_tCur := ?_, htPrev_not_pK := ?_, htPrev_not_qK := ?_
    hsPrev_not_pKqK := ?_, hrCur_not_pKqK := ?_, hnext_flanks := ?_, hnew_ne_old_flanks := ?_ }
  · intro t htc
    obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
    exact ⟨ht.1, fun h => processedAt_t_fresh hS (by omega) ht
      (fun hb => (hbaseT ht _ hb).2 rfl) (hproc _ h), htCh ht,
      merged_ne_p hS (by omega) ht _ (by omega), merged_ne_q hS (by omega) ht _ (by omega)⟩
  · intro x hx hd
    simpa only [hp, hq] using processedAt_p_neighbors hS (by omega)
      (fun x hx => (hbaseP x hx).1) (hproc x hx) hd
  · intro x hx hd
    exact (processedAt_q_neighbors hS (by omega)
      (fun x hx => (hbaseQ x hx).1) (hproc x hx) hd).trans hq.symm
  · intro t htc x hx hd
    obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
    exact processedAt_t_neighbors_deferred hS (by omega) ht hq hprevActive
      (fun x hx => (hbaseT ht x hx).1) hproc hx hd
  · intro t htc
    obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
    exact merged_base_far hS (by omega) ht
  · have hN : unitNbs M.X (ivP C r (m + 1)) =
        {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
      have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1))
        (hS.hdeg (m + 1) (by omega) (by omega))
        (by rw [prev_intVert_succ]; exact hS.htri m (by omega))
        (hS.htri (m + 1) (by omega))).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at h
      exact h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    have hc := (Finset.mem_sdiff.mp hc).1
    rw [hN] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (hp ▸ hc)
    · exact hp2Ch hc
    · exact F.hq_not_ch (hq ▸ hc)
    · exact hqCh hc
  · exact hQE
  · intro t htc
    obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
    exact hTE ht
  · rw [hp]
    exact (interval_p_q_dist_gt_one_right C r hS.hT (by omega : m + 1 ≤ m + 1) (by omega)).2.1
  · intro t htc
    obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
    rw [hp]
    exact (p_far_merged hS le_rfl (by omega) ht).1
  · intro t htc
    obtain ⟨hm2, ht, rfl⟩ := hprev t htc
    exact (merged_far_p hS (by omega : m - 1 + 2 ≤ m + 1) (by omega) ht).1
  · intro t htc
    obtain ⟨hm2, ht, rfl⟩ := hprev t htc
    exact (merged_far_q hS (by omega : m - 1 + 2 ≤ m + 1) (by omega) ht).1
  · intro u hu
    obtain ⟨hm2, hur⟩ := hsPrev u hu
    have hU := v10RightSlot_mem hS (by omega) (by omega) hur
    refine ⟨?_, ?_, ?_⟩
    · exact upper_not_adj_interior_p hS (by omega) (by omega) (by omega) (by omega) hU
    · exact fun hd => (upper_far_q_right hS (by omega) (by omega)
        (show m - 1 + 2 ≤ m + 1 by omega) (by omega) hU).2.1 (by rwa [dist_comm])
    · intro hus t htc
      obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
      exact hnoS hus u hu ht
  · intro u hu
    have hul := hrCur u hu
    have hU := v10LeftSlot_mem hS hm (by omega) hul
    refine ⟨upper_not_adj_interior_p hS hm (by omega) (by omega) (by omega) hU,
      v10LeftSlot_not_next hS hm hend hul, ?_⟩
    intro h3 t htc
    obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
    have hs3 : v10ColState C r m = .st3 := by
      cases hs : v10ColState C r m <;> simp_all [V10ColState.is3]
    exact fun hd => st3_left_not_adj_merged hS hm hend hs3 ht hul (by rwa [dist_comm])
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨huX, huFresh, hn⟩ := columnRightOpen_spec hS hm hend hproc hanchor hfresh hq hprevActive hu
      refine ⟨huX, huFresh, ?_⟩
      intro x hx hd
      rcases hn x hx hd with h | h | ⟨hx, ha, hp⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hx, Or.inr (Or.inr ⟨ha, hp⟩)⟩)
    · intro u hu
      obtain ⟨huX, huFresh, hn⟩ := columnLeftOpen_spec hS hm hend hproc hfresh htrack hu
      refine ⟨huX, huFresh, ?_⟩
      intro x hx hd
      rcases hn x hx hd with h | ⟨hx, hr | hb | ha⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx, Or.inl hr⟩
      · exact Or.inr ⟨hx, Or.inr (Or.inr (Or.inl hb))⟩
      · exact Or.inr ⟨hx, Or.inr (Or.inr (Or.inr ha))⟩
    · intro u hu
      obtain ⟨hmD, hul, hn⟩ := hlook u hu
      obtain ⟨huX, huFresh, hn⟩ := lookaheadLeft_spec hS hm hmD hproc hfresh hn hul
      refine ⟨huX, huFresh, ?_⟩
      intro x hx hd
      rcases hn x hx hd with h | ⟨hx, ha, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx, Or.inr (Or.inr ⟨ha, hp⟩)⟩
  · constructor
    · intro u hu
      have hul := hrCur u hu
      have hU := v10LeftSlot_mem hS hm (by omega) hul
      refine ⟨upper_ne_p hS hm (by omega) (by omega) hU,
        upper_ne_q hS hm (by omega) (by omega) hU, ?_⟩
      intro t htc he
      obtain ⟨_, rfl⟩ := columnMerged_some.mp htc
      exact v10LeftSlot_not_next hS hm hend hul (by rw [he]; exact mergedApex_dist_right C r m)
    · intro u hu
      obtain ⟨hm2, hur⟩ := hsPrev u hu
      have hU := v10RightSlot_mem hS (by omega) (by omega) hur
      refine ⟨upper_ne_p hS (by omega) (by omega) (by omega) hU,
        upper_ne_q hS (by omega) (by omega) (by omega) hU, ?_⟩
      intro t htc he
      obtain ⟨_, rfl⟩ := columnMerged_some.mp htc
      have hd := (upper_far_q_right hS (by omega) (by omega)
        (show m - 1 + 2 ≤ m + 1 by omega) (by omega) hU).2.1
      apply hd
      rw [he, dist_comm]
      exact mergedApex_dist_right C r m

/-- Ordinary interior-column specialization. -/
noncomputable def geometricColStep (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x) (hanchor : anchor ⊆ F.proc)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hp : F.pPrev = ivP C r m) (hq : F.qPrev = ivQ C r m)
    (hprev : MergedProvenance C r m F)
    (hprevActive : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1)))
    (hsPrev : ∀ u, F.sPrev = some u → 2 ≤ m ∧ v10RightSlot C r (m - 1) = some u)
    (hrCur : ∀ u, F.rCur = some u → v10LeftSlot C r m = some u)
    (htrack : 2 ≤ m → MergedAt C r (m - 1) →
      F.rNext = v10LeftSlot C r (m + 1) ∨ mergedApex C r (m - 1) ∈ base)
    (hbaseP : ∀ x ∈ anchor, dist x (ivP C r (m + 1)) ≠ 1 ∧ x ≠ ivP C r (m + 1))
    (hbaseQ : ∀ x ∈ anchor, dist x (ivQ C r (m + 1)) ≠ 1 ∧ x ≠ ivQ C r (m + 1))
    (hbaseT : MergedAt C r m → ∀ x ∈ anchor,
      dist x (mergedApex C r m) ≠ 1 ∧ x ≠ mergedApex C r m)
    (hpCh : ivP C r (m + 1) ∉ F.charged) (hqCh : ivQ C r (m + 1) ∉ F.charged)
    (hp2Ch : ivP C r (m + 2) ∉ F.charged) (hq2Ch : ivQ C r (m + 2) ∉ F.charged)
    (htCh : MergedAt C r m → mergedApex C r m ∉ F.charged)
    (hslots : Disjoint F.charged (v10SlotSet C r (m + 1)))
    (look : Option Plane)
    (hlook : ∀ u, look = some u → m + 4 ≤ intLen C r ∧
      v10LeftSlot C r (m + 2) = some u ∧ ¬ MergedAt C r (m + 1))
    (us closeNow : Bool) (te : ℕ)
    (hnoS : us = false → ∀ u, F.sPrev = some u → MergedAt C r m →
      dist (mergedApex C r m) u ≠ 1)
    (hTE : MergedAt C r m →
      (unitNbs M.X (mergedApex C r m) ∩
        (F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) look)).card ≤ te) :
    AnchoredPrepay.ColStep anchor (entryPending C r) F base (pendingFrom C r m)
      (v10ColState C r m).is3 F.tPrev.isSome (columnMerged C r m).isSome us look.isSome
      F.sPrev.isSome (columnRightOpen C r m).isSome F.rCur.isSome (columnLeftOpen C r m).isSome
      closeNow te (v10ColState C r (m + 1)).qExt := by
  apply geometricColStepWithQBudget hS hm hend hproc hanchor hfresh hp hq hprev hprevActive hsPrev hrCur
    htrack hbaseP hbaseQ hbaseT hpCh hqCh hp2Ch hq2Ch htCh look hlook us closeNow te _ ?_ hnoS hTE
  refine v10_q_charged_exact hS (by omega) hend hpCh hp2Ch ?_ hq2Ch ?_
  · simpa only [Nat.add_sub_cancel, ← hq] using F.hq_not_ch
  · intro u hu
    exact Or.inl (fun hc => Finset.disjoint_left.mp hslots hc hu)

/-- A terminal single-right column pays its upper neighbor as one external neighbor.
No uncharged-slot hypothesis is imposed on that neighbor. -/
noncomputable def geometricTerminalColStep (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x) (hanchor : anchor ⊆ F.proc)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hp : F.pPrev = ivP C r m) (hq : F.qPrev = ivQ C r m)
    (hprev : MergedProvenance C r m F)
    (hprevActive : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1)))
    (hsPrev : ∀ u, F.sPrev = some u → 2 ≤ m ∧ v10RightSlot C r (m - 1) = some u)
    (hrCur : ∀ u, F.rCur = some u → v10LeftSlot C r m = some u)
    (htrack : 2 ≤ m → MergedAt C r (m - 1) →
      F.rNext = v10LeftSlot C r (m + 1) ∨ mergedApex C r (m - 1) ∈ base)
    (hbaseP : ∀ x ∈ anchor, dist x (ivP C r (m + 1)) ≠ 1 ∧ x ≠ ivP C r (m + 1))
    (hbaseQ : ∀ x ∈ anchor, dist x (ivQ C r (m + 1)) ≠ 1 ∧ x ≠ ivQ C r (m + 1))
    (hbaseT : MergedAt C r m → ∀ x ∈ anchor,
      dist x (mergedApex C r m) ≠ 1 ∧ x ≠ mergedApex C r m)
    (hpCh : ivP C r (m + 1) ∉ F.charged) (hqCh : ivQ C r (m + 1) ∉ F.charged)
    (hp2Ch : ivP C r (m + 2) ∉ F.charged) (hq2Ch : ivQ C r (m + 2) ∉ F.charged)
    (htCh : MergedAt C r m → mergedApex C r m ∉ F.charged)
    (hterminal : v10ColState C r (m + 1) = .st1R)
    (look : Option Plane)
    (hlook : ∀ u, look = some u → m + 4 ≤ intLen C r ∧
      v10LeftSlot C r (m + 2) = some u ∧ ¬ MergedAt C r (m + 1))
    (us closeNow : Bool) (te : ℕ)
    (hnoS : us = false → ∀ u, F.sPrev = some u → MergedAt C r m →
      dist (mergedApex C r m) u ≠ 1)
    (hTE : MergedAt C r m →
      (unitNbs M.X (mergedApex C r m) ∩
        (F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) look)).card ≤ te) :
    AnchoredPrepay.ColStep anchor (entryPending C r) F base (pendingFrom C r m)
      (v10ColState C r m).is3 F.tPrev.isSome (columnMerged C r m).isSome us look.isSome
      F.sPrev.isSome (columnRightOpen C r m).isSome F.rCur.isSome (columnLeftOpen C r m).isSome
      closeNow te (effectiveLast (v10ColState C r (m + 1))).qExt := by
  apply geometricColStepWithQBudget hS hm hend hproc hanchor hfresh hp hq hprev hprevActive hsPrev hrCur
    htrack hbaseP hbaseQ hbaseT hpCh hqCh hp2Ch hq2Ch htCh look hlook us closeNow te _ ?_ hnoS hTE
  apply effectiveLast_q_budget (by omega) hterminal hpCh hp2Ch ?_ hq2Ch
  simpa only [Nat.add_sub_cancel, ← hq] using F.hq_not_ch

/-- Kernel-checked terminal execution with the external singleton charge. -/
theorem geometricTerminalColStep_sound (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor base : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x) (hanchor : anchor ⊆ F.proc)
    (hfresh : ∀ u ∈ entryPending C r, u ∉ anchor)
    (hp : F.pPrev = ivP C r m) (hq : F.qPrev = ivQ C r m)
    (hprev : MergedProvenance C r m F)
    (hprevActive : 2 ≤ m → MergedAt C r (m - 1) → v10ColState C r m ≠ .st3 →
      F.tPrev = some (mergedApex C r (m - 1)))
    (hsPrev : ∀ u, F.sPrev = some u → 2 ≤ m ∧ v10RightSlot C r (m - 1) = some u)
    (hrCur : ∀ u, F.rCur = some u → v10LeftSlot C r m = some u)
    (htrack : 2 ≤ m → MergedAt C r (m - 1) →
      F.rNext = v10LeftSlot C r (m + 1) ∨ mergedApex C r (m - 1) ∈ base)
    (hbaseP : ∀ x ∈ anchor, dist x (ivP C r (m + 1)) ≠ 1 ∧ x ≠ ivP C r (m + 1))
    (hbaseQ : ∀ x ∈ anchor, dist x (ivQ C r (m + 1)) ≠ 1 ∧ x ≠ ivQ C r (m + 1))
    (hbaseT : MergedAt C r m → ∀ x ∈ anchor,
      dist x (mergedApex C r m) ≠ 1 ∧ x ≠ mergedApex C r m)
    (hpCh : ivP C r (m + 1) ∉ F.charged) (hqCh : ivQ C r (m + 1) ∉ F.charged)
    (hp2Ch : ivP C r (m + 2) ∉ F.charged) (hq2Ch : ivQ C r (m + 2) ∉ F.charged)
    (htCh : MergedAt C r m → mergedApex C r m ∉ F.charged)
    (hterminal : v10ColState C r (m + 1) = .st1R)
    (look : Option Plane)
    (hlook : ∀ u, look = some u → m + 4 ≤ intLen C r ∧
      v10LeftSlot C r (m + 2) = some u ∧ ¬ MergedAt C r (m + 1))
    (us closeNow : Bool) (te : ℕ)
    (hnoS : us = false → ∀ u, F.sPrev = some u → MergedAt C r m →
      dist (mergedApex C r m) u ≠ 1)
    (hTE : MergedAt C r m →
      (unitNbs M.X (mergedApex C r m) ∩
        (F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) look)).card ≤ te)
    {dp : DP10} (hbase : base ⊆ F.proc)
    (hd : AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp) :
    let S := geometricTerminalColStep hS hm hend hproc hanchor hfresh hp hq hprev hprevActive hsPrev hrCur
      htrack hbaseP hbaseQ hbaseT hpCh hqCh hp2Ch hq2Ch htCh hterminal look hlook us closeNow te hnoS hTE
    AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) S.nextFrontier base (pendingFrom C r m)
      (DP10.stepCol (v10ColState C r m).is3 F.tPrev.isSome (columnMerged C r m).isSome
        us look.isSome F.sPrev.isSome (columnRightOpen C r m).isSome F.rCur.isSome
        (columnLeftOpen C r m).isSome closeNow te 1 dp) := by
  have h := AnchoredPrepay.SoundDP10Pre.stepCol
    (geometricTerminalColStep hS hm hend hproc hanchor hfresh hp hq hprev hprevActive hsPrev hrCur
      htrack hbaseP hbaseQ hbaseT hpCh hqCh hp2Ch hq2Ch htCh hterminal look hlook us closeNow te hnoS hTE) hbase hanchor hd
  simpa only [hterminal, effectiveLast, V10ColState.qExt] using h

#print axioms geometricTerminalColStep_sound

/-- Charge one terminal upper neighbor, paying it only when the current apex is
selected. Every other possible contact has already been paid by the entry prefix. -/
theorem pay_terminal_q {F : RunFrontier M} {base pending A : Finset Plane}
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred F)) (hcard : A.card ≤ 1)
    (hcontact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      x = F.qPrev ∨ (x ∈ base ∧ u ∈ pending) ∨ u ∈ F.charged)
    {s : State10} {v : ℤ} (h : PrefixPrepay.RealizesPre F base pending s v) :
    PrefixPrepay.RealizesPre (chargePrepaid F A hX hdef) base pending s
      (v + if s.xq then W_N else 0) := by
  classical
  obtain ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, hscore⟩ := h
  refine ⟨T, pre, hsub, hpre, hind, hne, hbits, hxp, hxq, hxt,
    hcp, hcq, hct, hcs, hcr, hcrn, hpaid, ?_⟩
  have hsubNb : openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre) ⊆
      (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ (if s.xq then A else ∅) := by
    intro u hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hc with hc | hp
    · rcases Finset.mem_union.mp hc with hc | ha
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_left _ hc⟩)
      · obtain ⟨_, _, x, hx, hd⟩ := Finset.mem_filter.mp hn
        rcases hcontact x (hsub hx) u ha hd with he | ⟨hb, hp⟩ | hc
        · have hxq' : s.xq = true := hxq.mp (he ▸ hx)
          exact Finset.mem_union_right _ (by simpa only [hxq', ite_true] using ha)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨hn, Finset.mem_union_right _ (hpaid x hx hb u hp hd)⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_left _ hc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_right _ hp⟩)
  have hc := (Finset.card_le_card hsubNb).trans (Finset.card_union_le _ _)
  change v + (if s.xq then W_N else 0) ≤
    W_S * (T.card : ℤ) + W_N * ((openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre)).card : ℤ)
  simp only [RunFrontier.penScorePre] at hscore
  cases hx : s.xq with
  | false =>
    simp only [hx, Bool.false_eq_true, ite_false, Finset.card_empty, Nat.add_zero] at hc ⊢
    have hi : ((openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre)).card : ℤ) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : ℤ) := by exact_mod_cast hc
    have hWN : W_N ≤ 0 := by decide
    linarith [mul_le_mul_of_nonpos_left hi hWN]
  | true =>
    simp only [hx, ite_true] at hc ⊢
    have hi : ((openNbPlane M.X T ∩ ((F.charged ∪ A) ∪ pre)).card : ℤ) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : ℤ) + 1 := by
      exact_mod_cast hc.trans (Nat.add_le_add_left hcard _)
    have hWN : W_N ≤ 0 := by decide
    nlinarith [mul_le_mul_of_nonpos_left hi hWN]

/-- First-and-last-column transport: the extra external allowance pays the terminal
singleton without changing the selected set, the state, or the incoming-prefix ledger. -/
theorem init_pre_from_frontier_pay_terminal {F : Frontier M} {baseProc pending A : Finset Plane}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : ℕ} {d : DP13}
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1)
    (hd : SoundDP13 F d) (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred S.nextFrontier)) (hcard : A.card ≤ 1)
    (hcontact : ∀ x ∈ S.nextFrontier.proc, ∀ u ∈ A, dist x u = 1 →
      x = S.nextFrontier.qPrev ∨ (x ∈ baseProc ∧ u ∈ pending) ∨ u ∈ S.nextFrontier.charged) :
    PrefixPrepay.SoundDP10Pre (chargePrepaid S.nextFrontier A hX hdef) baseProc pending
      (initRunFromFrontier prev_q_alive merge_here has_L1 (q_ext1 + 1) d) := by
  classical
  apply init_pre_of_entry hd
  intro s ch k sc hreal hgt0 hstep _
  rcases ch with ⟨xp1, xq1⟩
  dsimp only [initRunFromFrontierEntry] at hstep
  have hguard : ((d.get s ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = false := by
    by_contra hg
    have ht : ((d.get s ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = true :=
      Bool.eq_true_of_not_eq_false hg
    simp [ht] at hstep
  simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
  rcases hstep with ⟨hk_eq, hsc_eq⟩
  subst hk_eq; subst hsc_eq
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
  obtain ⟨⟨_, hno_p_p1⟩, hno_p1_q1⟩ := hguard
  have hp := pay_terminal_q hX hdef hcard hcontact
    (init_pre_from_frontier_values S hbase hset hpending hactive hfresh
      s (d.get s) xp1 xq1 hreal hno_p_p1 hno_p1_q1)
  convert hp using 1 <;> cases xq1 <;>
    simp only [initValues, Bool.false_eq_true, ite_false, ite_true, Nat.cast_add, Nat.cast_one] <;> ring

theorem init_m1_extra_q (a b c : Bool) (qe qb : ℕ) (s : M1State) (v : ℤ)
    (ch : Option (Bool × Bool)) :
    initRunFromM1Entry a b c (qe + 1) qb s v ch =
      (initRunFromM1Entry a b c qe qb s v ch).map
        (fun z => (z.1, z.2 + if z.1.xq then W_N else 0)) := by
  cases ch with
  | none =>
    dsimp only [initRunFromM1Entry]
    split <;> simp
  | some pq =>
    obtain ⟨xp, xq⟩ := pq
    dsimp only [initRunFromM1Entry]
    split
    · rfl
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      cases xq <;> simp
      ring

/-- The one-column M1 entry uses the same conditional singleton payment. Its selected
boundary-apex branch has `xq = false` and incurs no extra charge. -/
theorem init_pre_from_m1_pay_terminal {F : M1OutFrontier M} {baseProc pending A : Finset Plane}
    {in_m1_sel has_L1 st1_is_2 : Bool} {qe qb : ℕ} {d : DP14}
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 qe qb)
    (hd : SoundM1Out F d) (hbase : baseProc ⊆ F.proc)
    (hset : pending ⊆ F.preSet) (hpending : pending ⊆ M.X)
    (hactive : ∀ u ∈ pending, dist F.pCur u ≠ 1)
    (hfresh : Disjoint pending S.nextFrontier.proc)
    (hX : A ⊆ M.X) (hdef : Disjoint A (runDeferred S.nextFrontier)) (hcard : A.card ≤ 1)
    (hcontact : ∀ x ∈ S.nextFrontier.proc, ∀ u ∈ A, dist x u = 1 →
      x = S.nextFrontier.qPrev ∨ (x ∈ baseProc ∧ u ∈ pending) ∨ u ∈ S.nextFrontier.charged) :
    PrefixPrepay.SoundDP10Pre (chargePrepaid S.nextFrontier A hX hdef) baseProc pending
      (initRunFromM1 in_m1_sel has_L1 st1_is_2 (qe + 1) qb d) := by
  classical
  apply init_m1_pre_of_entry hd
  intro s ch k sc hreal _ hstep _
  rw [init_m1_extra_q] at hstep
  cases ho : initRunFromM1Entry in_m1_sel has_L1 st1_is_2 qe qb s (d.get s) ch with
  | none => simp [ho] at hstep
  | some z =>
    simp only [ho, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨hk, hv⟩ := hstep
    subst k
    rw [← hv]
    exact pay_terminal_q hX hdef hcard hcontact
      (init_pre_from_m1_entry S hbase hset hpending hactive hfresh s (d.get s) ch z.1 z.2 hreal ho)

#print axioms init_m1_extra_q
#print axioms init_pre_from_m1_pay_terminal

#print axioms pay_terminal_q
#print axioms init_pre_from_frontier_pay_terminal

theorem first_upper_disjoint_no_flanks (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {F : RunFrontier M} (hp : F.pPrev = ivP C r 1) (hq : F.qPrev = ivQ C r 1)
    (ht : F.tPrev = none) (hs : F.sPrev = none) (hr : F.rCur = none) (hrn : F.rNext = none) :
    Disjoint (v10Upper C r 1) (runDeferred F) := by
  apply Finset.disjoint_left.mpr
  intro u hu hd
  rcases mem_deferred.mp hd with hp' | hq' | ht' | hs' | hr' | hrn'
  · exact upper_ne_p hS (by omega) hend (by omega) hu (hp'.trans hp)
  · exact upper_ne_q hS (by omega) hend (by omega) hu (hq'.trans hq)
  · rw [ht] at ht'; cases ht'
  · rw [hs] at hs'; cases hs'
  · rw [hr] at hr'; cases hr'
  · rw [hrn] at hrn'; cases hrn'

theorem first_singleRight_contacts (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (hst : v10ColState C r 1 = .st1R) {F : RunFrontier M} {base : Finset Plane}
    (hq : F.qPrev = ivQ C r 1)
    (hproc : ∀ x ∈ F.proc, x ∈ base ∨ x = ivP C r 1 ∨ x = ivQ C r 1 ∨ x = ivQ C r 0) :
    ∀ x ∈ F.proc, ∀ u ∈ v10Upper C r 1, dist x u = 1 →
      x = F.qPrev ∨ (x ∈ base ∧ u ∈ entryPending C r) ∨ u ∈ F.charged := by
  intro x hx u hu hd
  rcases hproc x hx with hb | hp | hq' | hq0
  · exact Or.inr (Or.inl ⟨hb, singleRight_upper_pending hS (by omega) hend hst hu⟩)
  · exact False.elim (upper_not_adj_interior_p hS (by omega) hend (by omega) (by omega) hu (hp ▸ hd))
  · exact Or.inl (hq'.trans hq.symm)
  · have he : u = mergedApex C r 1 := by
      simpa only [singleRight_upper_eq hst, Finset.mem_singleton] using hu
    rw [hq0, he] at hd
    exact False.elim ((q_far_merged hS (by omega : 0 + 1 ≤ 1) hend
      (merged_of_st1R (by omega) hst)).1 hd)

/-- Exact normalized first-and-last column from a standard entry. This replaces the
outgoing singleton by the external allowance of `.st1X`, including its prefix contacts. -/
theorem effectiveLast_init_std (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (hst : v10ColState C r 1 = .st1R) {F : Frontier M} {a b : Bool} {dp : DP13}
    (S : RunInitStep F a b false 0) (hp : S.p1 = ivP C r 1) (hq : S.q1 = ivQ C r 1)
    (hd : SoundDP13 F dp) (hset : entryPending C r ⊆ F.preSet)
    (hactive : ∀ u ∈ entryPending C r, dist F.pCur u ≠ 1)
    (hfresh : Disjoint (entryPending C r) S.nextFrontier.proc) :
    ∃ G : RunFrontier M, G.proc = S.nextFrontier.proc ∧
      G.charged = S.nextFrontier.charged ∪ v10Upper C r 1 ∧
      G.pPrev = ivP C r 1 ∧ G.qPrev = ivQ C r 1 ∧ G.rCur = none ∧
      PrefixPrepay.SoundDP10Pre G F.proc (entryPending C r)
        (initRunFromFrontier a b false (effectiveLast (effectiveFirst .st1R)).qExt dp) := by
  classical
  have hr : S.r1 = none := by
    cases he : S.r1 with
    | none => rfl
    | some u => have h := S.hr1_eq; simp [he] at h
  have hdef := first_upper_disjoint_no_flanks hS hend (F := S.nextFrontier) hp hq rfl rfl hr rfl
  have hX : v10Upper C r 1 ⊆ M.X := fun _ hu => apexUpper_mem_X hu
  have hP : entryPending C r ⊆ M.X := fun u hu =>
    let ⟨_, _, _, hU⟩ := entryPending_upper u hu
    apexUpper_mem_X hU
  have hcontact := first_singleRight_contacts hS hend hst hq (base := F.proc) (F := S.nextFrontier)
    (by intro x hx; rcases Finset.mem_insert.mp hx with he | hx
        · exact Or.inr (Or.inl (he.trans hp))
        · rcases Finset.mem_insert.mp hx with he | hx
          · exact Or.inr (Or.inr (Or.inl (he.trans hq)))
          · exact Or.inl hx)
  have hpay := init_pre_from_frontier_pay_terminal S hd (fun _ h => h) hset hP hactive hfresh
    hX hdef (by rw [singleRight_upper_eq hst]; simp) hcontact
  exact ⟨chargePrepaid S.nextFrontier _ hX hdef, rfl, rfl, hp, hq, hr, hpay⟩

/-- Exact normalized first-and-last column from an M1 entry, with the original
boundary-apex allowance and selected-boundary branch unchanged. -/
theorem effectiveLast_init_m1 (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (hst : v10ColState C r 1 = .st1R) {F : M1OutFrontier M} {selected : Bool} {qb : ℕ} {dp : DP14}
    (S : M1RunInitStep F selected false false 0 qb)
    (hp : S.p1 = ivP C r 1) (hq : S.q1 = ivQ C r 1) (hqb : S.qB = ivQ C r 0)
    (hd : SoundM1Out F dp) (hset : entryPending C r ⊆ F.preSet)
    (hactive : ∀ u ∈ entryPending C r, dist F.pCur u ≠ 1)
    (hfresh : Disjoint (entryPending C r) S.nextFrontier.proc) :
    ∃ G : RunFrontier M, G.proc = S.nextFrontier.proc ∧
      G.charged = S.nextFrontier.charged ∪ v10Upper C r 1 ∧
      G.pPrev = ivP C r 1 ∧ G.qPrev = ivQ C r 1 ∧ G.rCur = none ∧
      PrefixPrepay.SoundDP10Pre G F.proc (entryPending C r)
        (initRunFromM1 selected false false (effectiveLast (effectiveFirst .st1R)).qExt qb dp) := by
  classical
  have hr : S.r1 = none := by
    cases he : S.r1 with
    | none => rfl
    | some u => have h := S.hr1_eq; simp [he] at h
  have hdef := first_upper_disjoint_no_flanks hS hend (F := S.nextFrontier) hp hq rfl rfl hr rfl
  have hX : v10Upper C r 1 ⊆ M.X := fun _ hu => apexUpper_mem_X hu
  have hP : entryPending C r ⊆ M.X := fun u hu =>
    let ⟨_, _, _, hU⟩ := entryPending_upper u hu
    apexUpper_mem_X hU
  have hcontact := first_singleRight_contacts hS hend hst hq (base := F.proc) (F := S.nextFrontier)
    (by intro x hx; rcases Finset.mem_insert.mp hx with he | hx
        · exact Or.inr (Or.inl (he.trans hp))
        · rcases Finset.mem_insert.mp hx with he | hx
          · exact Or.inr (Or.inr (Or.inl (he.trans hq)))
          · rcases Finset.mem_insert.mp hx with he | hx
            · exact Or.inr (Or.inr (Or.inr (he.trans hqb)))
            · exact Or.inl hx)
  have hpay := init_pre_from_m1_pay_terminal S hd (fun _ h => h) hset hP hactive hfresh
    hX hdef (by rw [singleRight_upper_eq hst]; simp) hcontact
  exact ⟨chargePrepaid S.nextFrontier _ hX hdef, rfl, rfl, hp, hq, hr, hpay⟩

#print axioms first_upper_disjoint_no_flanks
#print axioms first_singleRight_contacts
#print axioms effectiveLast_init_std
#print axioms effectiveLast_init_m1

/-- Entry separation facts used uniformly by the physical induction. These are
properties of the incoming prefix and its actual first-column charged set. -/
structure RunEntrySeparation (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (anchor initialCharged : Finset Plane) : Prop where
  p : ∀ j, 2 ≤ j → j ≤ intLen C r →
    ivP C r j ∉ anchor ∧ ivP C r j ∉ initialCharged ∧
      ∀ x ∈ anchor, dist x (ivP C r j) ≠ 1
  q : ∀ j, 2 ≤ j → j < intLen C r →
    ivQ C r j ∉ anchor ∧ ivQ C r j ∉ initialCharged ∧
      ∀ x ∈ anchor, dist x (ivQ C r j) ≠ 1
  t : ∀ j, 1 ≤ j → j + 3 ≤ intLen C r → MergedAt C r j →
    mergedApex C r j ∉ anchor ∧ mergedApex C r j ∉ initialCharged ∧
      ∀ x ∈ anchor, dist x (mergedApex C r j) ≠ 1
  pending : ∀ u ∈ entryPending C r, u ∉ anchor ∧ u ∉ initialCharged

/-- Inductive geometric layout, charge origin, and payment history. No numeric
external-neighbor bound is included in this invariant. -/
structure RunReady (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (anchor initialCharged base : Finset Plane) (m : ℕ) (F : RunFrontier M) : Prop where
  hp : F.pPrev = ivP C r m
  hq : F.qPrev = ivQ C r m
  hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x
  hcharged : ∀ u ∈ F.charged, ChargedAt C r initialCharged F.proc m u
  hbase : base ⊆ F.proc
  hanchor : anchor ⊆ base
  ht : F.tPrev = if m = 1 ∨ v10ColState C r m = .st3 then none else columnMerged C r (m - 1)
  hs : F.sPrev = if m = 1 then none else columnRightOpen C r (m - 1)
  hr : F.rCur = if m = 1 then firstLeftSlot C r else columnLeftOpen C r (m - 1)
  hrn : F.rNext = if m = 1 then none else
    if (v10RouteAt C r (m - 1)).uR then v10LeftSlot C r (m + 1) else none
  hpaid : ∀ j, 1 ≤ j → j < m → MergedAt C r j → (v10RouteAt C r j).uR = false →
    mergedApex C r j ∈ base

theorem RunReady.provenance {anchor initialCharged base : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (hm : 1 ≤ m) : MergedProvenance C r m F := by
  intro u hu
  rw [H.ht] at hu
  split at hu
  · cases hu
  · obtain ⟨ht, he⟩ := columnMerged_some.mp hu
    exact ⟨by omega, ht, he⟩

theorem RunReady.previous_active {anchor initialCharged base : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (hm : 2 ≤ m)
    (ht : MergedAt C r (m - 1)) (hc : v10ColState C r m ≠ .st3) :
    F.tPrev = some (mergedApex C r (m - 1)) := by
  rw [H.ht]
  simp [show m ≠ 1 by omega, hc, columnMerged, ht]

theorem RunReady.previous_right (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) {u : Plane} (hu : F.sPrev = some u) :
    2 ≤ m ∧ v10RightSlot C r (m - 1) = some u ∧
      u ∈ v10Upper C r (m - 1) ∧ ¬ MergedAt C r (m - 1) := by
  rw [H.hs] at hu
  split at hu
  · cases hu
  · have hm2 : 2 ≤ m := by omega
    unfold columnRightOpen at hu
    split at hu
    · cases hu
    · exact ⟨hm2, hu, v10RightSlot_mem hS (by omega) (by omega) hu, by assumption⟩

theorem RunReady.current_left {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (hm : 1 ≤ m) {u : Plane} (hu : F.rCur = some u) : v10LeftSlot C r m = some u := by
  rw [H.hr] at hu
  split at hu
  · subst m
    cases hc : v10ColState C r 1 <;>
      simp_all [firstLeftSlot, v10LeftSlot, effectiveFirst, V10ColState.hasL]
  · unfold columnLeftOpen at hu
    split at hu
    · cases hu
    · simpa only [show m - 1 + 1 = m by omega] using hu

theorem RunReady.tracks_previous {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (hm : 2 ≤ m) (ht : MergedAt C r (m - 1)) :
    F.rNext = v10LeftSlot C r (m + 1) ∨ mergedApex C r (m - 1) ∈ base := by
  cases hu : (v10RouteAt C r (m - 1)).uR with
  | false => exact Or.inr (H.hpaid _ (by omega) (by omega) ht hu)
  | true => exact Or.inl (by rw [H.hrn]; simp [show m ≠ 1 by omega, hu])

theorem RunReady.future_p (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m j : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hmj : m < j) (hjD : j ≤ intLen C r) :
    ivP C r j ∉ F.proc ∧ ivP C r j ∉ F.charged := by
  have he := E.p j (by omega) hjD
  have hnp : ivP C r j ∉ F.proc := by
    intro hx
    by_cases hj : j = intLen C r
    · rcases H.hproc _ hx with ha | ⟨i, _, him, hp | hq⟩ | ⟨i, _, him, ht, hu⟩
      · exact he.1 ha
      · by_cases hi : i + 1 = j
        · have hd : dist (ivP C r i) (ivP C r j) = 1 := by
            rw [← hi]; simpa only [ivP, next_intVert] using C.edge_dist_one (intVert C r i)
          rw [hp, dist_self] at hd
          exact zero_ne_one hd
        · exact (interval_p_p_dist_gt_one C r (by omega : i + 2 ≤ j) hjD).2.2 hp.symm
      · by_cases hi : i + 1 = j
        · have hd := (ivQ_dists C r i).2
          rw [hi, hq, dist_self] at hd
          exact zero_ne_one hd
        · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : i + 2 ≤ j) hjD).2.2 hq.symm
      · exact (merged_far_p hS (by omega : i + 2 ≤ j) hjD ht).2 hu.symm
    · have hp := processedAt_p_fresh hS (m := j - 1) (by omega)
        (by simpa only [show j - 1 + 1 = j by omega] using he.1)
      apply hp
      simpa only [show j - 1 + 1 = j by omega] using
        processedAt_mono (by omega : m ≤ j - 1) (H.hproc _ hx)
  exact ⟨hnp, fun hc => chargedAt_not_p hS hjD (by omega) he.2.1 hnp (H.hcharged _ hc)⟩

theorem RunReady.future_q (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m j : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hmj : m < j) (hjD : j < intLen C r) :
    ivQ C r j ∉ F.proc ∧ ivQ C r j ∉ F.charged := by
  have he := E.q j (by omega) hjD
  have hnp : ivQ C r j ∉ F.proc := by
    intro hx
    have hp := processedAt_q_fresh_endpoint hS (m := j - 1) (by omega)
      (by simpa only [show j - 1 + 1 = j by omega] using he.1)
    apply hp
    simpa only [show j - 1 + 1 = j by omega] using
      processedAt_mono (by omega : m ≤ j - 1) (H.hproc _ hx)
  exact ⟨hnp, fun hc => chargedAt_not_q hS hjD (by omega) he.2.1 hnp (H.hcharged _ hc)⟩

theorem RunReady.future_t (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m j : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hmj : m ≤ j) (hjD : j + 3 ≤ intLen C r) (ht : MergedAt C r j) :
    mergedApex C r j ∉ F.proc ∧ mergedApex C r j ∉ F.charged := by
  have he := E.t j (by omega) hjD ht
  have hnp : mergedApex C r j ∉ F.proc := fun hx =>
    processedAt_t_fresh hS (by omega) ht he.1 (processedAt_mono hmj (H.hproc _ hx))
  exact ⟨hnp, fun hc => chargedAt_not_merged hS hmj hjD ht he.2.1 hnp (H.hcharged _ hc)⟩

theorem RunReady.future_slots (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m j : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hmj : m < j) (hjD : j + 2 ≤ intLen C r) :
    Disjoint F.charged (v10SlotSet C r j) := by
  apply charged_future_slots hS hmj hjD H.hproc H.hcharged
  · exact fun u hu => (E.pending u (later_slot_pending hS (by omega) hjD hu)).1
  · exact Finset.disjoint_left.mpr fun u hc hu =>
      (E.pending u (later_slot_pending hS (by omega) hjD hu)).2 hc

theorem RunReady.star_previous_slot (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hs : (v10RouteAt C r m).uS = true) :
    F.sPrev = some (v10RightPoint C r (m - 1)) := by
  obtain ⟨_, hcur, _, hprev, _⟩ := v10RouteAt_right_star hs
  have hm2 : 2 ≤ m := by
    by_contra hn
    have he : m = 1 := by omega
    have hc0 := (v10ColState_st2_iff _).mp hprev
    have hc1 := ((v10ColState_st1R_iff _).mp hcur).1
    simp only [v10Upper, he, Nat.sub_self, Nat.zero_sub] at hc0 hc1
    omega
  have hn := singleRight_not_incoming hS hm2 (by omega) hcur
  rw [H.hs]
  simp [show m ≠ 1 by omega, columnRightOpen, hn, v10RightSlot, hprev, V10ColState.hasR]

/-- The physical non-lookahead column is constructed from readiness and entry
separation. Its exact cost is the frozen route's cost, possibly expressed through
an old-flank contact discount; no external-neighbor oracle is a premise. -/
theorem RunReady.colStep_noLookahead (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3)
    (hnoR : (v10RouteAt C r m).uR = false) :
    ∃ us : Bool, ∃ te : ℕ,
      ((us = (v10RouteAt C r m).uS ∧ te = (v10RouteAt C r m).budget.value) ∨
        ((v10RouteAt C r m).uS = false ∧ us = true ∧ te + 1 = (v10RouteAt C r m).budget.value)) ∧
      ∃ S : AnchoredPrepay.ColStep anchor (entryPending C r) F base (pendingFrom C r m)
        (v10ColState C r m).is3 F.tPrev.isSome (columnMerged C r m).isSome us false
        F.sPrev.isSome (columnRightOpen C r m).isSome F.rCur.isSome (columnLeftOpen C r m).isSome
        ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) te (v10ColState C r (m + 1)).qExt,
        S.pK = ivP C r (m + 1) ∧ S.qK = ivQ C r (m + 1) ∧ S.tCur = columnMerged C r m ∧
        S.sNext = columnRightOpen C r m ∧ S.rCurNext = columnLeftOpen C r m ∧ S.rNextNext = none ∧
        (∀ t, S.tCur = some t →
          (unitNbs M.X t ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪
            pendingFrom C r (m + 1))).card ≤ te) := by
  classical
  let ch := F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) none
  have hslots := H.future_slots hS E hm (by omega : m < m + 1) hend
  have hq1 := (H.future_q hS E hm (by omega : m < m + 1) (by omega)).2
  have hchoice : ∃ us : Bool, ∃ te : ℕ,
      (MergedAt C r m → us = false → ∀ u, F.sPrev = some u → dist (mergedApex C r m) u ≠ 1) ∧
      (MergedAt C r m → (unitNbs M.X (mergedApex C r m) ∩ (ch ∪ pendingFrom C r (m + 1))).card ≤ te) ∧
      ((us = (v10RouteAt C r m).uS ∧ te = (v10RouteAt C r m).budget.value) ∨
        ((v10RouteAt C r m).uS = false ∧ us = true ∧ te + 1 = (v10RouteAt C r m).budget.value)) := by
    by_cases ht : MergedAt C r m
    · have hcur := merged_current_slots_accounted hS hm hend ht H.hr H.previous_active
      obtain ⟨us, te, hnoS, hbound, hroute⟩ := physical_noLookahead_budget hS hm hend hreal ht
        (ch := ch) Finset.sdiff_subset
        (fun u hu => let h := H.previous_right hS hm (by omega) hu; ⟨h.1, h.2.2⟩)
        (fun u hu hc => (hcur u hu).resolve_left (fun hn => hn (Finset.mem_sdiff.mp hc).1))
        (fun u hu hc => False.elim (Finset.disjoint_left.mp hslots (Finset.mem_sdiff.mp hc).1 hu))
        (fun hc => F.hq_not_ch (H.hq ▸ (Finset.mem_sdiff.mp hc).1))
        (fun hc => hq1 (Finset.mem_sdiff.mp hc).1)
        (fun hs hc => (F.hs_sub _ (H.star_previous_slot hS hm hend hs)).2.2 (Finset.mem_sdiff.mp hc).1) hnoR
      exact ⟨us, te, fun _ => hnoS, fun _ => hbound, hroute⟩
    · refine ⟨false, 0, fun h => False.elim (ht h), fun h => False.elim (ht h), Or.inl ?_⟩
      simp [v10RouteAt, ht, FrozenBudget.value]
  obtain ⟨us, te, hnoS, hbound, hroute⟩ := hchoice
  have hp0 := E.p (m + 1) (by omega) (by omega)
  have hq0 := E.q (m + 1) (by omega) (by omega)
  have hpCh := (H.future_p hS E hm (by omega : m < m + 1) (by omega)).2
  have hp2Ch := (H.future_p hS E hm (by omega : m < m + 2) (by omega)).2
  have hq2Ch := (H.future_q hS E hm (by omega : m < m + 2) (by omega)).2
  let S := geometricColStep hS hm hend H.hproc (H.hanchor.trans H.hbase)
    (fun u hu => (E.pending u hu).1) H.hp H.hq (H.provenance hm) H.previous_active
    (fun u hu => let h := H.previous_right hS hm (by omega) hu; ⟨h.1, h.2.1⟩)
    (fun u hu => H.current_left hm hu) H.tracks_previous
    (fun x hx => ⟨hp0.2.2 x hx, fun he => hp0.1 (he ▸ hx)⟩)
    (fun x hx => ⟨hq0.2.2 x hx, fun he => hq0.1 (he ▸ hx)⟩)
    (fun ht x hx => ⟨(E.t m hm hend ht).2.2 x hx, fun he => (E.t m hm hend ht).1 (he ▸ hx)⟩)
    hpCh hq1 hp2Ch hq2Ch (fun ht => (H.future_t hS E hm le_rfl hend ht).2) hslots
    none (fun u hu => by cases hu) us ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) te
    (fun hus u hu ht => hnoS ht hus u hu)
    (fun ht => (Finset.card_le_card (Finset.inter_subset_inter_left
      (Finset.subset_union_left : ch ⊆ ch ∪ pendingFrom C r (m + 1)))).trans (hbound ht))
  refine ⟨us, te, hroute, S, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro t htc
  change columnMerged C r m = some t at htc
  obtain ⟨ht, rfl⟩ := columnMerged_some.mp htc
  exact hbound ht

theorem RunReady.colStep_lookahead (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hend : m + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3)
    (hstar : (v10RouteAt C r m).uR = true) :
    ∃ us : Bool, ∃ te : ℕ,
      ((us = (v10RouteAt C r m).uS ∧ te = (v10RouteAt C r m).budget.value) ∨
        ((v10RouteAt C r m).uS = false ∧ us = true ∧ te + 1 = (v10RouteAt C r m).budget.value)) ∧
      ∃ S : AnchoredPrepay.ColStep anchor (entryPending C r) F base (pendingFrom C r m)
        (v10ColState C r m).is3 F.tPrev.isSome (columnMerged C r m).isSome us
        (v10LeftSlot C r (m + 2)).isSome F.sPrev.isSome (columnRightOpen C r m).isSome
        F.rCur.isSome (columnLeftOpen C r m).isSome
        ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) te (v10ColState C r (m + 1)).qExt,
        S.pK = ivP C r (m + 1) ∧ S.qK = ivQ C r (m + 1) ∧ S.tCur = columnMerged C r m ∧
        S.sNext = columnRightOpen C r m ∧ S.rCurNext = columnLeftOpen C r m ∧
        S.rNextNext = v10LeftSlot C r (m + 2) := by
  classical
  obtain ⟨hmerged, hcur, hnext, hmulti, _⟩ := v10RouteAt_left_star hstar
  have hnoS : (v10RouteAt C r m).uS = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    have hc := (v10RouteAt_right_star hs).2.1
    rw [hcur] at hc
    cases hc
  have hlook : v10LeftSlot C r (m + 2) = some (v10LeftPoint C r (m + 2)) := by
    have hh : (v10ColState C r (m + 2)).hasL = true := by
      cases hc : v10ColState C r (m + 2) <;> simp_all [frozenMulti, V10ColState.hasL]
    simp [v10LeftSlot, hh]
  let look := v10LeftSlot C r (m + 2)
  let ch := F.charged \ colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) look
  have hslots := H.future_slots hS E hm (by omega : m < m + 1) (by omega)
  have hcurSlots := merged_current_slots_accounted hS hm (by omega) hmerged H.hr H.previous_active
  have hL : ∀ u ∈ v10SlotSet C r m, u ∈ ch → dist (mergedApex C r m) u ≠ 1 :=
    fun u hu hc => (hcurSlots u hu).resolve_left (fun hn => hn (Finset.mem_sdiff.mp hc).1)
  have hR : ∀ u ∈ v10SlotSet C r (m + 1), u ∈ ch → dist (mergedApex C r m) u ≠ 1 :=
    fun u hu hc => False.elim (Finset.disjoint_left.mp hslots (Finset.mem_sdiff.mp hc).1 hu)
  have hqL : ivQ C r m ∉ ch := fun hc => F.hq_not_ch (H.hq ▸ (Finset.mem_sdiff.mp hc).1)
  have hqR : ivQ C r (m + 1) ∉ ch := fun hc =>
    (H.future_q hS E hm (by omega : m < m + 1) (by omega)).2 (Finset.mem_sdiff.mp hc).1
  have hRfresh : (v10RouteAt C r m).uR = true → v10LeftPoint C r (m + 2) ∉ ch := by
    intro _ hc
    apply (Finset.mem_sdiff.mp hc).2
    simp only [colFlanks, mem_insOpt]
    exact Or.inr (Or.inr (Or.inl hlook))
  have hchoice : ∃ us : Bool, ∃ te : ℕ,
      (us = false → ∀ u, F.sPrev = some u → dist (mergedApex C r m) u ≠ 1) ∧
      (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ te ∧
      ((us = (v10RouteAt C r m).uS ∧ te = (v10RouteAt C r m).budget.value) ∨
        ((v10RouteAt C r m).uS = false ∧ us = true ∧ te + 1 = (v10RouteAt C r m).budget.value)) := by
    by_cases hc : ∃ u, F.sPrev = some u ∧ dist (mergedApex C r m) u = 1
    · obtain ⟨u, hu, hd⟩ := hc
      have hh := H.previous_right hS hm (by omega) hu
      have hb := old_flank_lookahead_discount hS hh.1 hend hreal hmerged hh.2.2.2 hh.2.2.1
        (fun hc => (F.hs_sub u hu).2.2 (Finset.mem_sdiff.mp hc).1) hd hL hR hqL hqR hnoS hRfresh
      have hbudget : (v10RouteAt C r m).budget.value = 2 := by
        rw [v10RouteAt_star_budget m (Or.inr hstar)]
        rfl
      exact ⟨true, _, by simp, hb, Or.inr ⟨hnoS, rfl, by omega⟩⟩
    · exact ⟨false, _, fun _ u hu hd => hc ⟨u, hu, hd⟩,
        v10RouteAt_contact_budget hS hm hend hreal hmerged hL hR hqL hqR
          (fun hs => by rw [hnoS] at hs; cases hs) hRfresh, Or.inl ⟨hnoS.symm, rfl⟩⟩
  obtain ⟨us, te, hno, hbound, hroute⟩ := hchoice
  have hp0 := E.p (m + 1) (by omega) (by omega)
  have hq0 := E.q (m + 1) (by omega) (by omega)
  let S := geometricColStep hS hm (by omega) H.hproc (H.hanchor.trans H.hbase)
    (fun u hu => (E.pending u hu).1) H.hp H.hq (H.provenance hm) H.previous_active
    (fun u hu => let h := H.previous_right hS hm (by omega) hu; ⟨h.1, h.2.1⟩)
    (fun u hu => H.current_left hm hu) H.tracks_previous
    (fun x hx => ⟨hp0.2.2 x hx, fun he => hp0.1 (he ▸ hx)⟩)
    (fun x hx => ⟨hq0.2.2 x hx, fun he => hq0.1 (he ▸ hx)⟩)
    (fun ht x hx => ⟨(E.t m hm (by omega) ht).2.2 x hx, fun he => (E.t m hm (by omega) ht).1 (he ▸ hx)⟩)
    (H.future_p hS E hm (by omega : m < m + 1) (by omega)).2
    (H.future_q hS E hm (by omega : m < m + 1) (by omega)).2
    (H.future_p hS E hm (by omega : m < m + 2) (by omega)).2
    (H.future_q hS E hm (by omega : m < m + 2) (by omega)).2
    (fun ht => (H.future_t hS E hm le_rfl (by omega) ht).2) hslots
    look (fun _ hu => ⟨hend, hu, v10RouteAt_left_star_next_unmerged hS hm hend hstar⟩)
    us ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) te
    (fun hus u hu _ => hno hus u hu) (fun _ => hbound)
  exact ⟨us, te, hroute, S, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms RunReady.colStep_lookahead

theorem RunReady.initial {anchor : Finset Plane} {F : RunFrontier M}
    (hproc : F.proc = insert (ivP C r 1) (insert (ivQ C r 1) anchor))
    (hp : F.pPrev = ivP C r 1) (hq : F.qPrev = ivQ C r 1)
    (ht : F.tPrev = none) (hs : F.sPrev = none) (hr : F.rCur = firstLeftSlot C r)
    (hrn : F.rNext = none) : RunReady C r anchor F.charged anchor 1 F := by
  refine ⟨hp, hq, ?_, fun _ hu => Or.inl hu, ?_, fun _ hu => hu,
    by simpa using ht, by simpa using hs, by simpa using hr, by simpa using hrn, ?_⟩
  · intro x hx
    rw [hproc] at hx
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inr (Or.inl ⟨1, le_rfl, le_rfl, Or.inl he⟩)
    · rcases Finset.mem_insert.mp hx with he | hx
      · exact Or.inr (Or.inl ⟨1, le_rfl, le_rfl, Or.inr he⟩)
      · exact Or.inl hx
  · intro u hu
    rw [hproc]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  · intro j hj hjm
    omega

/-- Physical layout and charge-origin invariants advance together after a
non-lookahead step. The new merged apex enters the paid prefix. -/
theorem RunReady.advance_noLookahead (hS : CleanStrip C r)
    {anchor initialCharged base : Finset Plane} {m : ℕ} {F G : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hnoR : (v10RouteAt C r m).uR = false)
    (hp : G.pPrev = ivP C r (m + 1)) (hq : G.qPrev = ivQ C r (m + 1))
    (hproc : G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m))
    (ht : G.tPrev = if ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) then none else columnMerged C r m)
    (hs : G.sPrev = columnRightOpen C r m) (hr : G.rCur = columnLeftOpen C r m)
    (hrn : G.rNext = none)
    (hch : G.charged ⊆ colNextCharged F (columnMerged C r m) ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome)) :
    RunReady C r anchor initialCharged (insOpt (columnMerged C r m) base) (m + 1) G := by
  have hsub : F.proc ⊆ G.proc := by
    intro u hu
    rw [hproc]
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    exact Or.inr (Or.inr (Or.inr hu))
  have htmem : ∀ u, columnMerged C r m = some u → u ∈ G.proc := by
    intro u hu
    rw [hproc]
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    exact Or.inr (Or.inr (Or.inl hu))
  refine { hp := hp, hq := hq, hproc := ?_, hcharged := ?_, hbase := ?_, hanchor := ?_
           ht := ?_, hs := ?_, hr := ?_, hrn := ?_, hpaid := ?_ }
  · intro x hx
    rw [hproc] at hx
    simp only [colNextProc, Finset.mem_insert, mem_insOpt] at hx
    rcases hx with hp | hq | ht | hx
    · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inl hp⟩)
    · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inr hq⟩)
    · obtain ⟨hmerged, he⟩ := columnMerged_some.mp ht
      exact Or.inr (Or.inr ⟨m, hm, by omega, hmerged, he⟩)
    · exact processedAt_mono (by omega) (H.hproc x hx)
  · apply chargedAt_step H.hcharged hsub htmem ?_ hch
    intro u hu
    rcases hu with hu | hu
    · have hh := H.previous_right hS hm (by omega) hu
      exact ⟨m - 1, by omega, by omega, hh.2.2.1⟩
    · exact ⟨m, hm, le_rfl, v10LeftSlot_mem hS hm (by omega) (H.current_left hm hu)⟩
  · intro u hu
    exact (mem_insOpt.mp hu).elim (htmem u) (fun h => hsub (H.hbase h))
  · exact fun u hu => mem_insOpt.mpr (Or.inr (H.hanchor hu))
  · rw [ht]
    simp only [show m + 1 ≠ 1 by omega, false_or, Nat.add_sub_cancel]
    cases v10ColState C r (m + 1) <;> cases columnMerged C r m <;> rfl
  · simpa only [show m + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel] using hs
  · simpa only [show m + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel] using hr
  · simpa only [show m + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel, hnoR,
      Bool.false_eq_true] using hrn
  · intro j hj hjm hjt hjr
    by_cases he : j = m
    · subst j
      exact mem_insOpt.mpr (Or.inl (columnMerged_some.mpr ⟨hjt, rfl⟩))
    · exact mem_insOpt.mpr (Or.inr (H.hpaid j hj (by omega) hjt hjr))

/-- A lookahead step retains its paid prefix and exports the exact future left slot. -/
theorem RunReady.advance_lookahead (hS : CleanStrip C r)
    {anchor initialCharged base : Finset Plane} {m : ℕ} {F G : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hstar : (v10RouteAt C r m).uR = true)
    (hp : G.pPrev = ivP C r (m + 1)) (hq : G.qPrev = ivQ C r (m + 1))
    (hproc : G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m))
    (ht : G.tPrev = if ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) then none else columnMerged C r m)
    (hs : G.sPrev = columnRightOpen C r m) (hr : G.rCur = columnLeftOpen C r m)
    (hrn : G.rNext = v10LeftSlot C r (m + 2))
    (hch : G.charged ⊆ colNextCharged F (columnMerged C r m) ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome)) :
    RunReady C r anchor initialCharged base (m + 1) G := by
  have hsub : F.proc ⊆ G.proc := by
    intro u hu
    rw [hproc]
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    exact Or.inr (Or.inr (Or.inr hu))
  have htmem : ∀ u, columnMerged C r m = some u → u ∈ G.proc := by
    intro u hu
    rw [hproc]
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    exact Or.inr (Or.inr (Or.inl hu))
  refine { hp := hp, hq := hq, hproc := ?_, hcharged := ?_, hbase := ?_, hanchor := ?_
           ht := ?_, hs := ?_, hr := ?_, hrn := ?_, hpaid := ?_ }
  · intro x hx
    rw [hproc] at hx
    simp only [colNextProc, Finset.mem_insert, mem_insOpt] at hx
    rcases hx with hp | hq | ht | hx
    · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inl hp⟩)
    · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inr hq⟩)
    · obtain ⟨hmerged, he⟩ := columnMerged_some.mp ht
      exact Or.inr (Or.inr ⟨m, hm, by omega, hmerged, he⟩)
    · exact processedAt_mono (by omega) (H.hproc x hx)
  · apply chargedAt_step H.hcharged hsub htmem ?_ hch
    intro u hu
    rcases hu with hu | hu
    · have hh := H.previous_right hS hm (by omega) hu
      exact ⟨m - 1, by omega, by omega, hh.2.2.1⟩
    · exact ⟨m, hm, le_rfl, v10LeftSlot_mem hS hm (by omega) (H.current_left hm hu)⟩
  · exact H.hbase.trans hsub
  · exact H.hanchor
  · rw [ht]
    simp only [show m + 1 ≠ 1 by omega, false_or, Nat.add_sub_cancel]
    cases v10ColState C r (m + 1) <;> cases columnMerged C r m <;> rfl
  · simpa only [show m + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel] using hs
  · simpa only [show m + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel] using hr
  · simpa only [show m + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel, hstar,
      ite_true, show m + 1 + 1 = m + 2 by omega] using hrn
  · intro j hj hjm hjt hjr
    by_cases he : j = m
    · subst j
      rw [hstar] at hjr
      cases hjr
    · exact H.hpaid j hj (by omega) hjt hjr

/-- Physical parameters with the exact geometric route cost. Frontier slot flags
are fixed by `RunReady`; remembered-merge flags are restored by score transport. -/
noncomputable def readyParams (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (F : RunFrontier M) : RunColParams :=
  ⟨(v10ColState C r m).is3, F.tPrev.isSome, (columnMerged C r m).isSome,
    (v10RouteAt C r m).uS, (v10RouteAt C r m).uR, F.sPrev.isSome,
    (columnRightOpen C r m).isSome, F.rCur.isSome, (columnLeftOpen C r m).isSome,
    (v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome,
    (v10RouteAt C r m).budget.value, (v10ColState C r (m + 1)).qExt⟩

/-- An exact non-lookahead step preserves the complete physical readiness invariant
and transports every input DP to one fixed geometric successor frontier. -/
theorem RunReady.step_noLookahead (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3)
    (hnoR : (v10RouteAt C r m).uR = false) :
    ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged (insOpt (columnMerged C r m) base) (m + 1) G ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r m) base)
          (pendingFrom C r (m + 1)) (stepColP (readyParams C r m F) dp)) := by
  classical
  obtain ⟨us, te, hroute, S, hp, hq, ht, hs, hr, hrn, hTE⟩ := H.colStep_noLookahead hS E hm hend hreal hnoR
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
    intro u hu
    rw [hs] at hu
    unfold columnRightOpen at hu
    split at hu
    · cases hu
    · exact v10RightSlot_mem hS hm (by omega) hu
  have hNewR : ∀ u, S.rCurNext = some u → u ∈ v10Upper C r (m + 1) := by
    intro u hu
    rw [hr] at hu
    unfold columnLeftOpen at hu
    split at hu
    · cases hu
    · exact v10LeftSlot_mem hS (by omega) hend hu
  obtain ⟨G, hgp, hpp, hqq, htt, hss, hrr, hrnn, hgc, _, _, _, hsound, _⟩ :=
    AnchoredPrepay.geometric_prepaid_step hS hm hend (p := p) S hp hq
      (fun t htc => columnMerged_some.mp (ht.symm.trans htc)) H.hproc
      (fun u hu => (E.pending u hu).1) hOldSlots hNewS hNewR hrn hTE H.hanchor H.hbase
  have hnext : RunReady C r anchor initialCharged (insOpt (columnMerged C r m) base) (m + 1) G := by
    apply H.advance_noLookahead hS hm hend hnoR (hpp.trans hp) (hqq.trans hq)
      (by simpa only [hp, hq, ht] using hgp)
      (by simpa only [ht] using htt) (hss.trans hs) (hrr.trans hr) hrnn
    intro u hu
    have hh := (Finset.mem_sdiff.mp (hgc hu)).1
    simpa only [ht] using hh
  refine ⟨G, hnext, ?_⟩
  have hsound : ∀ dp,
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (insOpt (columnMerged C r m) base)
        (pendingFrom C r (m + 1)) (stepColP p dp) := by simpa only [ht] using hsound
  rcases hroute with ⟨hus, hte⟩ | ⟨_, hus, hte⟩
  · simpa only [stepColP, p, readyParams, hus, hte, hnoR] using hsound
  · apply AnchoredPrepay.discounted_step_transport (readyParams C r m F) te hte.symm
    simpa only [stepColP, p, readyParams, hus, hnoR] using hsound

/-- The left-star step preserves readiness and the incoming-prefix payments while
shrinking the pending region; its lookahead slot handles the retained contact. -/
theorem RunReady.step_lookahead (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hend : m + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3)
    (hstar : (v10RouteAt C r m).uR = true) :
    ∃ G : RunFrontier M, RunReady C r anchor initialCharged base (m + 1) G ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base
          (pendingFrom C r (m + 1)) (stepColP (readyParams C r m F) dp)) := by
  classical
  obtain ⟨us, te, hroute, S, hp, hq, ht, hs, hr, hrn⟩ := H.colStep_lookahead hS E hm hend hreal hstar
  let p : RunColParams :=
    ⟨(v10ColState C r m).is3, F.tPrev.isSome, (columnMerged C r m).isSome, us,
      (v10LeftSlot C r (m + 2)).isSome, F.sPrev.isSome, (columnRightOpen C r m).isSome,
      F.rCur.isSome, (columnLeftOpen C r m).isSome,
      (v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome, te, (v10ColState C r (m + 1)).qExt⟩
  have hlook : (v10LeftSlot C r (m + 2)).isSome = true := by
    rw [v10LeftSlot_isSome]
    have hh := (v10RouteAt_left_star hstar).2.2.2.1
    cases hc : v10ColState C r (m + 2) <;> simp_all [frozenMulti, V10ColState.hasL]
  have hnext : RunReady C r anchor initialCharged base (m + 1) S.nextFrontier := by
    apply H.advance_lookahead hS hm (by omega) hstar hp hq
      (by change colNextProc F S.pK S.qK S.tCur = _; rw [hp, hq, ht])
      (by change (if p.closeTNow then none else S.tCur) = _; rw [ht]) hs hr hrn
    intro u hu
    have hh := (Finset.mem_sdiff.mp hu).1
    simpa only [ht] using hh
  have hsound : ∀ dp,
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) S.nextFrontier base
        (pendingFrom C r (m + 1)) (stepColP p dp) := by
    intro dp hd kv hkv hgt
    exact AnchoredPrepay.RealizesPre.shrink (pendingFrom_antitone (by omega : m ≤ m + 1))
      ((AnchoredPrepay.SoundDP10Pre.stepCol S H.hbase (H.hanchor.trans H.hbase) hd) kv hkv hgt)
  refine ⟨S.nextFrontier, hnext, ?_⟩
  rcases hroute with ⟨hus, hte⟩ | ⟨_, hus, hte⟩
  · simpa only [stepColP, p, readyParams, hus, hte, hstar, hlook] using hsound
  · apply AnchoredPrepay.discounted_step_transport (readyParams C r m F) te hte.symm
    simpa only [stepColP, p, readyParams, hus, hstar, hlook] using hsound

/-- The dynamic paid prefix grows precisely on steps without a retained lookahead. -/
noncomputable def nextPaidBase (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (base : Finset Plane) : Finset Plane :=
  if (v10RouteAt C r m).uR then base else insOpt (columnMerged C r m) base

/-- Every interior geometric column has a fixed sound successor; no column-step
certificate is required from the caller. -/
theorem RunReady.step (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {m : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hm : 1 ≤ m)
    (hend : m + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3) :
    ∃ G : RunFrontier M, RunReady C r anchor initialCharged (nextPaidBase C r m base) (m + 1) G ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (nextPaidBase C r m base)
          (pendingFrom C r (m + 1)) (stepColP (readyParams C r m F) dp)) := by
  cases hr : (v10RouteAt C r m).uR with
  | false => simpa only [nextPaidBase, hr, Bool.false_eq_true, ite_false] using
      H.step_noLookahead hS E hm (by omega) hreal hr
  | true => simpa only [nextPaidBase, hr, ite_true] using H.step_lookahead hS E hm hend hreal hr

theorem columnMerged_isSome (m : ℕ) :
    (columnMerged C r m).isSome = (v10RouteAt C r m).budget.exists := by
  classical
  apply Bool.eq_iff_iff.mpr
  simpa only [columnMerged, Option.isSome_ite] using (v10RouteAt_exists_iff (C := C) (r := r) m).symm

theorem columnRightOpen_isSome (m : ℕ) :
    (columnRightOpen C r m).isSome = (v10ColState C r m).sOp (columnMerged C r m).isSome := by
  classical
  by_cases ht : MergedAt C r m <;>
    simp [columnRightOpen, columnMerged, ht, V10ColState.sOp, v10RightSlot_isSome]

theorem columnLeftOpen_isSome (m : ℕ) :
    (columnLeftOpen C r m).isSome = (v10ColState C r (m + 1)).rOp (columnMerged C r m).isSome := by
  classical
  by_cases ht : MergedAt C r m <;>
    simp [columnLeftOpen, columnMerged, ht, V10ColState.rOp, v10LeftSlot_isSome]

theorem v10RouteAt_close (m : ℕ) : (v10RouteAt C r m).closeNow =
    ((v10ColState C r (m + 1)).is3 && (columnMerged C r m).isSome) := by
  classical
  unfold v10RouteAt columnMerged
  split_ifs <;> simp_all [V10ColState.is3]

theorem effectiveFirst_is3 (c : V10ColState) : (effectiveFirst c).is3 = c.is3 := by cases c <;> rfl

theorem effectiveFirst_hasR (c : V10ColState) : (effectiveFirst c).hasR = c.hasR := by cases c <;> rfl

theorem effectiveRaw_prev (n : ℕ) : (v10EffectiveRawState C r n).prev =
    if n = 0 then effectiveFirst (v10ColState C r (n + 1)) else v10ColState C r (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> simp [v10EffectiveRawState, effectivePrefix, v10RawState_prev]

theorem effectiveRaw_prevPrev (n : ℕ) : (v10EffectiveRawState C r (n + 1)).prevPrev =
    if n = 0 then effectiveFirst (v10ColState C r (n + 1)) else v10ColState C r (n + 1) := by
  cases n <;> simp [v10EffectiveRawState, effectivePrefix, v10RawState_prevPrev]

theorem effectiveRaw_merged (hS : CleanStrip C r) {n : ℕ} (hend : n + 4 ≤ intLen C r) :
    (v10EffectiveRawState C r (n + 1)).merged = (columnMerged C r (n + 1)).isSome := by
  have hb := congrArg V10Route.budget (v10RawBranch_spec hS hend).2
  have hm : (v10RawState C r (n + 1)).merged = (v10RawBranch C r n).budget.exists := rfl
  have he : (v10EffectiveRawState C r (n + 1)).merged = (v10RawState C r (n + 1)).merged := by
    cases n <;> rfl
  rw [he, hm, columnMerged_isSome]
  exact congrArg FrozenBudget.exists hb

/-- All active slot flags agree with the frozen physical parameters, including
first-column normalization and the merged apex closed by a triple-upper column. -/
theorem RunReady.params_eq (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {n : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base (n + 1) F)
    (hend : n + 4 ≤ intLen C r) : readyParams C r (n + 1) F =
      (v10RawBranch C r n).physicalParams (v10EffectiveRawState C r n) (v10ColState C r (n + 2)) := by
  have hb := (v10RawBranch_spec hS hend).2
  have hb0 := congrArg V10Route.budget hb
  have hb1 := congrArg V10Route.uS hb
  have hb2 := congrArg V10Route.uR hb
  have hb3 := congrArg V10Route.closeNow hb
  change (v10RawBranch C r n).budget = _ at hb0
  change (v10RawBranch C r n).uS = _ at hb1
  change (v10RawBranch C r n).uR = _ at hb2
  change (v10RawBranch C r n).closeNow = _ at hb3
  rw [v10RouteAt_close] at hb3
  have hp : (v10EffectiveRawState C r n).prev.is3 = (v10ColState C r (n + 1)).is3 := by
    rw [effectiveRaw_prev]; split <;> simp only [effectiveFirst_is3]
  have hsr : (v10EffectiveRawState C r n).prev.hasR = (v10ColState C r (n + 1)).hasR := by
    rw [effectiveRaw_prev]; split <;> simp only [effectiveFirst_hasR]
  have ht : F.tPrev.isSome = (v10EffectiveRawState C r n).deferred := by
    rw [H.ht]
    cases n with
    | zero => rfl
    | succ n =>
      rw [FrozenState.deferred, effectiveRaw_merged hS (n := n) (by omega)]
      simp only [show n + 1 + 1 ≠ 1 by omega, false_or, Nat.add_sub_cancel, hp]
      cases hc : v10ColState C r (n + 1 + 1) <;> cases columnMerged C r (n + 1) <;> rfl
  have hs : F.sPrev.isSome = (v10EffectiveRawState C r n).prevPrev.sOp (v10EffectiveRawState C r n).merged := by
    rw [H.hs]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [show n + 1 + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel,
        columnRightOpen_isSome, effectiveRaw_merged hS (n := n) (by omega), effectiveRaw_prevPrev]
      split <;> simp only [V10ColState.sOp, effectiveFirst_hasR]
  have hr : F.rCur.isSome = (v10EffectiveRawState C r n).prev.rOp (v10EffectiveRawState C r n).merged := by
    rw [H.hr]
    cases n with
    | zero => simpa only [v10EffectiveRawState, effectivePrefix, v10RawState, frozenInit,
        V10ColState.rOp, Bool.not_false, Bool.and_true, ite_true] using firstLeftSlot_isSome (C := C) (r := r)
    | succ n =>
      simp only [show n + 1 + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel,
        columnLeftOpen_isSome, effectiveRaw_merged hS (n := n) (by omega), effectiveRaw_prev,
        show n + 1 ≠ 0 by omega, ite_false]
  simp only [readyParams, FrozenBranch.physicalParams, FrozenBranch.params,
    hb0, hb1, hb2, hb3, ht, hs, hr, hp, columnRightOpen_isSome, columnLeftOpen_isSome,
    columnMerged_isSome, V10ColState.sOp, hsr, Nat.add_assoc]

#print axioms RunReady.step
#print axioms RunReady.params_eq
#print axioms columnMerged_isSome
#print axioms v10RouteAt_close

/-- Restore the raw remembered-merge flag without changing any physical frontier. -/
theorem AnchoredPrepay.physical_step_transport {F G : RunFrontier M}
    {anchorBase anchorPending base pending nextBase nextPending : Finset Plane}
    (s : FrozenState) (c : V10ColState) (b : FrozenBranch)
    (hsound : ∀ d, AnchoredPrepay.SoundDP10Pre anchorBase anchorPending F base pending d →
      AnchoredPrepay.SoundDP10Pre anchorBase anchorPending G nextBase nextPending
        (stepColP (b.physicalParams s c) d)) :
    ∀ d, AnchoredPrepay.SoundDP10Pre anchorBase anchorPending F base pending d →
      AnchoredPrepay.SoundDP10Pre anchorBase anchorPending G nextBase nextPending
        (stepColP (b.params s c) d) := by
  cases hc : s.prev.is3 with
  | false => simpa only [FrozenBranch.physicalParams, FrozenState.deferred, hc,
      Bool.not_false, Bool.and_true, FrozenBranch.params] using hsound
  | true =>
    apply AnchoredPrepay.remembered_step_transport (b.params s c)
    simpa only [FrozenBranch.physicalParams, FrozenState.deferred, hc,
      Bool.not_true, Bool.and_false, stepColP] using hsound

/-- The concrete physical step executes exactly the raw frozen edge cost. -/
theorem RunReady.step_frozen (hS : CleanStrip C r) {anchor initialCharged base : Finset Plane}
    {n : ℕ} {F : RunFrontier M} (H : RunReady C r anchor initialCharged base (n + 1) F)
    (E : RunEntrySeparation C r anchor initialCharged)
    (hend : n + 5 ≤ intLen C r) (hreal : hReal C r ≤ 3) :
    ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged (nextPaidBase C r (n + 1) base) (n + 2) G ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G (nextPaidBase C r (n + 1) base)
          (pendingFrom C r (n + 2))
          (stepColP ((v10RawBranch C r n).params (v10EffectiveRawState C r n)
            (v10ColState C r (n + 2))) dp)) := by
  obtain ⟨G, hg, hs⟩ := H.step hS E (by omega) (by omega) hreal
  refine ⟨G, hg, ?_⟩
  apply AnchoredPrepay.physical_step_transport
  simpa only [H.params_eq hS (by omega)] using hs

/-- The standard window prefix supplies the entire separation contract after exact
initialization. Open flanks require freshness, not a false prefix nonadjacency claim. -/
theorem RunEntrySeparation.of_preBody
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true) {F : Frontier M}
    (hpb : PreBodyStd C nodeGeom r0 rule t F)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F)
    {initialCharged : Finset Plane}
    (horigin : ∀ u ∈ initialCharged, u ∈ F.charged ∨
      u = ivP C (cycShift (numIntervals_pos C) r0 t) 0 ∨
      u = ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∨ F.sCur = some u)
    (hfresh : ∀ u ∈ entryPending C (cycShift (numIntervals_pos C) r0 t), u ∉ initialCharged) :
    RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) F.proc initialCharged := by
  let r := cycShift (numIntervals_pos C) r0 t
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    rw [ruleBlocks_length]
    by_cases h : rule.la = 1 <;> simp [blockOf, h] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hjD
    have hd := hpb.hdeep hb (C.mem_X (intVert C r j)) (interval_p_rightDeep hg ht hnm1 hj hjD)
    refine ⟨fun hx => (hd.2 _ hx).2.2 rfl, ?_, fun x hx => (hd.2 x hx).2.1⟩
    intro hc
    rcases horigin _ hc with hc | he | he | hs
    · exact hd.1 hc
    · exact (interval_p_p_dist_gt_one C r (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
    · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
    · exact upper_ne_p hS (by omega) hend hjD (hshared.upper hS hend hs) rfl
  · intro j hj hjD
    have hd := hpb.hdeep hb (ivQ_mem_X C r (hS.htri j hjD))
      (interval_q_rightDeep hg ht hnm1 (by omega) hjD (hS.htri j hjD))
    refine ⟨fun hx => (hd.2 _ hx).2.2 rfl, ?_, fun x hx => (hd.2 x hx).2.1⟩
    intro hc
    rcases horigin _ hc with hc | he | he | hs
    · exact hd.1 hc
    · exact (interval_p_q_dist_gt_one_right C r hS.hT (by omega : 0 + 1 ≤ j) hjD).2.2 he.symm
    · exact (interval_q_q_dist_gt_one C r hS.hT (by omega : 0 + 2 ≤ j) hjD).2.2 he.symm
    · exact upper_ne_q hS (by omega) hend hjD (hshared.upper hS hend hs) rfl
  · intro j hj hjD hm
    have hd := merged_far_preBody hg ht hnm1 hhasT hpb hS hj (by omega) hm
    refine ⟨fun hx => (hd.2 _ hx).2.2 rfl, ?_, fun x hx => (hd.2 x hx).2.1⟩
    intro hc
    rcases horigin _ hc with hc | he | he | hs
    · exact hd.1 hc
    · exact (p_far_merged hS (by omega : 0 ≤ j) (by omega) hm).2 he.symm
    · exact (q_far_merged hS (by omega : 0 + 1 ≤ j) (by omega) hm).2 he.symm
    · exact firstLeftSlot_not_merged hS hj hjD hm (firstLeftSlot_shared hshared hs) rfl
  · intro u hu
    obtain ⟨j, hj, hjD, hU⟩ := entryPending_upper u hu
    exact ⟨upper_not_preBody_proc hg ht hnm1 hpb hS hj hjD hU, hfresh u hu⟩

#print axioms RunEntrySeparation.of_preBody

/-- Unbounded interior fixpoint execution with columns constructed from geometry.
The entry separation contract concerns only the original prefix; no physical-step,
external-neighbor, defect-credit, or table-edge oracle is assumed. -/
theorem clean_v10_exact_interior_run (hS : CleanStrip C r)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap L : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C r 1)))
    (hend : L + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) (hreal : hReal C r ≤ 3)
    {anchor initialCharged base : Finset Plane} {F : RunFrontier M}
    (E : RunEntrySeparation C r anchor initialCharged)
    (H : RunReady C r anchor initialCharged base 1 F)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F base (pendingFrom C r 1)
      (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))) :
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged nextBase (L + 1) G ∧
      MergedProvenance C r (L + 1) G ∧
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (L + 1))
        (T.poolAt (ctrlOf (v10EffectiveState C r cap L))) := by
  induction L with
  | zero => exact ⟨base, F, H, H.provenance (by omega), hpool⟩
  | succ L ih =>
    obtain ⟨base', G, hready, _, d, hd, hsound⟩ := ih (by omega)
    obtain ⟨G', hready', hstep⟩ := hready.step_frozen hS E (by omega) hreal
    have hedge := v10_effective_table_edge hS T ctrlOf allowedFirst hcov hfirst (n := L) (by omega) hcap
    have hc := T.edge_sound hT hedge
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    exact ⟨_, G', hready', hready'.provenance (by omega), w, hw,
      AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstep d hsound)⟩

/-- Standard initialization exposes both invariants needed by the physical induction.
Every separation fact comes from the window prefix and the canonical charge formula. -/
theorem v10_init_fromFrontier_ready
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true) {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : DPRuleCheck.SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ F1 : RunFrontier M,
      RunEntrySeparation C r F.proc F1.charged ∧ RunReady C r F.proc F1.charged F.proc 1 F1 ∧
      AnchoredPrepay.SoundPool10Pre F.proc (entryPending C r) F1 F.proc (pendingFrom C r 1)
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt pool) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let P := entryPending C r
  have hP : UpperPending C r P := entryPending_upper
  have hR : ∀ u, v10RightSlot C r 1 = some u → u ∈ P := fun _ hu => entryPending_right hS hend hu
  have hL : Disjoint P (insOpt (firstLeftSlot C r) ∅) := entryPending_disjoint_left
  let H := canonicalEntryPrefix_of_preBody hg ht hnm1 hpb hS hend P hR hL
  let S := canonicalInitStep hS hend H (show SharedEntry C r (prepayFrontier F P) from hshared)
  refine ⟨S.nextFrontier, ?_, RunReady.initial rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  · apply RunEntrySeparation.of_preBody hg ht hnm1 hhasT hpb hS hend hshared
    · exact fun _ hu => canonicalInit_charged_origin hS hend H hshared hu
    · exact fun _ hu => canonicalInit_pending_fresh hS hend H hshared hP hL hu
  · apply AnchoredPrepay.SoundPool10Pre.of_initial (pendingFrom_subset 1)
    have hsound := soundPool13_prepayFrontier P hpool
      (upperPending_prefix_contact hS hpb.hcov hpb.hpre_empty hshared hP hL)
    have hPX : P ⊆ M.X := by
      intro u hu
      obtain ⟨_, _, _, hU⟩ := hP u hu
      exact apexUpper_mem_X hU
    have hactive : ∀ u ∈ P, dist (prepayFrontier F P).pCur u ≠ 1 := by
      intro u hu
      obtain ⟨j, hj, hjD, hU⟩ := hP u hu
      have hp : (prepayFrontier F P).pCur = ivP C r 0 := H.hp
      rw [hp]
      exact (upper_far_p_left hS hj hjD (by omega) hU).2.1
    have hfresh : Disjoint P S.nextFrontier.proc := by
      apply Finset.disjoint_left.mpr
      intro u hu hx
      obtain ⟨j, hj, hjD, hU⟩ := hP u hu
      change u ∈ insert (ivP C r 1) (insert (ivQ C r 1) F.proc) at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with he | he | hx
      · exact upper_ne_p hS hj hjD (by omega) hU he
      · exact upper_ne_q hS hj hjD (by omega) hU he
      · exact upper_not_preBody_proc hg ht hnm1 hpb hS hj hjD hU hx
    apply soundPool_paretoMap (leB := DP10.leBool)
      (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hsound
    intro d hd
    exact init_pre_from_frontier S hd (by intro u hu; exact hu)
      (Finset.subset_union_right) hPX hactive hfresh

/-- Direct standard-window-prefix to interior-table execution. Its only finite
checks are initial-pool domination and the frozen transition coverage/closure checks. -/
theorem clean_v10_exact_interior_fromFrontier
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true) {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : DPRuleCheck.SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap L : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (hend : L + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hseed : (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
      (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
      (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt pool).all
      (fun d => (T.poolAt (ctrlOf (v10EffectiveState C (cycShift (numIntervals_pos C) r0 t) cap 0))).any
        (fun w => DP10.leBool w d)) = true) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ initialCharged nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunEntrySeparation C r F.proc initialCharged ∧
      RunReady C r F.proc initialCharged nextBase (L + 1) G ∧ MergedProvenance C r (L + 1) G ∧
      AnchoredPrepay.SoundPool10Pre F.proc (entryPending C r) G nextBase (pendingFrom C r (L + 1))
        (T.poolAt (ctrlOf (v10EffectiveState C r cap L))) := by
  obtain ⟨F1, E, H, d, hd, hs⟩ := v10_init_fromFrontier_ready hg ht hnm1 hhasT hpb hpool hS (by omega) hshared
  obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hseed d hd)
  obtain ⟨base, G, hr, hp, hs⟩ := clean_v10_exact_interior_run hS T hT ctrlOf allowedFirst hcov hfirst
    hend hcap hreal E H ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hle hs⟩
  exact ⟨F1.charged, base, G, E, hr, hp, hs⟩

#print axioms v10_init_fromFrontier_ready
#print axioms clean_v10_exact_interior_fromFrontier

#print axioms AnchoredPrepay.physical_step_transport
#print axioms RunReady.step_frozen
#print axioms clean_v10_exact_interior_run

#print axioms RunReady.advance_lookahead
#print axioms RunReady.step_lookahead

#print axioms RunReady.step_noLookahead

#print axioms RunReady.initial
#print axioms RunReady.advance_noLookahead

#print axioms RunReady.star_previous_slot
#print axioms RunReady.colStep_noLookahead

#print axioms RunReady.future_p
#print axioms RunReady.future_q
#print axioms RunReady.future_t
#print axioms RunReady.future_slots

#print axioms RunReady.provenance
#print axioms RunReady.previous_active
#print axioms RunReady.previous_right
#print axioms RunReady.current_left
#print axioms RunReady.tracks_previous

/-- Canonical terminal geometry, including exact incoming-merge provenance. The
charged-origin bound includes the terminal upper column paid by `effectiveLast`. -/
structure RunTerminal (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (anchor initialCharged : Finset Plane) (m : ℕ) (F : RunFrontier M) : Prop where
  hm : 2 ≤ m
  hp : F.pPrev = ivP C r m
  hq : F.qPrev = ivQ C r m
  hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x
  hcharged : ∀ u ∈ F.charged, ChargedAt C r initialCharged F.proc (m + 1) u
  ht : F.tPrev = if v10ColState C r m = .st3 then none else columnMerged C r (m - 1)
  hs : F.sPrev = columnRightOpen C r (m - 1)
  hr : F.rCur = columnLeftOpen C r (m - 1)
  hrn : F.rNext = none

theorem RunTerminal.provenance {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunTerminal C r anchor initialCharged m F) : MergedProvenance C r m F := by
  intro u hu
  rw [H.ht] at hu
  split at hu
  · cases hu
  · obtain ⟨ht, he⟩ := columnMerged_some.mp hu
    exact ⟨H.hm, ht, he⟩

theorem RunReady.to_terminal {anchor initialCharged base : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (hm : 2 ≤ m) (hrn : F.rNext = none) :
    RunTerminal C r anchor initialCharged m F := by
  refine ⟨hm, H.hp, H.hq, H.hproc, ?_, ?_, ?_, ?_, hrn⟩
  · exact fun _ hu => chargedAt_mono (fun _ h => h) (by omega) (H.hcharged _ hu)
  · simpa only [show m ≠ 1 by omega, false_or] using H.ht
  · simpa only [show m ≠ 1 by omega, ite_false] using H.hs
  · simpa only [show m ≠ 1 by omega, ite_false] using H.hr

/-- Common terminal layout from a constructed last physical column. -/
theorem RunReady.terminal_layout (hS : CleanStrip C r)
    {anchor initialCharged base : Finset Plane} {m : ℕ} {F G : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hproc : G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m))
    (hp : G.pPrev = ivP C r (m + 1)) (hq : G.qPrev = ivQ C r (m + 1))
    (ht : G.tPrev = if v10ColState C r (m + 1) = .st3 then none else columnMerged C r m)
    (hs : G.sPrev = columnRightOpen C r m) (hr : G.rCur = columnLeftOpen C r m) (hrn : G.rNext = none)
    {closeNow : Bool}
    (hch : G.charged ⊆ colNextCharged F (columnMerged C r m) closeNow ∪ v10Upper C r (m + 1)) :
    RunTerminal C r anchor initialCharged (m + 1) G := by
  have hsub : F.proc ⊆ G.proc := by
    intro u hu
    rw [hproc]
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    exact Or.inr (Or.inr (Or.inr hu))
  have htm : ∀ u, columnMerged C r m = some u → u ∈ G.proc := by
    intro u hu
    rw [hproc]
    simp only [colNextProc, Finset.mem_insert, mem_insOpt]
    exact Or.inr (Or.inr (Or.inl hu))
  refine ⟨by omega, hp, hq, ?_, ?_, by simpa only [Nat.add_sub_cancel] using ht,
    by simpa only [Nat.add_sub_cancel] using hs, by simpa only [Nat.add_sub_cancel] using hr, hrn⟩
  · intro x hx
    rw [hproc] at hx
    simp only [colNextProc, Finset.mem_insert, mem_insOpt] at hx
    rcases hx with hp | hq | ht | hx
    · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inl hp⟩)
    · exact Or.inr (Or.inl ⟨m + 1, by omega, le_rfl, Or.inr hq⟩)
    · obtain ⟨hmrg, he⟩ := columnMerged_some.mp ht
      exact Or.inr (Or.inr ⟨m, hm, by omega, hmrg, he⟩)
    · exact processedAt_mono (by omega) (H.hproc x hx)
  · intro u hu
    rcases Finset.mem_union.mp (hch hu) with hc | hu
    · have hbase : ∀ v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
          (insert F.pPrev (insert F.qPrev F.charged)))), ChargedAt C r initialCharged G.proc (m + 1 + 1) v := by
        intro v hv
        simp only [mem_insOpt, Finset.mem_insert] at hv
        rcases hv with hs | hr | ht | hp | hq | hc
        · have hh := H.previous_right hS hm (by omega) hs
          exact Or.inr (Or.inr ⟨m - 1, by omega, by omega, hh.2.2.1⟩)
        · exact Or.inr (Or.inr ⟨m, hm, by omega,
            v10LeftSlot_mem hS hm (by omega) (H.current_left hm hr)⟩)
        · exact Or.inr (Or.inl (hsub (F.ht_mem v ht).1))
        · exact Or.inr (Or.inl (hsub (hp ▸ F.hp_mem)))
        · exact Or.inr (Or.inl (hsub (hq ▸ F.hq_mem)))
        · exact chargedAt_mono hsub (by omega) (H.hcharged v hc)
      unfold colNextCharged at hc
      split at hc
      · exact (mem_insOpt.mp hc).elim (fun ht => Or.inr (Or.inl (htm u ht))) (hbase u)
      · exact hbase u hc
    · exact Or.inr (Or.inr ⟨m + 1, by omega, by omega, hu⟩)

#print axioms RunTerminal.provenance
#print axioms RunReady.to_terminal
#print axioms RunReady.terminal_layout

/-- The terminal three-neighbor branch can track an incidental old-flank contact
at cost two, with the same raw frozen cost three. -/
theorem physical_terminal_three_budget (hS : CleanStrip C r) {F : RunFrontier M} {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    (hprev : ∀ u, F.sPrev = some u → 2 ≤ m ∧ u ∈ v10Upper C r (m - 1) ∧ ¬ MergedAt C r (m - 1))
    (hL : ∀ u ∈ v10SlotSet C r m, u ∈ F.charged → dist (mergedApex C r m) u ≠ 1)
    (hR : ∀ u ∈ v10SlotSet C r (m + 1), u ∈ F.charged → dist (mergedApex C r m) u ≠ 1)
    (hqL : ivQ C r m ∉ F.charged) (hqR : ivQ C r (m + 1) ∉ F.charged) :
    ∃ us : Bool, ∃ te : ℕ, (us = false ∧ te = 3) ∨ (us = true ∧ te = 2) |>
      fun choice => choice ∧
        (us = false → ∀ u, F.sPrev = some u → dist (mergedApex C r m) u ≠ 1) ∧
        (unitNbs M.X (mergedApex C r m) ∩ F.charged).card ≤ te := by
  classical
  by_cases hx : ∃ u, F.sPrev = some u ∧ dist (mergedApex C r m) u = 1
  · obtain ⟨u, hu, hd⟩ := hx
    obtain ⟨hm2, hU, hn⟩ := hprev u hu
    have hnot := upper_before_unmerged_not_support hS hm2 hend hn hU
    have hb := merged_contact_budget_three hS hm hend hreal ht (ch := insert u F.charged)
      (fun v hv hc => ?_) (fun v hv hc => ?_) (fun hc => ?_) (fun hc => ?_)
    · exact ⟨true, 2, Or.inr ⟨rfl, rfl⟩, by simp,
        charged_external_discount (Finset.mem_filter.mpr ⟨apexUpper_mem_X hU, hd⟩)
          (F.hs_sub u hu).2.2 hb⟩
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact False.elim (hnot (Finset.mem_union_left _ (Finset.mem_union_right _
          (v10SlotSet_subset hS hm (by omega) hv))))
      · exact hL v hv hc
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact False.elim (hnot (Finset.mem_union_right _ (v10SlotSet_subset hS (by omega) hend hv)))
      · exact hR v hv hc
    · rcases Finset.mem_insert.mp hc with he | hc
      · exact upper_ne_q hS (by omega) (by omega) (by omega) hU he.symm
      · exact hqL hc
    · rcases Finset.mem_insert.mp hc with he | hc
      · exact upper_ne_q hS (by omega) (by omega) (by omega) hU he.symm
      · exact hqR hc
  · exact ⟨false, 3, Or.inl ⟨rfl, rfl⟩, fun _ u hu hd => hx ⟨u, hu, hd⟩,
      merged_contact_budget_three hS hm hend hreal ht hL hR hqL hqR⟩

/-- At the right boundary the left-star branch is replaced by the admitted non-star
three-neighbor branch. No geometry of an upper column beyond the run is required. -/
theorem RunReady.finish_leftStar (hS : CleanStrip C r)
    {anchor initialCharged base : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (E : RunEntrySeparation C r anchor initialCharged)
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (hreal : hReal C r ≤ 3)
    (hstar : (v10RouteAt C r m).uR = true) :
    ∃ G : RunFrontier M,
      G.proc = colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) (columnMerged C r m) ∧
      G.pPrev = ivP C r (m + 1) ∧ G.qPrev = ivQ C r (m + 1) ∧
      G.tPrev = columnMerged C r m ∧ G.rCur = none ∧ G.rNext = none ∧ G.sPrev = none ∧
      G.charged = colNextCharged F (columnMerged C r m) false ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base (pendingFrom C r (m + 1))
          (stepColP { readyParams C r m F with uR := false, te := 3 } dp)) := by
  classical
  obtain ⟨hmerged, hcur, hnext, _⟩ := v10RouteAt_left_star hstar
  have hnoS : (v10RouteAt C r m).uS = false := by
    by_contra hn
    have hh := (v10RouteAt_right_star (Bool.eq_true_of_not_eq_false hn)).2.1
    rw [hcur] at hh
    cases hh
  have hs : columnRightOpen C r m = none := by simp [columnRightOpen, hmerged]
  have hr : columnLeftOpen C r m = none := by simp [columnLeftOpen, hmerged]
  have hslots := H.future_slots hS E hm (by omega : m < m + 1) hend
  have hcurSlots := merged_current_slots_accounted hS hm hend hmerged H.hr H.previous_active
  have hqCh := (H.future_q hS E hm (by omega : m < m + 1) (by omega)).2
  obtain ⟨us, te, hchoice, hno, hTE⟩ := physical_terminal_three_budget hS hm hend hreal hmerged
    (fun u hu => let hh := H.previous_right hS hm (by omega) hu; ⟨hh.1, hh.2.2⟩)
    (fun u hu hc => (hcurSlots u hu).resolve_left (fun hn => hn hc))
    (fun u hu hc => False.elim (Finset.disjoint_left.mp hslots hc hu))
    (fun hc => F.hq_not_ch (H.hq ▸ hc)) hqCh
  have hp0 := E.p (m + 1) (by omega) (by omega)
  have hq0 := E.q (m + 1) (by omega) (by omega)
  let S := geometricColStep hS hm hend H.hproc (H.hanchor.trans H.hbase)
    (fun u hu => (E.pending u hu).1) H.hp H.hq (H.provenance hm) H.previous_active
    (fun u hu => let hh := H.previous_right hS hm (by omega) hu; ⟨hh.1, hh.2.1⟩)
    (fun u hu => H.current_left hm hu) H.tracks_previous
    (fun x hx => ⟨hp0.2.2 x hx, fun he => hp0.1 (he ▸ hx)⟩)
    (fun x hx => ⟨hq0.2.2 x hx, fun he => hq0.1 (he ▸ hx)⟩)
    (fun ht x hx => ⟨(E.t m hm hend ht).2.2 x hx, fun he => (E.t m hm hend ht).1 (he ▸ hx)⟩)
    (H.future_p hS E hm (by omega : m < m + 1) (by omega)).2 hqCh
    (H.future_p hS E hm (by omega : m < m + 2) (by omega)).2
    (H.future_q hS E hm (by omega : m < m + 2) (by omega)).2
    (fun ht => (H.future_t hS E hm le_rfl hend ht).2) hslots
    none (fun _ hu => by cases hu) us false te
    (fun hus u hu _ => hno hus u hu) (fun _ => by simpa [hs, hr, colFlanks, insOpt] using hTE)
  let p : RunColParams := { readyParams C r m F with uR := false, te := 3 }
  have hsnd : ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) S.nextFrontier base (pendingFrom C r (m + 1))
        (DP10.stepCol p.stKm1Is3 p.tKm2Ex p.tEx us p.uR p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp
          p.closeTNow te p.qExtK dp) := by
    intro dp hd kv hkv hgt
    have hh := AnchoredPrepay.SoundDP10Pre.stepCol S H.hbase (H.hanchor.trans H.hbase) hd
    have hc : p.closeTNow = false := by simp [p, readyParams, hnext, V10ColState.is3]
    simp only [hc] at hkv
    exact AnchoredPrepay.RealizesPre.shrink (pendingFrom_antitone (by omega : m ≤ m + 1))
      (hh kv hkv hgt)
  refine ⟨S.nextFrontier, rfl, rfl, rfl, rfl, hr, rfl, hs, ?_, ?_⟩
  · change colNextCharged F (columnMerged C r m) false \
      colFlanks (columnRightOpen C r m) (columnLeftOpen C r m) none = _
    simp [hs, hr, colFlanks, insOpt]
  · rcases hchoice with ⟨hus, hte⟩ | ⟨hus, hte⟩
    · simpa only [stepColP, p, readyParams, hus, hte, hnoS] using hsnd
    · apply AnchoredPrepay.discounted_step_transport p 2 rfl
      simpa only [hus, hte] using hsnd

#print axioms physical_terminal_three_budget
#print axioms RunReady.finish_leftStar

/-- Terminal right-singleton execution from the inductively constructed frontier.
Its upper point is restored from the permanent prefix ledger and paid by `qExtK = 1`. -/
theorem RunReady.effectiveLast_step (hS : CleanStrip C r)
    {anchor initialCharged base : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunReady C r anchor initialCharged base m F) (E : RunEntrySeparation C r anchor initialCharged)
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (hc : v10ColState C r (m + 1) = .st1R) :
    ∃ G : RunFrontier M,
      G.proc = insert (ivP C r (m + 1)) (insert (ivQ C r (m + 1)) F.proc) ∧
      G.pPrev = ivP C r (m + 1) ∧ G.qPrev = ivQ C r (m + 1) ∧
      G.tPrev = none ∧ G.rCur = none ∧ G.rNext = none ∧ G.sPrev = v10RightSlot C r m ∧
      G.charged ⊆ colNextCharged F none false ∪ v10Upper C r (m + 1) ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r m) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base (pendingFrom C r (m + 1))
          (stepColP { readyParams C r m F with qExtK := 1 } dp)) := by
  classical
  have hnm : ¬ MergedAt C r m := by
    simpa only [Nat.add_sub_cancel] using singleRight_not_incoming hS (by omega) hend hc
  have ht : columnMerged C r m = none := by simp [columnMerged, hnm]
  have hrr : columnLeftOpen C r m = none := by simp [columnLeftOpen, hnm, v10LeftSlot, hc, V10ColState.hasL]
  have hss : columnRightOpen C r m = v10RightSlot C r m := by simp [columnRightOpen, hnm]
  have hrn : F.rNext = none := by
    rw [H.hrn]
    split
    · rfl
    · split
      · rename_i hstar
        have hh := (v10RouteAt_left_star hstar).2.2.2.1
        rw [show m - 1 + 2 = m + 1 by omega, hc] at hh
        cases hh
      · rfl
  have hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor (m + 1 - 1) x := by
    simpa only [Nat.add_sub_cancel] using H.hproc
  have hdef := singleRight_upper_disjoint_deferred hS (by omega) hend hc hproc
    (fun u hu => (E.pending u hu).1)
    (fun u hu => by
      have hh := H.previous_right hS hm (by omega) hu
      exact ⟨m - 1, by omega, by omega, hh.2.2.1⟩)
    (fun u hu => ⟨m, hm, by omega, v10LeftSlot_mem hS hm (by omega) (H.current_left hm hu)⟩) hrn
  let F' := chargePrepaid F (v10Upper C r (m + 1)) (fun _ hu => apexUpper_mem_X hu) hdef
  have hpCh : ivP C r (m + 1) ∉ F'.charged := by
    intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (H.future_p hS E hm (by omega : m < m + 1) (by omega)).2 hu
    · exact upper_ne_p hS (by omega) hend (by omega) hu rfl
  have hqCh : ivQ C r (m + 1) ∉ F'.charged := by
    intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (H.future_q hS E hm (by omega : m < m + 1) (by omega)).2 hu
    · exact upper_ne_q hS (by omega) hend (by omega) hu rfl
  have hp2Ch : ivP C r (m + 2) ∉ F'.charged := by
    intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (H.future_p hS E hm (by omega : m < m + 2) (by omega)).2 hu
    · exact upper_ne_p hS (by omega) hend (by omega) hu rfl
  have hq2Ch : ivQ C r (m + 2) ∉ F'.charged := by
    intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (H.future_q hS E hm (by omega : m < m + 2) (by omega)).2 hu
    · exact upper_ne_q hS (by omega) hend (by omega) hu rfl
  have hp0 := E.p (m + 1) (by omega) (by omega)
  have hq0 := E.q (m + 1) (by omega) (by omega)
  let S := geometricTerminalColStep hS (F := F') hm hend H.hproc (H.hanchor.trans H.hbase)
    (fun u hu => (E.pending u hu).1) H.hp H.hq (H.provenance hm) H.previous_active
    (fun u hu => let h := H.previous_right hS hm (by omega) hu; ⟨h.1, h.2.1⟩)
    (fun u hu => H.current_left hm hu) H.tracks_previous
    (fun x hx => ⟨hp0.2.2 x hx, fun he => hp0.1 (he ▸ hx)⟩)
    (fun x hx => ⟨hq0.2.2 x hx, fun he => hq0.1 (he ▸ hx)⟩)
    (fun h => False.elim (hnm h)) hpCh hqCh hp2Ch hq2Ch
    (fun h => False.elim (hnm h)) hc none (fun _ hu => by cases hu) false false 0
    (fun _ _ _ h => False.elim (hnm h)) (fun h => False.elim (hnm h))
  refine ⟨S.nextFrontier, ?_, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change colNextProc F' _ _ (columnMerged C r m) = _
    simp only [colNextProc, ht, insOpt]
    rfl
  · change (if false then none else columnMerged C r m) = none
    exact ht
  · exact hrr
  · exact hss
  · intro u hu
    have hmem := (Finset.mem_sdiff.mp hu).1
    change u ∈ colNextCharged F' (columnMerged C r m) false at hmem
    rw [ht] at hmem
    simp only [colNextCharged, F', chargePrepaid, Bool.false_eq_true, ite_false,
      mem_insOpt, Finset.mem_insert, Finset.mem_union] at hmem ⊢
    tauto
  · intro dp hd kv hkv hgt
    have hrest := AnchoredPrepay.SoundDP10Pre.restore_terminal_singleRight hS (by omega) hend hc hproc hdef hd
    have hstep := AnchoredPrepay.SoundDP10Pre.stepCol S H.hbase (H.hanchor.trans H.hbase) hrest
    have hsimp : stepColP { readyParams C r m F with qExtK := 1 } dp =
        DP10.stepCol (v10ColState C r m).is3 F'.tPrev.isSome (columnMerged C r m).isSome false false
          F'.sPrev.isSome (columnRightOpen C r m).isSome F'.rCur.isSome (columnLeftOpen C r m).isSome
          false 0 (effectiveLast (v10ColState C r (m + 1))).qExt dp := by
      simp only [stepColP, readyParams, v10RouteAt, hnm, ite_false, hc,
        effectiveLast, V10ColState.is3, V10ColState.qExt, Bool.false_and, FrozenBudget.value]
      rfl
    rw [hsimp] at hkv
    exact AnchoredPrepay.RealizesPre.shrink (pendingFrom_antitone (by omega : m ≤ m + 1))
      (hstep kv hkv hgt)

theorem effectiveLast_eq_self {c : V10ColState} (hc : c ≠ .st1R) : effectiveLast c = c := by
  cases c <;> simp_all [effectiveLast]

theorem frozenFinishBranch_physicalParams (s₁ s₂ : FrozenState) (c : V10ColState) (b : FrozenBranch)
    (hu : b.uR = true) (hb : b.budget.exists = true) :
    (frozenFinishBranch s₁ b).physicalParams s₂ c =
      { b.physicalParams s₂ c with uR := false, te := 3 } := by
  cases he : b.budget <;>
    simp_all [frozenFinishBranch, FrozenBranch.physicalParams, FrozenBranch.params,
      FrozenBudget.exists, FrozenBudget.value]

/-- The final column uses an actual accepted boundary branch and terminal state.
All three physical cases are constructed here: ordinary, removed lookahead, and
right-singleton normalization. -/
theorem RunReady.finish_frozen (hS : CleanStrip C r)
    {anchor initialCharged base : Finset Plane} {cap n : ℕ} {F : RunFrontier M}
    (H : RunReady C r anchor initialCharged base (n + 1) F) (E : RunEntrySeparation C r anchor initialCharged)
    (hend : n + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3) :
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunTerminal C r anchor initialCharged (n + 2) G ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.params s c) dp)) := by
  classical
  let s := v10EffectiveState C r cap n
  let c := effectiveLast (v10ColState C r (n + 2))
  let b := frozenFinishBranch s (v10RawBranch C r n)
  have hroute := (v10RawBranch_spec hS hend).2
  have hbu : (v10RawBranch C r n).uR = (v10RouteAt C r (n + 1)).uR := congrArg V10Route.uR hroute
  have transport {G : RunFrontier M} {nextBase : Finset Plane}
      (hphys : ∀ dp,
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.physicalParams (v10EffectiveRawState C r n) c) dp)) :
      ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
        AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (n + 2))
          (stepColP (b.params s c) dp) := by
    simpa only [s, v10EffectiveState, frozenNormalize_params] using
      AnchoredPrepay.physical_step_transport (v10EffectiveRawState C r n) c b hphys
  by_cases hlast : v10ColState C r (n + 2) = .st1R
  · have hnm : ¬ MergedAt C r (n + 1) := by
      simpa only [show n + 2 - 1 = n + 1 by omega] using singleRight_not_incoming hS (by omega) hend hlast
    have hbr : (v10RawBranch C r n).uR = false := by rw [hbu]; simp [v10RouteAt, hnm]
    have hb : b = v10RawBranch C r n := by simp [b, frozenFinishBranch, hbr]
    have ht : columnMerged C r (n + 1) = none := by simp [columnMerged, hnm]
    have hr : columnLeftOpen C r (n + 1) = none := by
      simp [columnLeftOpen, hnm, v10LeftSlot, show n + 1 + 1 = n + 2 by omega, hlast, V10ColState.hasL]
    have hs : columnRightOpen C r (n + 1) = v10RightSlot C r (n + 1) := by simp [columnRightOpen, hnm]
    obtain ⟨G, hgp, hp, hq, hgt, hgr, hgrn, hgs, hch, hsound⟩ := H.effectiveLast_step hS E (by omega) (by omega) hlast
    refine ⟨base, G, ?_, transport ?_⟩
    · apply H.terminal_layout hS (by omega) (by omega)
        (by simpa only [colNextProc, ht, insOpt] using hgp) hp hq
        (by simpa only [show n + 1 + 1 = n + 2 by omega, hlast, reduceCtorEq, ite_false, ht] using hgt)
        (hgs.trans hs.symm) (hgr.trans hr.symm) hgrn
      simpa only [ht] using hch
    · simpa only [H.params_eq hS hend, hlast, ← effectiveLast_physicalParams,
        effectiveLast, c, hb, Nat.add_assoc] using hsound
  · have hc : c = v10ColState C r (n + 2) := effectiveLast_eq_self hlast
    cases hstar : (v10RouteAt C r (n + 1)).uR with
    | false =>
      have hb : b = v10RawBranch C r n := by simp [b, frozenFinishBranch, hbu, hstar]
      obtain ⟨G, hg, hsound⟩ := H.step_noLookahead hS E (by omega) (by omega) hreal hstar
      refine ⟨insOpt (columnMerged C r (n + 1)) base, G, hg.to_terminal (by omega) ?_, transport ?_⟩
      · rw [hg.hrn]
        simp [hstar]
      · simpa only [H.params_eq hS hend, hb, hc, Nat.add_assoc] using hsound
    | true =>
      have hh := v10RouteAt_left_star hstar
      have hnext : v10ColState C r (n + 2) = .st1L := hh.2.2.1
      have hbe : (v10RawBranch C r n).budget.exists = true := by
        have hb := congrArg (fun x : V10Route => x.budget.exists) hroute
        exact hb.trans ((v10RouteAt_exists_iff (n + 1)).mpr hh.1)
      have hbp := frozenFinishBranch_physicalParams s (v10EffectiveRawState C r n) c
        (v10RawBranch C r n) (hbu.trans hstar) hbe
      obtain ⟨G, hgp, hp, hq, hgt, hgr, hgrn, hgs, hch, hsound⟩ := H.finish_leftStar hS E (by omega) (by omega) hreal hstar
      refine ⟨base, G, ?_, transport ?_⟩
      · apply H.terminal_layout hS (by omega) (by omega) hgp hp hq
          (by simpa only [show n + 1 + 1 = n + 2 by omega, hnext, reduceCtorEq, ite_false] using hgt)
          (by simpa [columnRightOpen, hh.1] using hgs)
          (by simpa [columnLeftOpen, hh.1] using hgr) hgrn
        rw [hch]
        exact Finset.subset_union_left
      · rw [show b.physicalParams (v10EffectiveRawState C r n) c =
          { (v10RawBranch C r n).physicalParams (v10EffectiveRawState C r n) c with uR := false, te := 3 } from hbp]
        simpa only [H.params_eq hS hend, hc, Nat.add_assoc] using hsound

/-- Complete table execution through the terminal column for runs of at least two
columns. Initial and final control states use the exact boundary normalizations. -/
theorem clean_v10_exact_table_run (hS : CleanStrip C r)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C r 1)))
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) (hreal : hReal C r ≤ 3)
    {anchor initialCharged base : Finset Plane} {F : RunFrontier M}
    (E : RunEntrySeparation C r anchor initialCharged)
    (H : RunReady C r anchor initialCharged base 1 F)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F base (pendingFrom C r 1)
      (T.poolAt (ctrlOf (v10EffectiveState C r cap 0)))) :
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let finalState := frozenNormalize cap (frozenAdvance s (n + 2) c b)
    ∃ G : RunFrontier M, RunTerminal C r anchor initialCharged (n + 2) G ∧
      MergedProvenance C r (n + 2) G ∧
      PrefixPrepay.SoundPool10Pre G anchor (entryPending C r) (T.poolAt (ctrlOf finalState)) := by
  obtain ⟨base', F', hr, _, hpool'⟩ := clean_v10_exact_interior_run hS T hT ctrlOf allowedFirst hcov hfirst
    hend hcap hreal E H hpool
  obtain ⟨nextBase, G, hg, hstep⟩ := hr.finish_frozen hS E hend hreal (cap := cap)
  have hedge := v10_effectiveLast_table_edge hS T ctrlOf allowedFirst hcov hfirst hend hcap
  have hchk := T.edge_sound hT hedge
  obtain ⟨d, hd, hs⟩ := hpool'
  obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  have hsound := AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstep d hs)
  exact ⟨G, hg, hg.provenance, w, hw, fun kv hk hv => (hsound kv hk hv).to_anchor⟩

/-- Standard entry through the final normalized clean-run column, driven solely by
checked finite-table coverage and initial-pool domination. -/
theorem clean_v10_exact_fromFrontier
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true) {F : Frontier M} {pool : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hpool : DPRuleCheck.SoundPool13 F pool)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hshared : SharedEntry C (cycShift (numIntervals_pos C) r0 t) F)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)))
    (hend : n + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hcap : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ cap)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hseed : (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome
      (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
      (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt pool).all
      (fun d => (T.poolAt (ctrlOf (v10EffectiveState C (cycShift (numIntervals_pos C) r0 t) cap 0))).any
        (fun w => DP10.leBool w d)) = true) :
    let r := cycShift (numIntervals_pos C) r0 t
    let s := v10EffectiveState C r cap n
    let c := effectiveLast (v10ColState C r (n + 2))
    let b := frozenFinishBranch s (v10RawBranch C r n)
    let finalState := frozenNormalize cap (frozenAdvance s (n + 2) c b)
    ∃ initialCharged : Finset Plane, ∃ G : RunFrontier M,
      RunEntrySeparation C r F.proc initialCharged ∧ RunTerminal C r F.proc initialCharged (n + 2) G ∧
      MergedProvenance C r (n + 2) G ∧
      PrefixPrepay.SoundPool10Pre G F.proc (entryPending C r) (T.poolAt (ctrlOf finalState)) := by
  obtain ⟨F1, E, H, d, hd, hs⟩ := v10_init_fromFrontier_ready hg ht hnm1 hhasT hpb hpool hS (by omega) hshared
  obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hseed d hd)
  obtain ⟨G, hr, hp, hs⟩ := clean_v10_exact_table_run hS T hT ctrlOf allowedFirst hcov hfirst
    hend hcap hreal E H ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hle hs⟩
  exact ⟨F1.charged, G, E, hr, hp, hs⟩

#print axioms clean_v10_exact_table_run
#print axioms clean_v10_exact_fromFrontier

#print axioms frozenFinishBranch_physicalParams
#print axioms RunReady.finish_frozen

/-- A reachable frozen table executes the normalized right-singleton terminal
column on the physical frontier produced by the interior run. -/
theorem clean_v10_effectiveLast_table_step (hS : CleanStrip C r)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlOf : FrozenState → ℕ)
    {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (effectiveFirst (v10ColState C r 1)))
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap)
    {anchor initialCharged base : Finset Plane} {F : RunFrontier M}
    (E : RunEntrySeparation C r anchor initialCharged)
    (H : RunReady C r anchor initialCharged base (n + 1) F)
    (hc : v10ColState C r (n + 2) = .st1R)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1))
      (T.poolAt (ctrlOf (v10EffectiveState C r cap n)))) :
    let s := v10EffectiveState C r cap n
    let finalState := frozenNormalize cap (frozenAdvance s (n + 2) .st1X (v10RawBranch C r n))
    ∃ G : RunFrontier M,
      G.proc = insert (ivP C r (n + 2)) (insert (ivQ C r (n + 2)) F.proc) ∧
      G.pPrev = ivP C r (n + 2) ∧ G.qPrev = ivQ C r (n + 2) ∧
      G.tPrev = none ∧ G.rCur = none ∧ G.rNext = none ∧ G.sPrev = v10RightSlot C r (n + 1) ∧
      G.charged ⊆ colNextCharged F none false ∪ v10Upper C r (n + 2) ∧
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) G base (pendingFrom C r (n + 2))
        (T.poolAt (ctrlOf finalState)) := by
  obtain ⟨G, hp, hpp, hqq, htt, hrr, hrnn, hss, hch, hstep⟩ := H.effectiveLast_step hS E (by omega) (by omega) hc
  have hphysical : ∀ dp,
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) F base (pendingFrom C r (n + 1)) dp →
      AnchoredPrepay.SoundDP10Pre anchor (entryPending C r) G base (pendingFrom C r (n + 2))
        (stepColP ((v10RawBranch C r n).physicalParams (v10EffectiveRawState C r n) .st1X) dp) := by
    simpa only [H.params_eq hS hend, hc, ← effectiveLast_physicalParams, effectiveLast, Nat.add_assoc] using hstep
  have hraw := AnchoredPrepay.physical_step_transport (v10EffectiveRawState C r n) .st1X
    (v10RawBranch C r n) hphysical
  have htrace := v10_effective_trace hS (L := n + 1) (by omega) hcap
  have hedge := hcov _ _ (htrace.reachable allowedFirst hfirst (by omega : n ≤ n + 1)) _ _ _
    (effectiveLast_transition (htrace.step n (by omega)))
  simp only [v10EffectiveColumn, hc, effectiveLast] at hedge
  have hchk := T.edge_sound hT hedge
  obtain ⟨d, hd, hs⟩ := hpool
  obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  refine ⟨G, hp, hpp, hqq, htt, hrr, hrnn, hss, hch, w, hw, ?_⟩
  apply AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle
  simpa only [v10EffectiveState, frozenNormalize_params] using hraw d hs

#print axioms clean_v10_effectiveLast_table_step

#print axioms RunReady.effectiveLast_step

/-- Lower vertices beyond a finished run are fresh even when the endpoint is the
next degree-three boundary vertex. -/
theorem RunTerminal.future_p (hS : CleanStrip C r) {anchor initialCharged : Finset Plane}
    {m j : ℕ} {F : RunFrontier M} (H : RunTerminal C r anchor initialCharged m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hend : m + 2 ≤ intLen C r)
    (hmj : m < j) (hjD : j ≤ intLen C r) :
    ivP C r j ∉ F.proc ∧ ivP C r j ∉ F.charged := by
  have he := E.p j (by have hm := H.hm; omega) hjD
  have hnp : ivP C r j ∉ F.proc := by
    intro hx
    by_cases hj : j = intLen C r
    · rcases H.hproc _ hx with ha | ⟨i, _, him, hp | hq⟩ | ⟨i, _, him, ht, hu⟩
      · exact he.1 ha
      · by_cases hi : i + 1 = j
        · have hd : dist (ivP C r i) (ivP C r j) = 1 := by
            rw [← hi]; simpa only [ivP, next_intVert] using C.edge_dist_one (intVert C r i)
          rw [hp, dist_self] at hd
          exact zero_ne_one hd
        · exact (interval_p_p_dist_gt_one C r (by omega : i + 2 ≤ j) hjD).2.2 hp.symm
      · by_cases hi : i + 1 = j
        · have hd := (ivQ_dists C r i).2
          rw [hi, hq, dist_self] at hd
          exact zero_ne_one hd
        · exact (interval_p_q_dist_gt_one_left C r hS.hT (by omega : i + 2 ≤ j) hjD).2.2 hq.symm
      · exact (merged_far_p hS (by omega : i + 2 ≤ j) hjD ht).2 hu.symm
    · have hp := processedAt_p_fresh hS (m := j - 1) (by omega)
        (by simpa only [show j - 1 + 1 = j by omega] using he.1)
      apply hp
      simpa only [show j - 1 + 1 = j by omega] using
        processedAt_mono (by omega : m ≤ j - 1) (H.hproc _ hx)
  exact ⟨hnp, fun hc => chargedAt_not_p hS hjD hend he.2.1 hnp (H.hcharged _ hc)⟩

theorem RunTerminal.future_q (hS : CleanStrip C r) {anchor initialCharged : Finset Plane}
    {m j : ℕ} {F : RunFrontier M} (H : RunTerminal C r anchor initialCharged m F)
    (E : RunEntrySeparation C r anchor initialCharged) (hend : m + 2 ≤ intLen C r)
    (hmj : m < j) (hjD : j < intLen C r) :
    ivQ C r j ∉ F.proc ∧ ivQ C r j ∉ F.charged := by
  have he := E.q j (by have hm := H.hm; omega) hjD
  have hnp : ivQ C r j ∉ F.proc := by
    intro hx
    have hp := processedAt_q_fresh_endpoint hS (m := j - 1) (by omega)
      (by simpa only [show j - 1 + 1 = j by omega] using he.1)
    apply hp
    simpa only [show j - 1 + 1 = j by omega] using
      processedAt_mono (by omega : m ≤ j - 1) (H.hproc _ hx)
  exact ⟨hnp, fun hc => chargedAt_not_q hS hjD hend he.2.1 hnp (H.hcharged _ hc)⟩

#print axioms RunTerminal.future_p
#print axioms RunTerminal.future_q

/-- Geometric right-boundary extraction after the singleton has been paid by
`effectiveLast`. There is no outgoing open slot in this step. -/
noncomputable def effectiveLastExtractStep (hS : CleanStrip C r) {F : RunFrontier M}
    {anchor : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hproc : ∀ x ∈ F.proc, ProcessedAt C r anchor m x)
    (hp : F.pPrev = ivP C r m) (hq : F.qPrev = ivQ C r m)
    (ht : F.tPrev = none) (hr : F.rCur = none)
    (hsPrev : ∀ u, F.sPrev = some u → ∃ j, 1 ≤ j ∧ j < m ∧ u ∈ v10Upper C r j)
    (hbaseP : ∀ x ∈ anchor, dist x (ivP C r (m + 1)) ≠ 1 ∧ x ≠ ivP C r (m + 1))
    (hbaseQ : ∀ x ∈ anchor, dist x (ivQ C r (m + 1)) ≠ 1 ∧ x ≠ ivQ C r (m + 1))
    (hpCh : ivP C r (m + 1) ∉ F.charged) (hqCh : ivQ C r (m + 1) ∉ F.charged)
    (hpEndCh : ivP C r (m + 2) ∉ F.charged) :
    RunExtractPbStep F (decide (2 ≤ m)) F.sPrev.isSome false false false false false := by
  classical
  have hpFresh : ivP C r (m + 1) ∉ F.proc := fun hx =>
    processedAt_p_fresh hS hend (fun hb => (hbaseP _ hb).2 rfl) (hproc _ hx)
  have hqFresh : ivQ C r (m + 1) ∉ F.proc := fun hx =>
    processedAt_q_fresh_endpoint hS hend (fun hb => (hbaseQ _ hb).2 rfl) (hproc _ hx)
  have hpc : ivP C r (m + 1) ∉ extractPbCharged F none false := by
    simp only [extractPbCharged, ht, hr, insOpt, Bool.not_false, ite_true,
      Finset.mem_insert, not_or]
    refine ⟨fun he => hpFresh (he ▸ F.hp_mem), fun he => hpFresh (he ▸ F.hq_mem), ?_⟩
    intro hu
    rcases mem_insOpt.mp hu with hs | hc
    · obtain ⟨j, hj, hjm, hU⟩ := hsPrev _ hs
      exact upper_ne_p hS hj (by omega) (by omega) hU rfl
    · exact hpCh hc
  have hqc : ivQ C r (m + 1) ∉ extractPbCharged F none false := by
    simp only [extractPbCharged, ht, hr, insOpt, Bool.not_false, ite_true,
      Finset.mem_insert, not_or]
    refine ⟨fun he => hqFresh (he ▸ F.hp_mem), fun he => hqFresh (he ▸ F.hq_mem), ?_⟩
    intro hu
    rcases mem_insOpt.mp hu with hs | hc
    · obtain ⟨j, hj, hjm, hU⟩ := hsPrev _ hs
      exact upper_ne_q hS hj (by omega) (by omega) hU rfl
    · exact hqCh hc
  refine {
    pB := ivP C r (m + 1), qB := ivQ C r (m + 1), sM := none
    hpB_X := C.mem_X _, hqB_X := ivQ_mem_X C r (hS.htri (m + 1) (by omega))
    hs_eq := ?_, hr_eq := by simp [hr], ht_eq := by simp [ht], hsM_eq := rfl
    hpB_fresh := ⟨hpFresh, hpc⟩, hpB_only_pq := ?_, hpB_ext := ?_, hpB_no_closed := ?_
    hqB_fresh := ⟨?_, hqc⟩, hqB_only_qMpB := ?_, hsM_spec := by intro u hu; cases hu }
  · cases hs : F.sPrev with
    | none => simp
    | some u =>
      obtain ⟨j, hj, hjm, _⟩ := hsPrev u hs
      simp [show 2 ≤ m by omega]
  · intro x hx hd
    simpa only [hp, hq] using processedAt_p_neighbors hS hend
      (fun x hx => (hbaseP x hx).1) (hproc x hx) hd
  · have hN : unitNbs M.X (ivP C r (m + 1)) =
        {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
      have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1))
        (hS.hdeg (m + 1) (by omega) (by omega))
        (by rw [prev_intVert_succ]; exact hS.htri m (by omega))
        (hS.htri (m + 1) (by omega))).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at h
      exact h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    have hc := (Finset.mem_sdiff.mp hc).1
    rw [hN] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (hp ▸ hc)
    · exact hpEndCh hc
    · exact F.hq_not_ch (hq ▸ hc)
    · exact hqCh hc
  · refine ⟨?_, by simp [hr], by simp [ht], by simp⟩
    intro u hu
    obtain ⟨j, hj, hjm, hU⟩ := hsPrev u hu
    exact upper_not_adj_interior_p hS hj (by omega) (by omega) (by omega) hU
  · intro hu
    rcases Finset.mem_insert.mp hu with he | he
    · have hd := (ivQ_dists C r (m + 1)).1
      rw [he, dist_self] at hd
      exact zero_ne_one hd
    · exact hqFresh he
  · intro x hx hd
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inr he
    · exact Or.inl ((processedAt_q_neighbors hS hend
        (fun x hx => (hbaseQ x hx).1) (hproc x hx) hd).trans hq.symm)

/-- Standard exit of a normalized terminal singleton. Its right flank is already
paid and is absent from the extractor's open slots. -/
theorem effectiveLast_exit_std {F : RunFrontier M} {anchor P base pending : Finset Plane}
    {many prev : Bool} {dp : DP10} {endExt : ℕ}
    (S : RunExtractPbStep F many prev false false false false false)
    (pEnd : Plane) (hpX : pEnd ∈ M.X) (hpProc : pEnd ∉ S.nextFrontier.proc)
    (hpCh : pEnd ∉ S.nextFrontier.charged) (hpq : pEnd ≠ S.qB)
    (hpOnly : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpExt : (unitNbs M.X pEnd ∩ S.nextFrontier.charged).card ≤ endExt)
    (hd : AnchoredPrepay.SoundDP10Pre anchor P F base pending dp) :
    ∃ G : Frontier M,
      G.proc = insert pEnd S.nextFrontier.proc ∧
      G.charged = insert S.pB S.nextFrontier.charged ∧ G.pCur = pEnd ∧
      G.qCur = some S.qB ∧ G.sCur = none ∧
      SoundDP13 G (extractRunToFrontier many prev false false false false false endExt dp) := by
  have h := SoundDP13.extractRunToFrontier S pEnd hpX hpProc hpCh hpq
    (fun _ h => by cases h) hpOnly hpExt (fun _ h => by cases h) hd.forget
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, h⟩

/-- M1 selected-apex exit of the same normalized singleton. The existing exact
boundary-apex allowance remains an explicit geometric premise. -/
theorem effectiveLast_exit_m1In {F : RunFrontier M} {anchor P base pending : Finset Plane}
    {many prev : Bool} {dp : DP10}
    (S : RunExtractPbStep F many prev false false false false false)
    (pEnd : Plane) (hpX : pEnd ∈ M.X) (hpProc : pEnd ∉ S.nextFrontier.proc)
    (hpCh : pEnd ∉ S.nextFrontier.charged) (hpq : pEnd ≠ S.qB)
    (hpOnly : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpExt : unitNbs M.X pEnd ∩ S.nextFrontier.charged = ∅)
    (hqOnly : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (hqDist : dist S.qB pEnd = 1)
    (hqClosed : (∀ u, F.sPrev = some u → dist S.qB u ≠ 1) ∧
      (∀ u, F.rCur = some u → dist S.qB u ≠ 1) ∧
      (∀ u, F.tPrev = some u → dist S.qB u ≠ 1))
    (hqExt : (unitNbs M.X S.qB ∩ F.charged).card ≤ 2)
    (hd : AnchoredPrepay.SoundDP10Pre anchor P F base pending dp) :
    ∃ G : M1InFrontier M,
      G.proc = insert S.qB (insert pEnd S.nextFrontier.proc) ∧
      G.charged = insert S.pB S.nextFrontier.charged ∧ G.pCur = pEnd ∧ G.qSel = S.qB ∧
      SoundM1In G (extractRunToM1In many prev false false false false dp) := by
  have hs : S.sM = none := by
    cases he : S.sM with
    | none => rfl
    | some u => have h := S.hsM_eq; simp [he] at h
  have h := SoundM1In.extractRunToM1In S pEnd hpX hpProc hpCh hpq hpOnly hpExt
    hqOnly hqDist hqClosed (fun _ u hu => by rw [hs] at hu; cases hu)
    (fun _ => by simpa only [hs, insOpt] using hqExt) hd.forget
  exact ⟨_, rfl, rfl, rfl, rfl, h⟩

/-- The normalized singleton terminal layout supplies the physical extraction
step itself, with endpoint freshness and separation discharged from geometry. -/
noncomputable def RunTerminal.effectiveLast_extract (hS : CleanStrip C r)
    {anchor initialCharged : Finset Plane} {m : ℕ} {F : RunFrontier M}
    (H : RunTerminal C r anchor initialCharged m F) (E : RunEntrySeparation C r anchor initialCharged)
    (hend : m + 2 ≤ intLen C r) (hc : v10ColState C r m = .st1R) :
    RunExtractPbStep F (decide (2 ≤ m)) F.sPrev.isSome false false false false false := by
  have hnm := singleRight_not_incoming hS H.hm hend hc
  have ht : F.tPrev = none := by simp [H.ht, hc, columnMerged, hnm]
  have hr : F.rCur = none := by
    simp [H.hr, columnLeftOpen, hnm, v10LeftSlot, show m - 1 + 1 = m by have hm := H.hm; omega, hc, V10ColState.hasL]
  have hp0 := E.p (m + 1) (by have hm := H.hm; omega) (by omega)
  have hq0 := E.q (m + 1) (by have hm := H.hm; omega) (by omega)
  apply effectiveLastExtractStep hS (by have hm := H.hm; omega) hend H.hproc H.hp H.hq ht hr
  · intro u hu
    rw [H.hs] at hu
    have hh := columnRightOpen_some.mp hu
    exact ⟨m - 1, by have hm := H.hm; omega, by have hm := H.hm; omega, v10RightSlot_mem hS (by have hm := H.hm; omega) (by omega) hh.2⟩
  · exact fun x hx => ⟨hp0.2.2 x hx, fun he => hp0.1 (he ▸ hx)⟩
  · exact fun x hx => ⟨hq0.2.2 x hx, fun he => hq0.1 (he ▸ hx)⟩
  · exact (H.future_p hS E hend (by omega : m < m + 1) (by omega)).2
  · exact (H.future_q hS E hend (by omega : m < m + 1) (by omega)).2
  · exact (H.future_p hS E hend (by omega : m < m + 2) hend).2

#print axioms RunTerminal.effectiveLast_extract

#print axioms effectiveLast_exit_std
#print axioms effectiveLast_exit_m1In
#print axioms effectiveLastExtractStep
#print axioms geometricColStepWithQBudget
#print axioms geometricColStep
#print axioms geometricTerminalColStep


#print axioms pendingFrom_upper_after
#print axioms pendingFrom_subset_X
#print axioms pendingFrom_not_p
#print axioms pendingFrom_not_q
#print axioms pendingFrom_not_adj_p
#print axioms pendingFrom_not_adj_q
#print axioms pendingFrom_not_processed
#print axioms v10RouteAt_prepaid_charged

#print axioms mem_pendingFrom
#print axioms stepCol_prepay_tCur
#print axioms stepCol_prepay_tCur_grows

#print axioms pendingFrom_subset
#print axioms pendingFrom_antitone
#print axioms pendingFrom_disjoint_upper
#print axioms realizesPre_shrink_pending
#print axioms soundDP10Pre_shrink_pending
#print axioms colStep_charge_future

#print axioms v10LeftSlot_not_next
#print axioms v10RightSlot_not_prev
#print axioms openLeft_not_reserved
#print axioms later_slot_pending
#print axioms openLeft_mem_futureSlotCharges

#print axioms futureSlotCharges_subset
#print axioms futureSlotCharges_disjoint_deferred
#print axioms futureSlotCharges_disjoint_reserved
#print axioms futureSlotCharges_sound
#print axioms mem_futureSlotCharges
#print axioms charged_persists_outside_next_flanks

#print axioms processedAt_p_fresh
#print axioms processedAt_q_fresh
#print axioms processedAt_t_fresh
#print axioms processedAt_t_neighbors_deferred

#print axioms processedAt_mono
#print axioms processedAt_next
#print axioms processedAt_p_neighbors
#print axioms processedAt_q_neighbors
#print axioms processedAt_t_neighbors

#print axioms closed_merge_tail_entry_le

#print axioms mem_deferred
#print axioms chargePrepaid_preserves_uncharged

#print axioms realizesPre_chargePrepaid
#print axioms soundPool10Pre_chargePrepaid
#print axioms chargePrepaid_preserves_reserve

#print axioms merged_far_right_flank
#print axioms SpanUpperAngles.right_far_merged

#print axioms v10_init_fromM1_exact

#print axioms v10_init_fromM1_data_exact

#print axioms pay_current_left
#print axioms init_pre_from_m1_paid_left

#print axioms m1_upper_prefix_contact
#print axioms canonicalM1EntryPrefix_prepaid
#print axioms m1_first_boundary_charged_subset
#print axioms m1_first_boundary_left_discount

#print axioms paid_from_preSet
#print axioms init_m1_pre_of_entry
#print axioms init_pre_from_m1_entry
#print axioms init_pre_from_m1

#print axioms v10_init_fromFrontier_reserved

#print axioms firstLeftSlot_not_next
#print axioms firstLeftSlot_not_merged
#print axioms firstMergedReserve_ok

#print axioms firstLeft_right_distinct
#print axioms entryPending_upper
#print axioms entryPending_disjoint_left
#print axioms entryPending_right
#print axioms v10_init_fromFrontier_exact

#print axioms v10_init_fromFrontier_prepaid

#print axioms prepayFrontier_inner
#print axioms upperPending_prefix_contact
#print axioms canonicalEntryPrefix_of_preBody

#print axioms CanonicalEntryPrefix.left_contact
#print axioms canonicalInitStep
#print axioms canonicalM1InitStep

#print axioms firstLeftSlot_isSome
#print axioms firstLeftSlot_mem
#print axioms firstLeftSlot_shared
#print axioms firstLeftSlot_none_shared
#print axioms firstSlotSet_external_card
#print axioms first_q_charged

/-- A physical column following a triple-upper first column requires its retained incoming
left point to avoid the outgoing merged apex. Membership in the upper set alone is weaker. -/
theorem triple_first_retained_flank_nonadjacent {F : RunFrontier M}
    {baseProc pending : Finset Plane} {p : RunColParams} {u : Plane}
    (S : PrefixPrepay.ColStep F baseProc pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (h3 : p.stKm1Is3 = true) (hr : F.rCur = some u)
    (ht : S.tCur = some (mergedApex C r 1)) : dist (mergedApex C r 1) u ≠ 1 :=
  (S.hrCur_not_pKqK u hr).2.2 h3 _ ht

#print axioms SharedEntry.upper
#print axioms SharedEntry.none_of_not_two
#print axioms SharedEntry.canonical
#print axioms SharedEntry.not_merged_point
#print axioms SharedEntry.not_zero
#print axioms SharedEntry.not_single_right
#print axioms SharedEntry.left_of_two_merged
#print axioms triple_first_retained_flank_nonadjacent

#print axioms effectivePrefix_initial_transition
#print axioms effectivePrefix_memory_transition
#print axioms v10_effective_state_eq
#print axioms v10_effective_trace
#print axioms v10_effective_state_budget
#print axioms v10_effective_table_edge

#print axioms effectiveFirst_ne_left
#print axioms effectivePrefix_total
#print axioms effectivePrefix_normalize
#print axioms effectivePrefix_init
#print axioms effectivePrefix_initial_branches
#print axioms effectivePrefix_initial_compatible
#print axioms effectivePrefix_initial_advance
#print axioms effectivePrefix_memory_branches
#print axioms effectivePrefix_memory_compatible
#print axioms effectivePrefix_memory_advance
#print axioms v10_effective_raw_total
#print axioms v10_effective_raw_concavity
#print axioms v10_effective_raw_budget

#print axioms mergedProvenance_none
#print axioms mergedProvenance_next

#print axioms init_pre_of_entry
#print axioms init_pre_from_frontier_values
#print axioms init_pre_from_frontier

#print axioms soundM1Out_prepayFrontier
#print axioms soundPoolM1Out_prepayFrontier

#print axioms soundDP13_prepayFrontier
#print axioms soundPool13_prepayFrontier

#print axioms old_flank_contact_entry_le
#print axioms old_flank_contact_step_sound

/-!
## Handoff boundary

* `clean_v10_exact_table_run` executes all columns through a normalized terminal column,
  starting from `RunReady`, `RunEntrySeparation`, and a sound initial table pool. It processes
  `n + 2` columns when `n + 4 ≤ intLen`; equality covers the full clean run.
* `clean_v10_exact_fromFrontier` derives the standard entry from `PreBodyStd` and
  `SharedEntry`, using only initial-pool domination and frozen-table coverage/closure checks.
* `RunReady.finish_frozen` includes ordinary termination, left-star lookahead removal,
  and `.st1R` to `.st1X` terminal normalization. The latter restores prefix-prepaid contacts
  before charging the singleton with external budget one.
* `RunTerminal` exports canonical slots, processed-set origin, charged-set origin, and exact
  merged-apex provenance. Its charge-origin statement is an upper bound, not complement
  coverage or a closed-vertex coverage invariant.
* `RunTerminal.effectiveLast_extract` constructs the singleton's physical extraction step;
  `effectiveLast_exit_std` and `effectiveLast_exit_m1In` give local soundness transports.
  One-column payment transports are `effectiveLast_init_std` and `effectiveLast_init_m1`.
* Remaining downstream work: preserve complement/closed-vertex coverage and arbitrary
  geometric reservations through the chosen run, connect M1 entry (including its inserted
  boundary apex) to the induction's anchored ledger, assemble general endpoint exits and
  `WinInv2` steps, and compose checked tail refutations. No full window-step or single-interval
  refutation theorem is claimed by this module.
-/

#print axioms v10_init_fromFrontier_ready
#print axioms clean_v10_exact_interior_run
#print axioms clean_v10_exact_interior_fromFrontier
#print axioms RunReady.finish_frozen
#print axioms clean_v10_exact_table_run
#print axioms clean_v10_exact_fromFrontier
#print axioms clean_v10_effectiveLast_table_step
#print axioms RunTerminal.provenance
#print axioms RunTerminal.effectiveLast_extract
#print axioms effectiveLast_init_std
#print axioms effectiveLast_init_m1
#print axioms effectiveLast_exit_std
#print axioms effectiveLast_exit_m1In

end Erdos1066.Lower19_72.OuterV10ExecRun
