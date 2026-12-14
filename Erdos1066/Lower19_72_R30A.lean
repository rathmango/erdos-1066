module

public import Erdos1066.Lower19_72_R30Base

@[expose] public section

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterClassifyGeom

open Erdos1066.Lower19_72
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
open G3b OuterRuleSound
namespace R30
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}
abbrev S : List ℕ := [352,353,354,355,357,359,361]

theorem m5i_not_clean (hf : IntervalNodeFamily C r .m5i) : ¬ CleanStrip C r := by
  intro hc
  cases hf with
  | m5i _ c _ _ h5 _ =>
    have h4 := hc.hdeg (c.val + 1) (by omega) (by omega)
    exact (by decide : (4 : ℕ) ≠ 5) (h4.symm.trans h5.1)

theorem mnti_not_clean (hf : IntervalNodeFamily C r .mnti) : ¬ CleanStrip C r := by
  intro hc
  cases hf with
  | mnti _ e _ _ _ hn => exact hn.1 (hc.htri e.val e.isLt)

theorem corner_of_body {c : ℕ} (hb : BodyB C r c) (hs : c ∈ S) : CornerSem C r c := by
  rcases hb with h | h | ⟨a,h,_⟩ | ⟨a,h,_⟩ | ⟨a,b,_,_,h,_⟩ |
    ⟨a,b,_,h,_⟩ | ⟨a,_,h,_⟩ | ⟨a,b,_,h,_⟩ | ⟨a,b,_,h,_⟩ |
    ⟨a,b,_,_,_,h,_⟩ | ⟨a,b,d,_,_,_,_,h,_⟩ | h
  · exact False.elim ((by decide : 0 ∉ S) (h.1 ▸ hs))
  · have he := h.1
    unfold cleanH0Canon at he
    split at he <;> cases he <;> exfalso <;> revert hs <;> decide
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> cases b <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> cases b <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> cases b <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> cases b <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> cases b <;> decide)).1 hs)
  · exact False.elim ((v10Lookup_spec (P := fun i => i ∉ S) (Q := fun _ _ => True) h
      (by cases a <;> cases b <;> cases d <;> decide)).1 hs)
  · exact h.2

theorem full_of_nonclean {n : ℕ} (hc : ¬ CleanStrip C r) (h : SemB C r n) : FullSem C r n := by
  refine ⟨h, fun hns hs => ⟨?_, fun hc' => (hc hc').elim⟩⟩
  have hnm : (V10ExpectedMeta n).isM1 = false := by
    cases hm : (V10ExpectedMeta n).isM1 with
    | false => rfl
    | true =>
      have hr := meta_all_of_rows metaChkDirect_all h.1
      simp only [metaChkDirect, hm, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hr
      unfold v10DPCanon at hs
      rcases hr with (e|e)|e <;> rw [e] at hs <;> revert hs <;> decide
  have hh := h.2
  simp only [hnm, hns, Bool.false_eq_true, ↓reduceIte] at hh
  exact corner_of_body hh.2 hs

private theorem classifyFull (hc : ¬ CleanStrip C r)
    (h : (∃ q : V10ClassRecord, RealG C r q ∧ SemB C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r) :
    ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId := by
  rcases h with ⟨q, hq, hsem⟩ | hr
  · exact ⟨q, hq, full_of_nonclean hc hsem⟩
  · exact (OuterClassify.not_singleIntervalRefutedStrict C r
      ⟨hr, fun hS => (hc hS).elim⟩).elim

theorem classify5Full (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId :=
  classifyFull (m5i_not_clean hfam) (classify5B hfam hT)

theorem classify5Full_or (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId) ∨ SingleIntervalRefuted C r :=
  Or.inl (classify5Full hfam hT)

theorem classifyNtFull (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId :=
  classifyFull (mnti_not_clean hfam) (classifyNtB hfam hT)

theorem classifyNtFull_or (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId) ∨ SingleIntervalRefuted C r :=
  Or.inl (classifyNtFull hfam hT)

theorem old_off {n : ℕ} (h : SemB C r n) (ho : v10DPCanon n ∉ S) :
    NodeSemanticsV10V2 C r n := by
  refine ⟨h.1, ?_⟩
  have hh := h.2
  split at hh <;> rename_i hm
  · rw [ite_eq_left hm]; exact hh
  rw [ite_eq_right hm]
  split at hh <;> rename_i hs
  · rw [ite_eq_left hs]; exact hh
  rw [ite_eq_right hs]
  refine ⟨hh.1, ?_⟩
  have hb := hh.2
  unfold BodyB at hb
  unfold V10CanonBodyV2
  simp only [show (v10DPCanon n ∈ ([352,353,354,355,357,359,361] : List ℕ)) = False
    from eq_false ho, false_and, or_false] at hb ⊢
  exact hb
end R30
