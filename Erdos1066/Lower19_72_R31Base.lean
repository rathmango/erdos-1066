module

public import Erdos1066.Lower19_72_R31B
public import Erdos1066.Lower19_72_R30B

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
namespace R31
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

open R30
/-- The two clean situations that require a dedicated canonical construction. -/
def Special (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  CleanStrip C r ∧ 3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
  ((∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3) ∨
    (v10RawState C r (intLen C r - 3)).total = 3)

theorem trivialCanon (hn : ¬ Special C r) (hs : CleanStrip C r) (hd : 3 ≤ intLen C r)
    (ht : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) (cid : ℕ) : S3Canon C r cid :=
  fun _ => ⟨fun _ ht3 => (hn ⟨hs, hd, ht, Or.inr ht3⟩).elim,
    fun hx => (hn ⟨hs, hd, ht, Or.inl hx⟩).elim⟩

theorem s3_of_v2body {c : ℕ} (hb : V10CanonBodyV2 C r c) (hs : c ∈ S) : S3HiSem C r c := by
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


/-- Transfer the clean alternatives only. In the two corner alternatives reclassify
    under the supplied strict turn bound, because the old right flank has a different cutoff. -/
theorem s3Fallback (hn : ¬ Special C r) {cid : ℕ} (h : S3HiSem C r cid) :
    (CornerSem C r cid ∧ S3Canon C r cid) ∨ Result C r := by
  obtain ⟨ht, hl, hr, hcases⟩ := h
  rcases hcases with ha | hb | h5 | hnt
  · exact Or.inl ⟨⟨ht, hl, hr, Or.inl ha⟩, trivialCanon hn ha.1 ha.2.1 ht cid⟩
  · exact Or.inl ⟨⟨ht, hl, hr, Or.inr (Or.inl hb)⟩, trivialCanon hn hb.1 hb.2.1 ht cid⟩
  · exact Or.inr (classify5Full h5.1 ht)
  · exact Or.inr (classifyNtFull hnt.1 ht)

/-- All tests and transfers here refer to the record *after* the upgrade. -/
theorem afterUpgrade (hn : ¬ Special C r) (hm : ¬ IsM1Edge C r) {q : V10ClassRecord}
    (hq : RealG C r q) (h : NodeSemanticsV10V2 C r q.cls.nodeId) : Result C r := by
  obtain ⟨hlt, hh⟩ := h
  by_cases hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = true
  · rw [ite_eq_left hm1] at hh
    exact (hm hh.1).elim
  rw [ite_eq_right hm1] at hh
  by_cases hsk : (V10ExpectedMeta q.cls.nodeId).isSink = true
  · refine ⟨q, hq, ⟨hlt, ?_⟩, fun hns => by simp [hsk] at hns⟩
    rw [ite_eq_right hm1]
    rw [ite_eq_left hsk] at hh ⊢
    exact hh
  rw [ite_eq_right hsk] at hh
  obtain ⟨hg, hb⟩ := hh
  have keep (hbody : BodyB C r (v10DPCanon q.cls.nodeId))
      (hsel : Selected C r q.cls.nodeId) : Result C r := by
    refine ⟨q, hq, ⟨hlt, ?_⟩, hsel⟩
    rw [ite_eq_right hm1, ite_eq_right hsk]
    exact ⟨hg, hbody⟩
  by_cases hs : v10DPCanon q.cls.nodeId ∈ S
  · rcases s3Fallback hn (s3_of_v2body hb hs) with ⟨hc, hcanon⟩ | done
    · exact keep
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hs, hc⟩))))))))))) (fun _ _ => ⟨hc, hcanon⟩)
    · exact done
  · apply keep _ (fun _ hin => (hs hin).elim)
    unfold V10CanonBodyV2 at hb
    unfold BodyB
    simp only [show (v10DPCanon q.cls.nodeId ∈ ([352,353,354,355,357,359,361] : List ℕ)) = False
      from eq_false hs, false_and, or_false] at hb ⊢
    exact hb

theorem fallback (hn : ¬ Special C r) (hm : ¬ IsM1Edge C r) : Result C r := by
  rcases exists_nonM1_v10_recordG hm with ⟨q, hq⟩ | hbad
  · rcases upgrade_nonM1_v10_record_v2G hq with ⟨q', hq', hnode⟩ | hbad
    · exact afterUpgrade hn hm hq' hnode
    · exact (OuterClassify.not_ch2BRm2AgeLt2Close C r hbad).elim
  · exact (OuterClassify.not_singleIntervalRefutedStrict C r hbad).elim

theorem base (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ¬ IsM1Edge C r → ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId := by
  intro hm
  by_cases hspecial : Special C r
  · obtain ⟨hS, hD, hT, hcase⟩ := hspecial
    by_cases hx : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3
    · exact anchored hS hD hT hx
    · exact totalThree hS hD hT (fun m hlt h3 => hx ⟨m, hlt, h3⟩) (hcase.resolve_left hx)
  · exact fallback hspecial hm

theorem assignment : G3b.AssignmentB := G3b.assembleB base

theorem exactGeom : R30.OnS → G3bRoute.ExactGeom :=
  fun h => G3bRoute.exactGeom_of_base_and_steps base (R30.residual.mpr h)


end R31
