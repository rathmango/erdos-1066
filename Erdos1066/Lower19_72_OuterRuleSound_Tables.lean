module

public import Erdos1066.Lower19_72_OuterClassify
public import Erdos1066.Lower19_72_CertData
public import Erdos1066.Lower19_72_CertData_Meta
public import Erdos1066.Lower19_72_CertChord
public import Erdos1066.Lower19_72_CertRule_Paths
public import Erdos1066.Lower19_72_CertRule

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
# Step 5b (Part 1): Verified Metadata, `legalOut`, Canonical Lift, and Rule Bounds

Bridges the pure-kernel `CertData` / `CertDataMeta` tables (`N_lift = 510`, `R_cert = 16607`)
to the certificate-independent classification interface in `OuterClassifyGeom`:
- `cert_V10TablesAgree`
- `cert_V10LegalOutComplete`
- `cert_canonOfLift_eq`
- `cert_rule_ok` and `cert_rule_nodes_lt`
-/

namespace Erdos1066.Lower19_72.OuterRuleSound

open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertDataMeta
open Erdos1066.Lower19_72.OuterClassifyGeom

/-- Exact constructor-for-constructor translation from `CertDataMeta.FlankMeta` to `V10FlankMeta`. -/
def toV10FlankMeta : FlankMeta → V10FlankMeta
  | .none => .none
  | .plain => .plain
  | .oneTau c => .oneTau c
  | .twoTau c => .twoTau c
  | .m1 brk t1 => .m1 brk t1

/-- Exact field-for-field translation from `CertDataMeta.NodeMeta` to `V10NodeMeta`. -/
def toV10NodeMeta (m : NodeMeta) : V10NodeMeta :=
  { geomId := m.geomId
    canonId := m.canonId
    leftAnc := m.leftAnc
    rightAnc := m.rightAnc
    isM1 := m.isM1
    isSink := m.isSink
    W_lo := m.W_lo
    hiT_delta := m.hiT_delta
    bLo := m.bLo
    bHi := m.bHi
    rhoL := m.rhoL
    rhoR := m.rhoR
    flL := toV10FlankMeta m.flL
    flR := toV10FlankMeta m.flR
    teLo := m.teLo
    teHi := m.teHi
    dMin := m.dMin
    t0 := m.t0
    tL := m.tL
    hasT := m.hasT }

@[simp]
theorem toV10NodeMeta_geom (m : NodeMeta) :
    (toV10NodeMeta m).geom = m.geom :=
  rfl

/-- Single-pass `O(510)` kernel check that `CertDataMeta.nodeMeta` agrees with `v10ExpectedRows`. -/
def checkMetaList : Nat → List V10NodeMeta → Bool
  | _, [] => true
  | idx, row :: tl =>
    decide (toV10NodeMeta (nodeMeta idx) = row) && checkMetaList (idx + 1) tl

theorem checkMetaList_sound :
    ∀ (idx : Nat) (rows : List V10NodeMeta) (d : V10NodeMeta),
      checkMetaList idx rows = true →
      ∀ k < rows.length, toV10NodeMeta (nodeMeta (idx + k)) = rows.getD k d
  | _, [], _, _, k, hk => by simp at hk
  | idx, row :: tl, d, h, 0, _ => by
    simp only [checkMetaList, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [List.getD] using h.1
  | idx, row :: tl, d, h, k + 1, hk => by
    simp only [checkMetaList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := checkMetaList_sound (idx + 1) tl d h.2 k (by simpa using hk)
    rw [show idx + 1 + k = idx + (k + 1) by omega] at ih
    simpa [List.getD] using ih

theorem cert_metaList_chk : checkMetaList 0 v10ExpectedRows = true := by
  rfl

theorem toV10NodeMeta_eq_expected {i : Nat} (hi : i < 510) :
    toV10NodeMeta (nodeMeta i) = V10ExpectedMeta i := by
  unfold V10ExpectedMeta
  have hlen : i < v10ExpectedRows.length := by
    rw [v10ExpectedRows_length]; exact hi
  have h := checkMetaList_sound 0 v10ExpectedRows
    ⟨0, 0, 0, 0, false, true, -900, 0, 0, 0, 0, 0, .none, .none, 0, 0, 1, false, false, false⟩
    cert_metaList_chk i hlen
  simpa using h

theorem v10ExpectedEdge_toV10NodeMeta (mi mj : NodeMeta) (em : Nat) :
    v10ExpectedEdge (toV10NodeMeta mi) (toV10NodeMeta mj) em = expectedEdge mi mj em := by
  unfold v10ExpectedEdge expectedEdge toV10NodeMeta
  dsimp only
  cases mi.flR <;> cases mj.flL <;> rfl

theorem expectedEdge_some_em_le_two {mi mj : NodeMeta} {em : Nat} {we : Int}
    (h : expectedEdge mi mj em = some we) : em ≤ 2 := by
  by_contra hgt
  have h0 : (em == 0) = false := beq_false_of_ne (by omega)
  have h1 : (em == 1) = false := beq_false_of_ne (by omega)
  have h2 : (em == 2) = false := beq_false_of_ne (by omega)
  unfold expectedEdge at h
  by_cases hm1 : (mi.isM1 && mj.isM1) = true
  · simp [hm1] at h
  · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
    cases hR : mi.flR <;> cases hL : mj.flL <;>
      simp only [hR, hL, h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;>
      ((try split_ifs at h); try cases h)

/-- `CertData` node tables agree on all `i < 510` with `OuterClassifyGeom.V10ExpectedMeta`. -/
theorem cert_V10TablesAgree :
    V10TablesAgree CertData.W_node CertData.rightAnc CertData.leftAnc
      CertData.nodeGeom CertData.isSink := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have ha := (nodeMeta_agrees hi).1
    have hm := toV10NodeMeta_eq_expected hi
    rw [ha, ← hm]; rfl
  · intro i hi
    have ha := (nodeMeta_agrees hi).2.1
    have hm := toV10NodeMeta_eq_expected hi
    rw [ha, ← hm]; rfl
  · intro i hi
    have ha := (nodeMeta_agrees hi).2.2.1
    have hm := toV10NodeMeta_eq_expected hi
    rw [ha, ← hm]; rfl
  · intro i hi
    have ha := (nodeMeta_agrees hi).2.2.2.2.1
    have hm := toV10NodeMeta_eq_expected hi
    rw [ha, ← hm]; rfl
  · intro i hi
    have ha := (nodeMeta_agrees hi).2.2.2.1
    have hm := toV10NodeMeta_eq_expected hi
    rw [ha, ← hm]; rfl

/-- `CertData.legalOut` contains every expected lifted edge across `Fin 510 × Fin 510`. -/
theorem cert_V10LegalOutComplete : V10LegalOutComplete CertData.legalOut := by
  intro i hi j hj em we hexp
  rw [← toV10NodeMeta_eq_expected hi, ← toV10NodeMeta_eq_expected hj,
    v10ExpectedEdge_toV10NodeMeta] at hexp
  exact legalOut_complete_of_meta hi hj (expectedEdge_some_em_le_two hexp) hexp

/-- `CertData.canonOfLift` matches `OuterClassifyGeom.v10DPCanon` on all `i < 510`. -/
theorem cert_canonOfLift_eq {i : Nat} (hi : i < 510) :
    CertData.canonOfLift i = v10DPCanon i := by
  have ha := (nodeMeta_agrees hi).2.2.2.2.2.2
  have hm := congrArg V10NodeMeta.canonId (toV10NodeMeta_eq_expected hi)
  unfold v10DPCanon
  exact ha.trans hm

/-- Every rule in `CertData.ruleGet` has `la ≤ 1`, `ra ≤ 1`, and zero sink nodes. -/
theorem cert_rule_ok {rid : Nat} {rule : RuleSpec} (hget : CertData.ruleGet rid = some rule) :
    rule.la ≤ 1 ∧ rule.ra ≤ 1 ∧ ∀ n ∈ rule.nodes, CertData.isSink n = false :=
  CertData.hrule_la_ra_nosink hget

theorem cert_rule_nodes_lt_chk :
    CertData.ruleTrieAll (fun r =>
      decide (1 ≤ r.nodes.length) &&
      decide (r.ems.length + 1 = r.nodes.length) &&
      r.nodes.all (fun n => decide (n < 510)) &&
      r.ems.all (fun em => decide (em ≤ 2))) CertData.ruleTrie = true := by
  rfl

/-- Every rule in `CertData.ruleGet` has nonempty nodes `< 510` and matching `ems` `≤ 2`. -/
theorem cert_rule_nodes_lt {rid : Nat} {rule : RuleSpec}
    (hget : CertData.ruleGet rid = some rule) :
    1 ≤ rule.nodes.length ∧
    rule.ems.length + 1 = rule.nodes.length ∧
    (∀ n ∈ rule.nodes, n < 510) ∧
    (∀ em ∈ rule.ems, em ≤ 2) := by
  have hlt := CertData.ruleGet_lt hget
  unfold CertData.ruleGet at hget
  rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)] at hget
  have h := CertData.ruleTrieAll_sound cert_rule_nodes_lt_chk hget
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Erdos1066.Lower19_72.OuterRuleSound
