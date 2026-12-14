module

public import Erdos1066.Lower19_72_OuterGeomBridge
public import Erdos1066.Lower19_72_OuterCertFast

@[expose] public section

/-!
# End-to-End Fast-Certificate & Rule-Refutation Master Driver (`19 / 72`)

Zero-`sorry`, zero-`native_decide` master wiring layer connecting:
1. **`checkRulePathDirect` & `ruleDirectWitness_refutes`:**
   Specializes `OuterPrefixDAG` cleanly to our `100%`-sound `la, ra ∈ {0 (none), 1 (tri4)}`
   rule set (`ZERO` unbounded `m1` anchors!), combining `OuterRunFix.windowChordFree_of_ruleChordCert`,
   `OuterCertRunner.outer_initStart_{none,tri4}_cov`, `OuterCertRunner.outer_closeJunc_none`, and
   `OuterPreSwap.outer_closeJunc_tri4_no2hop`!
2. **`selfCert_lower_19_72_of_fastCert`:**
   Composes `OuterCertVerifier.selfCert_lower_19_72` + `OuterCertFast.checkStateSorted_sound` +
   `ruleDirectWitness_refutes` so that `Lower19_72_Main.lean` needs ONLY:
   - Pure-kernel `by rfl` checks of the generated certificate shards, and
   - The per-interval geometric classifier (`OuterClassify.lean`)!
-/

namespace Erdos1066.Lower19_72.OuterWindowRefute

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterCertFast

/-! ## Section 1: Direct `la, ra ∈ {0, 1}` Prefix-DAG Rule Checker & Refutation -/

/-- Pure-kernel rule path verifier for `rule.la, rule.ra ∈ {0, 1}` (no `m1` anchor):
checks `la ≤ 1`, `ra ≤ 1`, initial pool domination from `initStartPool rule.la (nodeT0 n0)`,
every `edgeOK` transition along `rule.nodes`/`rule.ems`, and `closeJuncPoolNonNeg` at `rule.ra`! -/
def checkRulePathDirect
    (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    (rule : RuleSpec) (pids : List Nat) : Bool :=
  decide (rule.la ≤ 1) && decide (rule.ra ≤ 1) &&
  match rule.nodes, pids with
  | n0 :: _, p0 :: prest =>
    let init := initStartPool rule.la (nodeT0 n0)
    let st0 := poolGet p0
    let stLast := poolGet ((p0 :: prest).getLast (by simp))
    juncPoolLeBool st0.1 (.std init.1) &&
    decide (st0.2 = init.2) &&
    checkPoolPathAux edgeOK rule.nodes rule.ems (p0 :: prest) 0 true &&
    closeJuncPoolNonNeg stLast.1 stLast.2 rule.ra
  | _, _ => false

/-- **Direct Rule-Refutation Theorem (`ruleDirectWitness_refutes`):**
Refutes any occurring rule `rule : RuleSpec` (`rule.la, rule.ra ≤ 1`) from:
- pure-kernel `checkRuleChordCert nodeGeom rule certs = true`,
- pure-kernel `checkRulePathDirect nodeT0 poolGet edgeOK rule pids = true`,
- geometric interval matches `hmatch`,
- `hinit` (initializing `JuncCov` + `SoundJuncPool` + step invariant `Inv 0` at `r0`),
- `hstep` (advancing `(JuncCov, SoundJuncPool, Inv)` across each `edgeOK` interval step under `WindowChordFree`),
- `hclose` (closing `(JuncCov, SoundJuncPool, Inv k)` at `rule.ra ∈ {0, 1}` under `WindowChordFree`!). -/
theorem ruleDirectWitness_refutes {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) I emSeq rightAnc leftAnc rEnd rule)
    (certs : List PairCert) (pids : List Nat)
    (hchord_chk : checkRuleChordCert nodeGeom rule certs = true)
    (hpath_chk : checkRulePathDirect nodeT0 poolGet edgeOK rule pids = true)
    (hmatch : ∀ t (ht : t < rule.nodes.length),
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      IntervalMatchesGeom C (nodeGeom (rule.nodes[t]'ht)) (cycShift (numIntervals_pos C) r0 t))
    (hla_tri :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      rule.la = 1 → isTriEdge M.X C (C.poly.prev (deg3Idx C r0)))
    (hra_tri :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      rule.ra = 1 → isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length)))
    (Inv : Nat → JuncFrontier M → Prop)
    (hinit :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
      let i₀ := if rule.la = 1 then C.poly.prev (deg3Idx C r0) else deg3Idx C r0
      let off : Nat → Nat :=
        if rule.la = 1 then
          fun m => match m with
            | 0 => 0
            | m' + 1 => if m' ≤ rule.nodes.length then 1 + winOff C r0 m' else 2 + winOff C r0 rule.nodes.length
        else
          fun m => if m ≤ rule.nodes.length then winOff C r0 m else 1 + winOff C r0 rule.nodes.length
      let n0 := rule.nodes.getD 0 0
      let init := initStartPool rule.la (nodeT0 n0)
      WindowChordFree C i₀ off blocks →
      ∃ F0 : JuncFrontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) init.2 F0 ∧
        SoundJuncPool F0 (.std init.1) ∧
        Inv 0 F0)
    (hstep :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
      let i₀ := if rule.la = 1 then C.poly.prev (deg3Idx C r0) else deg3Idx C r0
      let off : Nat → Nat :=
        if rule.la = 1 then
          fun m => match m with
            | 0 => 0
            | m' + 1 => if m' ≤ rule.nodes.length then 1 + winOff C r0 m' else 2 + winOff C r0 rule.nodes.length
        else
          fun m => if m ≤ rule.nodes.length then winOff C r0 m else 1 + winOff C r0 rule.nodes.length
      WindowChordFree C i₀ off blocks →
      ∀ (t : Nat) (ht : t < rule.nodes.length) (pid_in pid_out : Nat)
        (em_in em_out : Nat) (is_first : Bool) (F : JuncFrontier M),
        edgeOK pid_in (rule.nodes[t]'ht) em_in em_out is_first pid_out = true →
        (is_first = true → t = 0) →
        (is_first = false → em_in = emSeq (cycShift (numIntervals_pos C) r0 (t - 1))) →
        (t + 1 < rule.nodes.length → em_out = emSeq (cycShift (numIntervals_pos C) r0 t)) →
        (t + 1 = rule.nodes.length → em_out = 0) →
        I (cycShift (numIntervals_pos C) r0 t) = rule.nodes[t]'ht →
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (poolGet pid_in).2 F →
        SoundJuncPool F (poolGet pid_in).1 →
        Inv t F →
        ∃ F' : JuncFrontier M,
          JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (poolGet pid_out).2 F' ∧
          SoundJuncPool F' (poolGet pid_out).1 ∧
          Inv (t + 1) F')
    (hclose :
      let r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd
      let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
      let i₀ := if rule.la = 1 then C.poly.prev (deg3Idx C r0) else deg3Idx C r0
      let off : Nat → Nat :=
        if rule.la = 1 then
          fun m => match m with
            | 0 => 0
            | m' + 1 => if m' ≤ rule.nodes.length then 1 + winOff C r0 m' else 2 + winOff C r0 rule.nodes.length
        else
          fun m => if m ≤ rule.nodes.length then winOff C r0 m else 1 + winOff C r0 rule.nodes.length
      WindowChordFree C i₀ off blocks →
      ∀ (Fk : JuncFrontier M) (P_end : JuncPool) (tL_end : Bool),
        closeJuncPoolNonNeg P_end tL_end rule.ra = true →
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length)) tL_end Fk →
        SoundJuncPool Fk P_end →
        Inv rule.nodes.length Fk →
        False) :
    False := by
  rcases rule with ⟨la, rnodes, rems, ra⟩
  dsimp only at hocc hchord_chk hpath_chk hmatch hla_tri hra_tri hinit hstep hclose
  have hcf :
      WindowChordFree C
        (if la = 1 then C.poly.prev (deg3Idx C (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd))
         else deg3Idx C (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd))
        (if la = 1 then
          fun m => match m with
            | 0 => 0
            | m' + 1 => if m' ≤ rnodes.length then 1 + winOff C (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd) m'
              else 2 + winOff C (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd) rnodes.length
        else
          fun m => if m ≤ rnodes.length then winOff C (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd) m
            else 1 + winOff C (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd) rnodes.length)
        (ruleBlocks nodeGeom la ra rnodes) :=
    fun {_ _} hij hj {_ _ _ _} hx hy hnm =>
      windowChordFree_of_ruleChordCert C nodeGeom
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rnodes.length - 1) rEnd)
        ⟨la, rnodes, rems, ra⟩ certs hocc.1 hchord_chk hmatch hla_tri hra_tri hij hj hx hy hnm
  have hinit' := hinit hcf
  have hstep' := hstep hcf
  have hclose' := hclose hcf
  clear hcf hinit hstep hclose
  rcases rnodes with _ | ⟨n0, nrest⟩
  · have := hocc.1; simp at this
  · rcases pids with _ | ⟨p0, prest⟩
    · simp [checkRulePathDirect] at hpath_chk
    · simp only [checkRulePathDirect, Bool.and_eq_true, decide_eq_true_eq] at hpath_chk
      obtain ⟨⟨_hla_le, _hra_le⟩, ⟨⟨⟨hle0, htL0⟩, hpath⟩, hclose_chk⟩⟩ := hpath_chk
      obtain ⟨_h1, _he, hplen, hsteps⟩ :=
        checkPoolPathAux_sound edgeOK (n0 :: nrest) rems (p0 :: prest) 0 true hpath
      set k := (n0 :: nrest).length
      set r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (k - 1) rEnd
      let pidAt : Nat → Nat := fun t => (p0 :: prest).getD t 0
      have hreach : ∀ t ≤ k, ∃ F : JuncFrontier M,
          JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (poolGet (pidAt t)).2 F ∧
          SoundJuncPool F (poolGet (pidAt t)).1 ∧
          Inv t F := by
        intro t
        induction t with
        | zero =>
          intro _
          obtain ⟨F0, hcov0, hP0, hI0⟩ := hinit'
          refine ⟨F0, ?_, ?_, hI0⟩
          · change JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) (poolGet p0).2 F0
            rw [htL0]; simpa [r0, k] using hcov0
          · change SoundJuncPool F0 (poolGet p0).1
            exact SoundJuncPool.of_juncPoolLeBool hle0 (by simpa using hP0)
        | succ t' ih =>
          intro hle
          have ht' : t' < k := by omega
          obtain ⟨F, hcovF, hPF, hIF⟩ := ih (by omega)
          have hstep_t := hsteps t' ht'
          have hnode_eq : (n0 :: nrest).getD t' 0 = (n0 :: nrest)[t']'ht' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
          rw [hnode_eq] at hstep_t
          have hI_t : I (cycShift (numIntervals_pos C) r0 t') = (n0 :: nrest)[t']'ht' :=
            hocc.2.2.2.2.1 t' ht'
          have hem_in_eq : decide (t' = 0) = false →
              (if t' = 0 then 0 else rems.getD (t' - 1) 0) =
                emSeq (cycShift (numIntervals_pos C) r0 (t' - 1)) := by
            intro hne
            have ht0 : t' ≠ 0 := by simpa using hne
            simp only [ht0, ↓reduceIte]
            have hlt_em : t' - 1 < rems.length := by have := hocc.2.1; dsimp only at this; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_em, Option.getD_some]
            exact (hocc.2.2.2.2.2 (t' - 1) (by omega)).symm
          have hem_out_lt : t' + 1 < k →
              (if t' + 1 < k then rems.getD t' 0 else 0) =
                emSeq (cycShift (numIntervals_pos C) r0 t') := by
            intro hlt
            simp only [hlt, ↓reduceIte]
            have hlt_em : t' < rems.length := by have := hocc.2.1; dsimp only at this; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_em, Option.getD_some]
            exact (hocc.2.2.2.2.2 t' (by omega)).symm
          have hem_out_last : t' + 1 = k →
              (if t' + 1 < k then rems.getD t' 0 else 0) = 0 := by
            intro heq; simp [heq]
          exact hstep' t' ht' (pidAt t') (pidAt (t' + 1))
            (if t' = 0 then 0 else rems.getD (t' - 1) 0)
            (if t' + 1 < k then rems.getD t' 0 else 0)
            (decide (t' = 0)) F (by simpa [pidAt, Bool.and_true] using hstep_t)
            (fun h => by simpa using h) hem_in_eq hem_out_lt hem_out_last
            hI_t hcovF hPF hIF
      obtain ⟨Fk, hcovk, hPk, hIk⟩ := hreach k le_rfl
      have hlast_eq : pidAt k = (p0 :: prest).getLast (by simp) := by
        dsimp only [pidAt]
        have hlen_p : (p0 :: prest).length = k + 1 := by simpa [k] using hplen
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < (p0 :: prest).length),
            Option.getD_some, List.getLast_eq_getElem]
        congr 1; omega
      rw [hlast_eq] at hcovk hPk
      exact hclose' Fk (poolGet ((p0 :: prest).getLast (by simp))).1
        (poolGet ((p0 :: prest).getLast (by simp))).2 hclose_chk hcovk hPk hIk

/-! ## Section 2: Master End-to-End Fast-Cert Theorem (`selfCert_lower_19_72_of_fastCert`) -/

/-- **Master End-to-End `19/72` Theorem from a Fast Sorted-Prefix Certificate (`selfCert_lower_19_72_of_fastCert`):**
Plugs `OuterCertFast.checkStateSorted_sound` directly into `OuterCertVerifier.selfCert_lower_19_72`,
leaving ONLY the per-counterexample `OuterAssignment` + legal-edge + rule-avoidance obligations! -/
theorem selfCert_lower_19_72_of_fastCert
    (V N : ℕ) (hV : 0 < V)
    (rightAnc leftAnc startState stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → ℤ)
    (ruleGet : Nat → Option RuleSpec)
    (legalOut : Nat → List BaseEdge)
    (overrides : Nat → List (Nat × Nat × Nat × Nat))
    (hR_lt : ∀ n, rightAnc n < 4)
    (hstart_lt : ∀ i, i < 1023 → startState i < V)
    (hstart_inv : ∀ i, i < 1023 →
      stateNode (startState i) = i ∧ stateLen (startState i) = 0 ∧ stateHist (startState i) = 0)
    (hbase_all : ∀ i < N,
      checkBaseList V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i (legalOut i) = true)
    (hstate_all : ∀ u < V,
      stateNode u < N ∧
      checkStateSorted V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
        u (overrides u) (legalOut (stateNode u)) = true)
    (hclassify : ∀ (M : MinimalCounterexample19_72) (C : OuterBoundary M.X),
      ∃ (A : OuterAssignment M C),
        A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
        (∀ r : Fin (numIntervals C),
          ∃ e ∈ legalOut (A.I r),
            e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
        (∀ rid rule, ruleGet rid = some rule →
          ∀ rEnd, ¬ RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule)) :
    (∀ n : ℕ, (19 * n + 71) / 72 ≤ g n) ∧
    (∀ n : ℕ, 19 * n ≤ 72 * g n) ∧
    (∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)) := by
  apply selfCert_lower_19_72 V hV rightAnc leftAnc startState stateNode stateLen stateHist
    W_node phi ruleGet hstart_lt hstart_inv
  intro M C
  obtain ⟨A, hrA, hlA, hWA, hlegal, havoid⟩ := hclassify M C
  refine ⟨A, hrA, hlA, hWA, havoid, ?_⟩
  intro u hu r hnd
  obtain ⟨hsn_lt, hst_ok⟩ := hstate_all u hu
  obtain ⟨e, he_mem, hj_eq, hem_eq, hwe_eq⟩ := hlegal r
  have hbase_u := hbase_all (stateNode u) hsn_lt
  have htrans := checkStateSorted_sound hR_lt rfl hbase_u hst_ok e (by rwa [hnd])
  rw [hj_eq, hem_eq, hwe_eq] at htrans
  exact htrans

end Erdos1066.Lower19_72.OuterWindowRefute
