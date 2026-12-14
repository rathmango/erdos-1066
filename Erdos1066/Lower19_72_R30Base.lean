module

public import Erdos1066.Lower19_72_CertRule_Paths
public import Erdos1066.Lower19_72_OuterRuleSound_DirectClean

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace G3bConsumer
open Erdos1066.Lower19_72.OuterRuleSound
open Erdos1066.Lower19_72.OuterWinInv3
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
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt)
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
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.MainBridge
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterCrossJunc

def ExecB {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    (r0 : Fin (numIntervals C)) (rule : RuleSpec) : Prop :=
  WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) →
  ∀ (t : Nat) (ht : t < rule.nodes.length) (pid_in pid_out : Nat)
    (em_in em_out : Nat) (is_first : Bool) (F : JuncFrontier M),
    edgeOK pid_in (rule.nodes[t]'ht) em_in em_out is_first pid_out = true →
    is_first = (t == 0) →
    (t = 0 → em_in = 0) →
    (0 < t → em_in = emSeq (cycShift (numIntervals_pos C) r0 (t - 1))) →
    (t + 1 < rule.nodes.length → em_out = emSeq (cycShift (numIntervals_pos C) r0 t)) →
    (t + 1 = rule.nodes.length → em_out = 0) →
    I (cycShift (numIntervals_pos C) r0 t) = rule.nodes[t]'ht →
    (t = 0 → (poolGet pid_in).2 = false → rule.la = 0) →
    JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) (poolGet pid_in).2 F →
    SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F (poolGet pid_in).1 →
    WinInv3V2 C nodeGeom r0 rule pid_in em_in t F →
    ∃ F' : JuncFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 F' ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) F' (poolGet pid_out).1 ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) F'

theorem toExactConsumer {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) I emSeq rightAnc leftAnc rEnd rule)
    (pids : List Nat)
    (hpath_chk : checkRulePathDirect nodeT0 poolGet edgeOK rule pids = true)
    (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hg : RuleWindowGeom C nodeGeom
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule)
    (hla_deg : rule.la = 1 →
      (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd))))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length))))).card ≤ 4)
    (hexec : ExecB C nodeGeom I emSeq poolGet edgeOK
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule) :
    RuleExecSound3 C nodeGeom I emSeq poolGet edgeOK
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule := by
  intro hcf
  exfalso
  have hinit' := winInv3V2_init hg hcf hnodeT0 hla_deg
  have hstep' := hexec hcf
  have hclose' : ∀ (Fk : JuncFrontier M) (P_end : JuncPool) (tL_end : Bool) (pid : Nat),
      closeJuncPoolNonNeg P_end tL_end rule.ra = true →
      JuncCovV2 C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length) tL_end Fk →
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length) Fk P_end →
      WinInv3V2 C nodeGeom (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule pid 0 rule.nodes.length Fk → False :=
    fun _ _ _ _ hcl hcov hP hinv => winInv3V2_close hg hcf hra_deg hcl hcov hP hinv
  clear hcf hexec hg hla_deg hra_deg
  rcases rule with ⟨la, rnodes, rems, ra⟩
  dsimp only at hocc hpath_chk hinit' hstep' hclose'
  rcases rnodes with _ | ⟨n0, nrest⟩
  · have := hocc.1; simp at this
  · rcases pids with _ | ⟨p0, prest⟩
    · simp [checkRulePathDirect] at hpath_chk
    · simp only [checkRulePathDirect, Bool.and_eq_true, decide_eq_true_eq] at hpath_chk
      obtain ⟨⟨_hla_le, _hra_le⟩, ⟨⟨⟨hle0, htL0⟩, hpath⟩, hclose_chk⟩⟩ := hpath_chk
      obtain ⟨_h1, _he, hplen, hsteps⟩ :=
        checkPoolPathAux_sound edgeOK (n0 :: nrest) rems (p0 :: prest) 0 true hpath
      have hems_len : rems.length + 1 = (n0 :: nrest).length := by
        have := hocc.2.1; dsimp only at this; exact this
      set k := (n0 :: nrest).length
      set r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (k - 1) rEnd
      let pidAt : Nat → Nat := fun t => (p0 :: prest).getD t 0
      let emAt : Nat → Nat := fun t => if t = 0 then 0 else rems.getD (t - 1) 0
      have hreach : ∀ t ≤ k, ∃ F : JuncFrontier M,
          JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) (poolGet (pidAt t)).2 F ∧
          SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F (poolGet (pidAt t)).1 ∧
          WinInv3V2 C nodeGeom r0 ⟨la, n0 :: nrest, rems, ra⟩ (pidAt t) (emAt t) t F := by
        intro t
        induction t with
        | zero =>
          intro _
          obtain ⟨F0, hcov0, hP0, hI0⟩ := hinit' p0
          refine ⟨F0, ?_, ?_, hI0⟩
          · change JuncCovV2 C (cycShift (numIntervals_pos C) r0 0) (poolGet p0).2 F0
            rw [htL0]; simpa [r0, k] using hcov0
          · cases F0 with
            | std Fs =>
              have hs := SoundJuncPool.of_juncPoolLeBool (F := .std Fs) hle0 hP0.toSoundJuncPool
              change SoundJuncPoolV2 C _ (.std Fs) (poolGet p0).1
              cases hp : (poolGet p0).1 <;> rw [hp] at hs <;> exact hs
            | m1 _ => exact False.elim hP0
            | m1In Fmi =>
              have he := (hI0.hm1In_iff.mp ⟨Fmi,rfl⟩).1
              omega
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
          have hem_out_eq : (if t' + 1 < k then rems.getD t' 0 else 0) = emAt (t' + 1) := by
            change _ = if t' + 1 = 0 then 0 else rems.getD (t' + 1 - 1) 0
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            split_ifs with hlt
            · rfl
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hfirst_eq : (decide (t' = 0) && true) = (t' == 0) := by
            cases t' <;> rfl
          have hedge : edgeOK (pidAt t') ((n0 :: nrest)[t']'ht') (emAt t') (emAt (t' + 1))
              (t' == 0) (pidAt (t' + 1)) = true := by
            rw [← hem_out_eq, ← hfirst_eq]; exact hstep_t
          have hem_in_pos : 0 < t' → emAt t' = emSeq (cycShift (numIntervals_pos C) r0 (t' - 1)) := by
            intro hpos
            have ht0 : t' ≠ 0 := by omega
            change (if t' = 0 then 0 else rems.getD (t' - 1) 0) = _
            simp only [ht0, ↓reduceIte]
            have hlt_em : t' - 1 < rems.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_em, Option.getD_some]
            exact (hocc.2.2.2.2.2 (t' - 1) hlt_em).symm
          have hem_out_lt : t' + 1 < k → emAt (t' + 1) = emSeq (cycShift (numIntervals_pos C) r0 t') := by
            intro hlt
            rw [← hem_out_eq]
            simp only [hlt, ↓reduceIte]
            have hlt_em : t' < rems.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_em, Option.getD_some]
            exact (hocc.2.2.2.2.2 t' hlt_em).symm
          have hem_out_last : t' + 1 = k → emAt (t' + 1) = 0 := by
            intro heq
            rw [← hem_out_eq]; simp [heq]
          have hla0 : t' = 0 → (poolGet (pidAt t')).2 = false → la = 0 := by
            intro heq hfalse
            subst t'
            change (poolGet p0).2 = false at hfalse
            rw [htL0] at hfalse
            by_contra hn
            have hone : la = 1 := by omega
            simp [hone, initStartPool] at hfalse
          exact hstep' t' ht'  (pidAt t') (pidAt (t' + 1)) (emAt t') (emAt (t' + 1)) (t' == 0) F
            hedge rfl (fun h => by subst h; rfl) hem_in_pos hem_out_lt hem_out_last
            hI_t hla0 hcovF hPF hIF
      obtain ⟨Fk, hcovk, hPk, hIk⟩ := hreach k le_rfl
      have hlast_eq : pidAt k = (p0 :: prest).getLast (by simp) := by
        dsimp only [pidAt]
        have hlen_p : (p0 :: prest).length = k + 1 := by simpa [k] using hplen
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < (p0 :: prest).length),
            Option.getD_some, List.getLast_eq_getElem]
        congr 1; omega
      have hz : emAt k = 0 := by
        have hk : k = rems.length + 1 := hems_len.symm
        simp [emAt, hk, List.getD_eq_getElem?_getD]
      rw [hz] at hIk
      rw [hlast_eq] at hcovk hPk
      exact hclose' Fk (poolGet ((p0 :: prest).getLast (by simp))).1
        (poolGet ((p0 :: prest).getLast (by simp))).2 (pidAt k) hclose_chk hcovk hPk hIk


end G3bConsumer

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
set_option linter.unusedTactic false
namespace G3b

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Class id from the canonical flank bits. -/
def s3Cid (lf rf l1 r1 : Bool) : ℕ :=
  if lf && rf then 361 else if lf then 359 else if rf then 357
  else if l1 && r1 then 355 else if r1 then 354 else if l1 then 353 else 352

theorem s3Cid_mem (lf rf l1 r1 : Bool) :
    s3Cid lf rf l1 r1 ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ) := by
  cases lf <;> cases rf <;> cases l1 <;> cases r1 <;> decide

open Classical in
/-- **R\*** (Branch 1A): the label of a `st3`-free clean strip whose final raw total is `3` is the
Branch-(i) label (raw `leftFree` / `rightFree`, `V10S3Pipe2Triple` refinement). -/
noncomputable def cid1A (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  let s := v10RawState C r (intLen C r - 3)
  s3Cid (s.leftFree (intLen C r - 2)) (s.rightFree (intLen C r - 2))
    (decide (∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2))
    (decide (∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ 5 ≤ intLen C r ∧
      k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2))

open Classical in
/-- First `st3` index (column `m + 1`), `0` if there is none. -/
noncomputable def bM1 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  if h : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3 then Nat.find h else 0

noncomputable def bLag (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  if 2 ≤ bM1 C r then (v10RawState C r (bM1 C r - 2)).total else 0

noncomputable def bPrev (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  if 1 ≤ bM1 C r then (v10RawState C r (bM1 C r - 1)).total else 0

open Classical in
noncomputable def bReanc (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Bool :=
  decide (bM1 C r + 1 < intLen C r - 2 ∧ v10ColState C r (bM1 C r + 2) = .st3 ∧ bLag C r < bPrev C r)

/-- Anchor index of the compiled case-B rule. -/
noncomputable def bAnc (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  if bReanc C r then bM1 C r + 1 else bM1 C r

noncomputable def bDisj (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  if bReanc C r then bPrev C r else bLag C r

/-- Step-2 witness: the clean sub-strip after the anchor has local raw total `1`. -/
def BPost (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (sz : ℕ)
    (ctx : SubStripCtx C r (bAnc C r + 2) sz) : Prop :=
  1 ≤ sz ∧ bAnc C r + 2 + sz + 2 = intLen C r ∧
  (∀ j : Fin (sz + 1), ctx.τ j = intConc C r (bAnc C r + 2 + j.val)) ∧
  (∀ i : Fin sz, ctx.U i = v10Upper C r (bAnc C r + 2 + i.val + 1)) ∧
  (ctx.subRawState (sz - 1)).total = 1

open Classical in
/-- **B\*** flank bits: the three steps of `classify_cleanStrip_caseBG`, with the Step-1 `rf`
additionally requiring column `D - 3 ≠ st3`. -/
def BStarFlanks (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lf rf : Bool) : Prop :=
  (1 ≤ bDisj C r ∧
    lf = (decide (2 ≤ bAnc C r) && !(v10RawState C r (bAnc C r - 2)).leftBusy) ∧
    rf = (decide (bAnc C r + 2 ≤ intLen C r - 3) &&
      decide (v10ColState C r (intLen C r - 2) = .st2) &&
      !decide (v10ColState C r (intLen C r - 3) = .st3))) ∨
  (bDisj C r = 0 ∧ ∃ (sz : ℕ) (ctx : SubStripCtx C r (bAnc C r + 2) sz), BPost C r sz ctx ∧
    lf = (decide (2 ≤ bAnc C r) && decide (v10ColState C r 1 = .st2)) ∧
    rf = (ctx.subRawState (sz - 1)).rightFree sz) ∨
  (bDisj C r = 0 ∧ (¬ ∃ (sz : ℕ) (ctx : SubStripCtx C r (bAnc C r + 2) sz), BPost C r sz ctx) ∧
    (v10RawState C r (intLen C r - 3)).total = 3 ∧
    lf = (decide (2 ≤ bAnc C r) && (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2)) ∧
    rf = (decide (bAnc C r + 2 ≤ intLen C r - 3) &&
      (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2)))

open Classical in
def S3Canon1B (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  ∃ lf rf : Bool, BStarFlanks C r lf rf ∧
    cid = s3Cid lf rf (decide (4 ≤ bAnc C r ∧ L1TauAt C r))
      (decide (bAnc C r + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)))

/-- **Canonical family-8 label** (strip-only).  On the corner branches 2 / 3 `S3HiSem` already fixes
the label by equalities and iffs, so nothing is added there. -/
def S3Canon (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  CleanStrip C r →
    ((∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) →
      (v10RawState C r (intLen C r - 3)).total = 3 → cid = cid1A C r) ∧
    ((∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3) → S3Canon1B C r cid)

def CornerSem (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
  LeftAnchorOK C r ∧ RightAnchorOK C r ∧
  -- Branch 1A: Clean strip, no `.st3`
  ((CleanStrip C r ∧ 3 ≤ intLen C r ∧ (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    ∃ lf rf : Bool,
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) → lf = false ∧ rf = false) ∧
      (lf = true → LFreeAt C r) ∧
      (rf = true → RFreeAt C r (intLen C r - 3)) ∧
      ((cid = 353 ∨ cid = 355) → L1TauAt C r) ∧
      ((cid = 354 ∨ cid = 355) → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) ∧
      (((v10RawState C r (intLen C r - 3)).total = 3 ∧
        lf = (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) ∧
        rf = (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) ∧
        ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
          ((cid = 353 ∨ cid = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2) ∧
          ((cid = 354 ∨ cid = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ 5 ≤ intLen C r ∧
              k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2))) ∨
       (∃ k_b, IsTwoBangStep C r k_b ∧ cid ≠ 353 ∧ cid ≠ 354 ∧ cid ≠ 355 ∧
         ((2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total ∧
           lf = !(v10RawState C r (k_b - 2)).leftBusy ∧
           rf = (decide (k_b + 3 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2))) ∨
          ∃ (sz : ℕ) (ctx : SubStripCtx C r (k_b + 3) sz),
            1 ≤ sz ∧ (∀ j : Fin (sz + 1), ctx.τ j = intConc C r (k_b + 3 + j.val)) ∧
            (∀ i : Fin sz, ctx.U i = v10Upper C r (k_b + 3 + i.val + 1)) ∧
            (ctx.subRawState (sz - 1)).total = 1 ∧
            lf = (decide (2 ≤ k_b) && decide (v10ColState C r 1 = .st2)) ∧
            rf = (decide (k_b + 3 + sz + 2 = intLen C r) && (ctx.subRawState (sz - 1)).rightFree sz))))) ∨
  -- Branch 1B: Clean strip with anchored `.st3` (`m_anc` with optional adjacent re-anchor)
   (CleanStrip C r ∧ 3 ≤ intLen C r ∧
    ∃ (m_anc : ℕ) (lf rf : Bool), m_anc < intLen C r - 2 ∧ Col3At C r m_anc ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
        lf = false ∧ rf = false ∧
        ((cid = 353 ∨ cid = 355) ↔ 4 ≤ m_anc ∧ L1TauAt C r) ∧
        ((cid = 354 ∨ cid = 355) ↔ m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) ∧
      (lf = true → 2 ≤ m_anc ∧ LFreeAt C r) ∧
      (rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3)) ∧
      ((cid = 353 ∨ cid = 355) → 4 ≤ m_anc ∧ L1TauAt C r) ∧
      ((cid = 354 ∨ cid = 355) → m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) ∨
  -- Branch 2: Interior degree-5 corner (`m5i`) + 1 sub-strip defect
   (IntervalNodeFamily C r .m5i ∧
    ∃ (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) (lf rf : Bool),
      1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧
      OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
      (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 ∧
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
      rf = (decide (3 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4) ∧
      cid ≠ 355 ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354) →
        lf = false ∧ rf = false ∧
        (cid = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (cid = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ 3 ≤ R4 ∧
          ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∨
  -- Branch 3: Interior non-triangular edge (`mnti`) + 1 sub-strip defect
   (IntervalNodeFamily C r .mnti ∧
    ∃ (L4 R4 : ℕ) (wA wB : Plane) (totL totR : ℕ) (lf rf : Bool),
      intLen C r = L4 + R4 + 3 ∧ MntiCornerData C r L4 wA wB ∧
      totL + totR = 1 ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) ∧
      cid ≠ 355 ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354) →
        lf = false ∧ rf = false ∧
        (cid = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (cid = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧
          ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
            3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))))

def BodyB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  (cid = 0 ∧ IntervalNodeFamily C r .triD1) ∨
  (cleanH0Canon (intLen C r) = some cid ∧ CleanStrip C r ∧ 3 ≤ intLen C r ∧
    intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total = 0 ∧
    (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true ∧
    (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true ∧
    LFreeAt C r ∧ RFreeAt C r (intLen C r - 3)) ∨
  (∃ cls : H1Cls, cleanH1Canon cls (intLen C r) = some cid ∧ CleanStrip C r ∧
    3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total ≤ 1 ∧ H1ClsMatches C r cls ∧
    (cls.flL = .plain → LFreeAt C r) ∧
    (cls.flR = .plain → RFreeAt C r (intLen C r - 3)) ∧
    (cls = .L_1tau → L1TauAt C r) ∧
    (cls = .R_1tau → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))) ∨
  (∃ cls : Ch2ACls, ch2ACanon cls (intLen C r) = some cid ∧ CleanStrip C r ∧
    3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total ≤ 2 ∧ Ch2AClsMatches C r cls ∧
    Ch2ANoTwoBangDisjoint C r ∧
    (cls.flL = .plain → LFreeAt C r) ∧
    (cls.flR = .plain → RFreeAt C r (intLen C r - 3)) ∧
    ((cls = .L_d2b_1tau ∨ cls = .LR_d2b_TF ∨ cls = .LR_d2b_TT) → L1TauAt C r) ∧
    ((cls = .R_d2b_1tau ∨ cls = .LR_d2b_FT ∨ cls = .LR_d2b_TT) →
      5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))) ∨
  (∃ lf rf Lm Rm, ch2BCanon lf rf Lm Rm = some cid ∧ CleanStrip C r ∧
    intLen C r = Lm + Rm + 3 ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    Col3At C r Lm ∧ (∀ m < Lm, v10ColState C r (m + 1) ≠ .st3) ∧
    Ch2BMatchesV2 C r lf rf Lm Rm ∧
    (lf = true → 2 ≤ Lm ∧ LFreeAt C r) ∧
    (rf = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3))) ∨
  (∃ k fl n, endH2Canon k fl n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧ intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧
    EndH2Matches C r k fl n ∧
    (k.h2FlL fl = .plain → LFreeAt C r) ∧
    (k.h2FlR fl = .plain → RFreeAt C r (intLen C r - 3))) ∨
  (∃ k n, endH3SetCanon k n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧
    ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        (ctx.subRawState (k.subSz n - 1)).total ≤ 1)) ∨
  (∃ k cls n, endH3ClsCanon k cls n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧
    ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        EndH3ClsMatches C r k n ctx cls) ∧
    (k.h3FlL cls = .plain → LFreeAt C r) ∧
    (k.h3FlR cls = .plain → RFreeAt C r (intLen C r - 3)) ∧
    (k.h3FlL cls = .twoTau (-265) → H3OneTwoTauL C r) ∧
    (k.h3FlR cls = .twoTau (-265) → 5 ≤ intLen C r ∧ H3OneTwoTauR C r (intLen C r - 5))) ∨
  (∃ t0 tL k, doubleEndCanon t0 tL k = some cid ∧ DoubleEnd C r ∧
    intLen C r = k + 3 ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
    ¬ LeftAnchorOK C r ∧ ¬ RightAnchorOK C r ∧ IntervalFlags C r false t0 tL) ∨
  (∃ lf rf L4 R4 u5, m5iCanon lf rf L4 R4 = some cid ∧ IntervalNodeFamily C r .m5i ∧
    1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iH2Matches C r lf rf L4 R4 u5 ∧
    (lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) ∧
    (rf = true → (R4 = 1 ∧ Mid5LawAR C r L4 u5) ∨ (2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))) ∨
  (∃ is33 lf rf L4 R4 wA wB, mntiCanon is33 lf rf L4 R4 = some cid ∧
    IntervalNodeFamily C r .mnti ∧ intLen C r = L4 + R4 + 3 ∧
    intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧ MntiCornerData C r L4 wA wB ∧
    (is33 = true ↔ IsOnly33 C r L4 wA wB) ∧ MntiH2Matches C r lf rf L4 R4 wA wB ∧
    (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
    (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∨
  (cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ) ∧ CornerSem C r cid)

/-- Per-node geometric semantics across all 510 lifted IDs (`0..509`) with `Ch2BMatchesV2`. -/
def SemB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (nodeId : ℕ) : Prop :=
  let m := V10ExpectedMeta nodeId
  let cid := v10DPCanon nodeId
  nodeId < 510 ∧
  (if m.isM1 then
    IsM1Edge C r ∧ IntervalNodeOK C m.geom r
  else if m.isSink then
    (if nodeId = 363 then ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r
     else ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
       (m.leftAnc = 1 → LeftAnchorOK C r) ∧ (m.rightAnc = 1 → RightAnchorOK C r))
  else
    IntervalNodeOK C m.geom r ∧ BodyB C r cid)

structure FactsB (C : OuterBoundary M.X) (I em : Fin (numIntervals C) → ℕ) : Prop where
  sem : ∀ r, SemB C r (I r)
  em_le : ∀ r, em r ≤ 2
  em1 : ∀ r, em r = 1 →
    3 ≤ intLen C r ∧ ¬ IsM1Edge C r ∧ ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
    TriJunction C r ∧ CleanAt C r (intLen C r - 2) ∧
    CleanAt C (cycNext (numIntervals_pos C) r) 0 ∧
    (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩
      apexUpper C (cycNext (numIntervals_pos C) r) 0) ∧
    FlankTagV9.mergeable (V10ExpectedMeta (I r)).flR.tag
      (V10ExpectedMeta (I (cycNext (numIntervals_pos C) r))).flL.tag = true
  em2 : ∀ r, em r = 2 →
    (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧ ¬ IsM1Edge C r ∧
      m1Delta C (cycNext (numIntervals_pos C) r) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ apexUpper C r (intLen C r - 3) ∩
          cornerUpperL_gen C r (intLen C r - 3)) ∧
        (cornerUpperL_gen C r (intLen C r - 3) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
    (IsM1Edge C r ∧ ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
      m1Delta C r ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0 ∩
          cornerUpperR_gen C r) ∧
        (cornerUpperR_gen C r \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)

def AssignmentB : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut),
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ SemB C r (recOf r).cls.nodeId) ∧
      (∀ r, ¬ IsM1Edge C r → FlankGeomOK C r (recOf r)) ∧
      (∀ r, IsM1Edge C r → ∃ b : M1Band, b.In (m1Delta C r) ∧ (recOf r).cls.nodeId = m1BandId b) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) ∧
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      FactsB C A.I A.emSeq ∧
      (∀ r, (V10ExpectedMeta (A.I r)).isSink = false →
        v10DPCanon (A.I r) ∈ ([352,353,354,355,357,359,361] : List ℕ) →
        CornerSem C r (v10DPCanon (A.I r)) ∧ S3Canon C r (v10DPCanon (A.I r))) ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4))
theorem m1B {q : V10ClassRecord} (hm : IsM1Edge C r)
    (hq : V10RealizedRecord C r q) {b : M1Band} (hid : q.cls.nodeId = m1BandId b) :
    SemB C r q.cls.nodeId := by
  have hsem := m1_record_nodeSemantics hm hq hid
  unfold NodeSemanticsV10 at hsem
  unfold SemB
  cases b with
  | lo | loT6 | hi | h3 | s4 =>
    have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = true := by rw [hid]; decide
    simpa only [hm1, ↓reduceIte] using hsem
  | big =>
    have h363 : q.cls.nodeId = 363 := by rw [hid]; rfl
    have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = false := by rw [h363]; decide
    have hsk : (V10ExpectedMeta q.cls.nodeId).isSink = true := by rw [h363]; decide
    simpa only [hm1, Bool.false_eq_true, ↓reduceIte, hsk] using hsem


def Selected (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (V10ExpectedMeta n).isSink = false →
  v10DPCanon n ∈ ([352,353,354,355,357,359,361] : List ℕ) →
  CornerSem C r (v10DPCanon n) ∧ S3Canon C r (v10DPCanon n)
def FullSem (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  SemB C r n ∧ Selected C r n
theorem m1Selected {q : V10ClassRecord} {b : M1Band} (hid : q.cls.nodeId = m1BandId b) :
    Selected C r q.cls.nodeId := by
  unfold Selected
  rw [hid]
  intro _ he
  exfalso; cases b <;> revert he <;> decide
theorem twoB
    (hbase : ∀ r, ¬ IsM1Edge C r →
      ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ FullSem C r (recOf r).cls.nodeId) ∧
      (∀ r, ¬ IsM1Edge C r → FlankGeomOK C r (recOf r)) ∧
      (∀ r, IsM1Edge C r → ∃ b : M1Band, b.In (m1Delta C r) ∧ (recOf r).cls.nodeId = m1BandId b) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  let base (r : Fin (numIntervals C)) : V10ClassRecord :=
    if hn : ¬ IsM1Edge C r then Classical.choose (hbase r hn)
    else m1ClassRecord .lo 0 0 false false
  have hbaseOK (r : Fin (numIntervals C)) (hn : ¬ IsM1Edge C r) :
      RealG C r (base r) ∧ FullSem C r (base r).cls.nodeId := by
    simpa only [base, dite_eq_left hn] using Classical.choose_spec (hbase r hn)
  have hchoices (r : Fin (numIntervals C)) :
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ FullSem C r q.cls.nodeId ∧
        (¬ IsM1Edge C r → q = base r) ∧
        (IsM1Edge C r → ∃ b : M1Band, b.In (m1Delta C r) ∧ q.cls.nodeId = m1BandId b) ∧
        (IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
          (base (cycPrev (numIntervals_pos C) r)).cls
          (base (cycNext (numIntervals_pos C) r)).cls q) := by
    by_cases hm : IsM1Edge C r
    · obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
      have hl := (hbaseOK _ hnL).1.toV10RealizedRecord
      have hr := (hbaseOK _ hnR).1.toV10RealizedRecord
      obtain ⟨q, hq, hs, b, hbIn, hid⟩ := exists_m1_class_record (cycNext_cycPrev _ r) hm
        _ _ hl.ok hr.ok hl.reserves.2 hr.reserves.1
      exact ⟨q, hq, ⟨m1B hm hq hid, m1Selected hid⟩, fun hn => (hn hm).elim,
        fun _ => ⟨b, hbIn, hid⟩, fun _ => hs⟩
    · exact ⟨base r, (hbaseOK r hm).1.toV10RealizedRecord, (hbaseOK r hm).2, fun _ => rfl,
        fun hh => (hm hh).elim, fun hh => (hm hh).elim⟩
  choose recOf hc hsem he hband hs using hchoices
  have hs' (r : Fin (numIntervals C)) (hm : IsM1Edge C r) :
      M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r) := by
    obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
    rw [he _ hnL, he _ hnR]
    exact hs r hm
  exact ⟨recOf, fun r => ⟨hc r, hsem r⟩, fun r hn => by rw [he r hn]; exact (hbaseOK r hn).1.fl,
    hband, m1RawSupply_of_recordSupplies recOf hc hs', hs'⟩


theorem assembleB
    (base : ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) (r : Fin (numIntervals C)),
      ¬ IsM1Edge C r → ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId) :
    AssignmentB := by
  classical
  intro M C W_node rightAnc leftAnc nodeGeom isSink ht hRlt legalOut hcomplete
  obtain ⟨recOf, hcsem, hfl, hband, hM1, hs⟩ := twoB (C := C) (base C)
  have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
  obtain ⟨A, hAI, hAem, hAr, hAl, hAW, hleg, hwin⟩ :=
    v10_assignment_of_classified_records recOf W_node rightAnc leftAnc nodeGeom isSink
      ht hRlt (fun r => (hc r).agrees) (fun r => (hc r).ok) (fun r => (hc r).bin) hM1
      (fun r hm => (hc r).isM1Edge hm) legalOut hcomplete
  refine ⟨recOf, fun r => ⟨(hcsem r).1, (hcsem r).2.1⟩, hfl, hband, hM1, hs, A, hAI, hAem,
    hAr, hAl, hAW, ⟨fun r => by rw [hAI]; exact (hcsem r).2.1, ?_, ?_, ?_⟩,
    fun r => by rw [hAI]; exact (hcsem r).2.2, hleg, hwin⟩
  · intro r; rw [hAem]; exact emV9_le_two (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls
  · intro r he
    have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    have he' : emV9 (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls = 1 := by
      rw [hAem] at he; exact he
    obtain ⟨hA, hB, hmg, hnd⟩ := emV9_one_overlap he'
    obtain ⟨hcR, hcL⟩ := mergeable_cases hmg
    obtain ⟨n, Aσ, hRE⟩ := rExt_of_flankV9 hcR (hc r).ok.hflR
    obtain ⟨B, hLE⟩ := lExt_of_flankV9 hcL (hc (cycNext (numIntervals_pos C) r)).ok.hflL
    have hlen : intLen C r = n + 3 := hRE.1
    have hJ := triJunction_of_ext hRE hLE
    have hnm : ¬ IsM1Edge C r := fun h => by have := h.1; omega
    have hnm' : ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) := fun h =>
      h.2 (by have := hLE.1.2.2; rwa [intVert_zero] at this)
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
    refine ⟨by omega, hnm, hnm', hJ, by rw [show intLen C r - 2 = n + 1 by omega]; exact hRE.2.1,
      hLE.1, ⟨w, Finset.mem_inter.mpr ⟨(hfl r hnm).2 hw1, (hfl _ hnm').1 hw2⟩⟩, ?_⟩
    rw [hAI]; dsimp only
    rw [← (hc r).agrees.hflR, ← (hc (cycNext (numIntervals_pos C) r)).agrees.hflL]; exact hmg
  · intro r he
    have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    have he' : emV9 (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls = 2 := by
      rw [hAem] at he; exact he
    by_cases hB : (recOf (cycNext (numIntervals_pos C) r)).cls.flL.isM1 = true
    · have hcost : FlankTagV9.m1Cost (recOf r).cls.flR
          (recOf (cycNext (numIntervals_pos C) r)).cls.flL < 0 ∧
          (recOf (cycNext (numIntervals_pos C) r)).cls.m1L = false := by
        by_contra hn
        simp only [emV9, ite_eq_left hB, ite_eq_right hn] at he'
        omega
      have hm := (hc _).flank_m1.1 hB
      have hp := hs _ hm
      rw [cycPrev_cycNext] at hp
      obtain ⟨sOpt, hs1, hs2⟩ := m1BrokenAt_ext_le_one (hp.brokenL hcost.2 hcost.1)
      have hnm : ¬ IsM1Edge C r := by
        have := (m1_neighbors_nonM1 hm).1; rwa [cycPrev_cycNext] at this
      obtain ⟨bnd, hbIn, hbid⟩ := hband _ hm
      have htag : (recOf (cycNext (numIntervals_pos C) r)).cls.flL = m1BandTag bnd := by
        rw [(hc _).agrees.hflL, hbid]
        exact ((m1ClassRecord_agrees bnd 0 0 false false).hflL).symm
      refine Or.inl ⟨hm, hnm, m1Delta_le_of_band_cost hbIn (htag ▸ hcost.1), sOpt, fun s h => ?_, hs2⟩
      have := hs1 s h
      exact Finset.mem_inter.mpr ⟨(hfl r hnm).2 (Finset.mem_inter.mp this).1,
        (Finset.mem_inter.mp this).2⟩
    · by_cases hA : (recOf r).cls.flR.isM1 = true
      · have hcost : FlankTagV9.m1Cost (recOf (cycNext (numIntervals_pos C) r)).cls.flL
            (recOf r).cls.flR < 0 ∧ (recOf r).cls.m1R = false := by
          by_contra hn
          simp only [emV9, ite_eq_right hB, ite_eq_left hA, ite_eq_right hn] at he'
          omega
        have hm := (hc _).flank_m1.2 hA
        have hp := hs _ hm
        obtain ⟨sOpt, hs1, hs2⟩ := m1BrokenAt_ext_le_one (hp.brokenR hcost.2 hcost.1)
        have hnm' : ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) := (m1_neighbors_nonM1 hm).2
        obtain ⟨bnd, hbIn, hbid⟩ := hband _ hm
        have htag : (recOf r).cls.flR = m1BandTag bnd := by
          rw [(hc _).agrees.hflR, hbid]
          exact ((m1ClassRecord_agrees bnd 0 0 false false).hflR).symm
        refine Or.inr ⟨hm, hnm', m1Delta_le_of_band_cost hbIn (htag ▸ hcost.1), sOpt,
          fun s h => ?_, hs2⟩
        have := hs1 s h
        exact Finset.mem_inter.mpr ⟨(hfl _ hnm').1 (Finset.mem_inter.mp this).1,
          (Finset.mem_inter.mp this).2⟩
      · exfalso
        simp only [emV9, ite_eq_right hB, ite_eq_right hA] at he'
        split_ifs at he' <;> omega


end G3b
namespace G3bRoute
open Erdos1066.Lower19_72
open G3bConsumer G3b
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
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.CertRuleTails


open Erdos1066.Lower19_72.OuterRuleSound
structure ContextB {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (I em : Fin (numIntervals C) → ℕ)
    (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pid_in pid_out em_in em_out : ℕ) (is_first : Bool) : Prop where
  hg : RuleWindowGeom C nodeGeom r0 rule
  hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
    (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
  ht : t < rule.nodes.length
  hfirst : is_first = (t == 0)
  hem_in0 : t = 0 → em_in = 0
  hem_in : 0 < t → em_in = em (cycShift (numIntervals_pos C) r0 (t - 1))
  hem_out : t + 1 < rule.nodes.length → em_out = em (cycShift (numIntervals_pos C) r0 t)
  hem_last : t + 1 = rule.nodes.length → em_out = 0
  hI : ∀ t' (h : t' < rule.nodes.length),
    I (cycShift (numIntervals_pos C) r0 t') = rule.nodes[t']'h
  hfacts : FactsB C I em
  selected : ∀ r, Selected C r (I r)
  hgeomEq : ∀ n < 510, nodeGeom n = (V10ExpectedMeta n).geom
  hla0 : t = 0 → (poolGet pid_in).2 = false → rule.la = 0
  hnosink : ∀ n ∈ rule.nodes, (V10ExpectedMeta n).isSink = false
  heid : eid < E_edges
  hspec : edgeSpec eid =
    some (pid_in, v10DPCanon (rule.nodes[t]'ht), em_in, em_out, is_first, pid_out)


def AllSteps : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool),
    ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f →
    StepGoal C CertData.nodeGeom r0 rule t pin pout ei eo
def ExactGeom : Prop :=
    ∀ (M : MinimalCounterexample19_72) (C : OuterBoundary M.X),
      ∃ (A : OuterAssignment M C),
        A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
        (∀ r : Fin (numIntervals C),
          ∃ e ∈ legalOut (A.I r),
            e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
        (∀ rid rule, ruleGet rid = some rule →
          ∀ rEnd, RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
            RuleWindowGeom C nodeGeom
              (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
            (rule.la = 1 →
              (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
                (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
            (rule.ra = 1 →
              (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
                (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
                rule.nodes.length))))).card ≤ 4) ∧
            RuleExecSound3 C nodeGeom A.I A.emSeq poolGet edgeOK
              (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule)
theorem exactGeom_of (assign : AssignmentB) (steps : AllSteps)
    (hp : ∀ rid rule, ruleGet rid = some rule →
      ∃ pids, checkRulePathDirect nodeT0 poolGet edgeOK rule pids = true) :
    ExactGeom := by
  intro M C
  obtain ⟨recOf, hrec, hfl, hband, hraw, hsup, A, hI, hem, hr, hl, hw, facts, sel, legal, win⟩ :=
    assign C W_node rightAnc leftAnc nodeGeom isSink cert_V10TablesAgree hR_lt_cert
      legalOut cert_V10LegalOutComplete
  refine ⟨A,hr,hl,hw,legal,?_⟩
  intro rid rule hget rEnd occ
  obtain ⟨hla,hra,hns⟩ := cert_rule_ok hget
  obtain ⟨hg,hdL,hdR⟩ := win rEnd rule occ hla hra hns
  refine ⟨hg,hdL,hdR,?_⟩
  obtain ⟨pids,hpath⟩ := hp rid rule hget
  refine toExactConsumer C nodeGeom A.I A.emSeq rightAnc leftAnc nodeT0 poolGet edgeOK
    occ pids hpath hnodeT0_cert hg hdL hdR ?_
  intro hcf t ht pin pout ei eo f F hedge hf hi0 hi ho he hiNode hla0
  obtain ⟨eid,heid,hspec⟩ := edgeOK_exists_eid hedge
  have hlt := (cert_rule_nodes_lt hget).2.2.1
  rw [cert_canonOfLift_eq (hlt _ (List.getElem_mem ht))] at hspec
  exact steps C A.I A.emSeq _ rule t eid pin pout ei eo f
    ⟨hg,hcf,ht,hf,hi0,hi,ho,he,occ.2.2.2.2.1,facts,sel,cert_V10TablesAgree.hgeom,hla0,
     fun n hn => (cert_V10TablesAgree.hsink n (hlt n hn)).symm.trans (hns n hn),heid,hspec⟩ F

theorem exactGeom_of_base_and_steps
    (base : ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) (r : Fin (numIntervals C)),
      ¬ IsM1Edge C r → ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId)
    (steps : AllSteps) : ExactGeom :=
  exactGeom_of (assembleB base) steps fun rid rule h =>
    ⟨rulePids rid, hrule_path_all_cert rid rule h⟩
end G3bRoute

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
namespace G3b
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

theorem semB_of_realized {q : V10ClassRecord} {cid : ℕ}
    (hq : V10RealizedRecord C r q) (hcid : v10DPCanon q.cls.nodeId = cid)
    (hspec : V10CanonSpec cid)
    (hns : (V10ExpectedMeta q.cls.nodeId).isSink = false)
    (hbody : BodyB C r cid) :
    SemB C r q.cls.nodeId := by
  have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = false :=
    (v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).1 (hcid ▸ hspec)
  have hgeom : IntervalNodeOK C (V10ExpectedMeta q.cls.nodeId).geom r :=
    hq.agrees.hgeom ▸ hq.ok.hgeom (hq.agrees.hsink.trans hns)
  refine ⟨hq.agrees.hid, ?_⟩
  simp only [hm1, hns, Bool.false_eq_true, ite_false, hcid]
  exact ⟨hgeom, hbody⟩
theorem realizeB {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r)
    (hbody : BodyB C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ SemB C r q.cls.nodeId := by
  have hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg := by
    split_ifs <;> (push_cast at hT ⊢; linarith [ddeg_pos])
  obtain ⟨q, hq, hcid⟩ := realize_of_hasMetaG hm hcert hcap hflags hdmin hLA hRA
  have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
    by_contra hs
    have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
    dsimp only at hW
    have hge := hq.ok.hzone.intTEff_ge
    rw [hq.agrees.hW] at hge
    have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
    nlinarith [ddeg_pos]
  exact ⟨q, hq, semB_of_realized hq.toV10RealizedRecord hcid hm.1 hns hbody⟩

theorem realizePlainB {cid : ℕ} {flL flR : V10FlankMeta}
    (hmeta : V10CanonHasMeta cid (-300) flL flR 1 1 true true)
    (hdmin : (V10ExpectedMeta cid).dMin = 3)
    (hcid_mem : cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ))
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (-300) flL.tag flR.tag sL sR V U)
    (hD : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hsem : CornerSem C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ SemB C r q.cls.nodeId :=
  realizeB hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcid_mem, hsem⟩)))))))))))

theorem classifyCornerB {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0)
    (hD3 : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    {L4 R4 : ℕ} {cL cR : ℝ} (hsum : cL + cR + (600 : ℝ) * ddeg ≤ intTEff C r)
    (lf rf : Bool)
    (hLF : lf = true → 2 ≤ L4 ∧ LFreeAt C r)
    (hRF : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))
    (hL_bound : (if lf then intConc C r 0 + intConc C r 1 else 0) +
      (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
      (300 : ℝ) * ddeg ≤ cL + cR)
    (r1tCond : Prop)
    (hr1t_cert : r1tCond → ∃ sR : ℝ,
      V9Cert C r (-300) .none (.oneTau 335) 0 sR ∅ (apexUpper C r (intLen C r - 3)))
    (hsem : ∀ cid, cid ∈ ([352, 353, 354, 357, 359, 361] : List ℕ) →
      ((cid = 359 ∨ cid = 361) ↔ lf = true) →
      ((cid = 357 ∨ cid = 361) ↔ rf = true) →
      ((cid = 352 ∨ cid = 353 ∨ cid = 354) →
        lf = false ∧ rf = false ∧
        (cid = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (cid = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ r1tCond)) →
      CornerSem C r cid) :
    ∃ q : V10ClassRecord, RealG C r q ∧ SemB C r q.cls.nodeId := by
  classical
  have hm := s3HiCanon_meta
  have hturn_eq : intervalTurn C r = (600 : ℝ) * ddeg - intTEff C r := by
    unfold intTEff; rw [pi_div_three_eq_ddeg]; ring
  cases lf with
  | true =>
    obtain ⟨_, hLF'⟩ := hLF rfl
    have hslL_nn : 0 ≤ intConc C r 0 + intConc C r 1 :=
      add_nonneg (cleanAt_conc_nonneg hLF'.1) (cleanAt_conc_nonneg hLF'.2.1)
    cases rf with
    | true =>
      obtain ⟨_, hRF'⟩ := hRF rfl
      have hslR_nn : 0 ≤ intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) :=
        add_nonneg (cleanAt_conc_nonneg hRF'.2.1)
          (cleanAt_conc_nonneg (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using hRF'.2.2.1))
      have hcert : V9Cert C r (-300) .plain .plain (intConc C r 0 + intConc C r 1)
          (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2))
          (apexUpper C r 0) (apexUpper C r (intLen C r - 3)) :=
        ⟨⟨hslL_nn, hslR_nn, by simp only [ite_true] at hL_bound; push_cast; linarith⟩,
          lFlankOKV9_free hLF' le_rfl,
          by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
            rFlankOKV9_free hRF' le_rfl⟩
      exact realizePlainB hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
    | false =>
      have hcert : V9Cert C r (-300) .plain .none (intConc C r 0 + intConc C r 1) 0
          (apexUpper C r 0) ∅ :=
        ⟨⟨hslL_nn, le_rfl, by simp only [ite_true, Bool.false_eq_true, ite_false] at hL_bound; push_cast; linarith⟩,
          lFlankOKV9_free hLF' le_rfl, trivial⟩
      exact realizePlainB hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
  | false =>
    cases rf with
    | true =>
      obtain ⟨_, hRF'⟩ := hRF rfl
      have hslR_nn : 0 ≤ intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) :=
        add_nonneg (cleanAt_conc_nonneg hRF'.2.1)
          (cleanAt_conc_nonneg (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using hRF'.2.2.1))
      have hcert : V9Cert C r (-300) .none .plain 0
          (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2))
          ∅ (apexUpper C r (intLen C r - 3)) :=
        ⟨⟨le_rfl, hslR_nn, by simp only [Bool.false_eq_true, ite_false, ite_true] at hL_bound; push_cast; linarith⟩,
          trivial,
          by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
            rFlankOKV9_free hRF' le_rfl⟩
      exact realizePlainB hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
    | false =>
      by_cases hL1 : 4 ≤ L4 ∧ L1TauAt C r
      · have hcert := s3_hi_L1tau_cert hfam hL1.2 (RFlankV9.none 4) (IntCreditV9.none 4) le_rfl le_rfl
          (by rw [h0]; push_cast; linarith [ddeg_pos])
        exact realizePlainB hm.2.1.1 hm.2.1.2 (by decide)
          (by simpa [V10FlankMeta.tag] using hcert) hD3 hT hflags hLA hRA
          (hsem 353 (by decide) (by decide) (by decide) (fun _ =>
            ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => rfl⟩,
              ⟨fun h => absurd h (by decide), fun h => absurd hL1 h.1⟩⟩))
      · by_cases hR1 : r1tCond
        · obtain ⟨sR, hcert⟩ := hr1t_cert hR1
          exact realizePlainB hm.2.2.1.1 hm.2.2.1.2 (by decide)
            (by simpa [V10FlankMeta.tag] using hcert) hD3 hT hflags hLA hRA
            (hsem 354 (by decide) (by decide) (by decide) (fun _ =>
              ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
                ⟨fun _ => ⟨hL1, hR1⟩, fun _ => rfl⟩⟩))
        · have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
            simp only [Bool.false_eq_true, ite_false] at hL_bound; push_cast; linarith
          exact realizePlainB hm.1.1 hm.1.2 (by decide)
            (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD3 hT hflags hLA hRA
            (hsem 352 (by decide) (by decide) (by decide) (fun _ =>
              ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
                ⟨fun h => absurd h (by decide), fun h => absurd h.2 hR1⟩⟩))

theorem classify5B (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ SemB C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  classical
  have hT56 := intTEff_le_five_pi_div_six hT
  have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
  have htriF : isTriEdge M.X C (deg3Idx C r) := hflags.ht0.mp rfl
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) :=
    hflags.htL.mp rfl
  cases hfam with
  | m5i hlen c hc0 hc1 h5 htri =>
    have hfam' : IntervalNodeFamily C r .m5i := .m5i hlen c hc0 hc1 h5 htri
    set L4 := c.val
    set R4 := intLen C r - 2 - L4
    have hL4 : 1 ≤ L4 := hc0
    have hR4 : 1 ≤ R4 := by omega
    have hD : intLen C r = L4 + R4 + 2 := by omega
    have hD3 : 3 ≤ intLen C r := by omega
    have hcleanL : ∀ j, j < L4 → CleanAt C r j := fun j hj =>
      ⟨h5.2 ⟨j, by omega⟩ (fun h => by have hv : j = c.val := congrArg Fin.val h; omega),
        htri.tri (by omega), htri.tri (by omega)⟩
    have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + j) := fun j hj1 hj2 =>
      ⟨h5.2 ⟨L4 + j, by omega⟩ (fun h => by have hv : L4 + j = c.val := congrArg Fin.val h; omega),
        htri.tri (by omega), htri.tri (by omega)⟩
    have hLA : LeftAnchorOK C r := by
      have h0 := hcleanL 0 (by omega)
      exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
    have hRA : RightAnchorOK C r := by
      have h1 := hcleanR R4 (by omega) le_rfl
      refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq ?_⟩
      · simpa only [show L4 + R4 + 1 = intLen C r - 1 by omega] using h1.2.1
      · simpa only [show L4 + R4 + 1 = intLen C r - 1 by omega] using h1.1
    obtain ⟨u5, d⟩ := OuterV10CornerCompose.m5_corner_data_exists (C := C) (r := r) (m := L4)
      (by omega) h5.1 (htri.tri (by omega)) (htri.tri (by omega))
    obtain ⟨ctxL, ctxR, hsum, hτL, hUL, hτR, hUR⟩ :=
      exists_m5i_subStrips hT56 hL4 hR4 hD htriF htriLast d hcleanL hcleanR
    have hcL_nn := subStrip_subConc_nonneg ctxL
    have hcR_nn := subStrip_subConc_nonneg ctxR
    have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by push_cast at hT; linarith
    have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by push_cast at hT; linarith
    set sL := ctxL.subRawState (L4 - 1)
    set sR := ctxR.subRawState (R4 - 1)
    have htotL_le : sL.total ≤ 1 := ctxL.sub_raw_total_le_one hsmallL (by omega : L4 - 1 < L4)
    have htotR_le : sR.total ≤ 1 := ctxR.sub_raw_total_le_one hsmallR (by omega : R4 - 1 < R4)
    have hLF_ge2 : 2 ≤ L4 → sL.leftFree L4 = true → LFreeAt C r := fun hL2 hlf => by
      have hnb : (ctxL.subRawState 0).leftBusy = false :=
        ctxL.subRawState_leftBusy_mono hsmallL (n₂ := L4 - 1) (Nat.zero_le _) (by omega)
          (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
      have hst2 : ctxL.subColState 0 = .st2 := by simpa [SubStripCtx.subRawState, frozenInit] using hnb
      have hc2 := (ctxL.sub_colState_st2_iff hsmallL (by omega : 0 < L4)).mp hst2
      rw [hUL ⟨0, by omega⟩] at hc2; dsimp only at hc2
      rw [ite_eq_left (by omega : 1 < L4), v10Upper_succ] at hc2
      exact ⟨hcleanL 0 (by omega), hcleanL 1 (by omega), by omega⟩
    have hRF_ge2 : 2 ≤ R4 → sR.rightFree R4 = true → RFreeAt C r (intLen C r - 3) := fun hR2 hrf => by
      have hst2 : ctxR.subColState (R4 - 1) = .st2 := by
        simp only [FrozenState.rightFree, Bool.and_eq_true] at hrf
        exact (ctxR.subRawState_prev (R4 - 1)).symm.trans (of_decide_eq_true hrf.1.2)
      have hc2 := (ctxR.sub_colState_st2_iff hsmallR (by omega : R4 - 1 < R4)).mp hst2
      rw [hUR ⟨R4 - 1, by omega⟩] at hc2; dsimp only at hc2
      rw [ite_eq_right (by omega : ¬ R4 - 1 = 0),
        show L4 + (R4 - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
      exact ⟨by omega,
        by simpa only [show L4 + (R4 - 1) = intLen C r - 3 by omega] using hcleanR (R4 - 1) (by omega) (by omega),
        by simpa only [show L4 + R4 = intLen C r - 3 + 1 by omega] using hcleanR R4 (by omega) le_rfl,
        by omega⟩
    have hnotBoth : ¬ (sL.total = 1 ∧ sR.total = 1) := by
      rintro ⟨h1L, h1R⟩
      have c1 := (subStrip_subConc_ge_credit hsmallL hL4 h1L).1
      have c2 := (subStrip_subConc_ge_credit hsmallR hR4 h1R).1
      push_cast at hT; linarith
    by_cases ht0 : sL.total = 0 ∧ sR.total = 0
    · -- `h = 2`: `m5iCanon` with Law A at `L4 = 1`/`R4 = 1`
      have hLawAL : L4 = 1 → ctxL.subColState 0 = .st2 → Mid5LawAL C r u5 := fun h1 hst => by
        have hc2 := (ctxL.sub_colState_st2_iff hsmallL (by omega : 0 < L4)).mp hst
        rw [hUL ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_right (by omega : ¬ 1 < L4), v10Upper_succ] at hc2
        have hu5 : u5 ∈ unitNbs M.X (ivP C r 2) := by
          have := d.hnbs; rw [h1] at this; rw [this]; simp
        exact ⟨by omega, hcleanL 0 (by omega), by simpa [h1] using d.hdeg,
          by simpa [h1] using d.htriR, hu5,
          ⟨by simpa [h1] using d.hne.1, by simpa [h1] using d.hne.2.2.1,
           by simpa [h1] using d.hne.2.2.2.1, by simpa [h1] using d.hne.2.2.2.2⟩, by omega⟩
      have hLawAR : R4 = 1 → ctxR.subColState 0 = .st2 → Mid5LawAR C r L4 u5 := fun h1 hst => by
        have hc2 := (ctxR.sub_colState_st2_iff hsmallR (by omega : 0 < R4)).mp hst
        rw [hUR ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_left rfl, v10Upper_succ] at hc2
        have hu5 : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
        exact ⟨by omega, hL4, hcleanR 1 le_rfl (by omega), d.hdeg, d.htriL, hu5,
          ⟨d.hne.1, d.hne.2.2.1, d.hne.2.2.2.1, d.hne.2.2.2.2⟩, by omega⟩
      let lf : Bool := if L4 = 1 then decide (ctxL.subColState 0 = .st2) else sL.leftFree L4
      let rf : Bool := if R4 = 1 then decide (ctxR.subColState 0 = .st2) else sR.rightFree R4
      have hsub : M5iH2Matches C r lf rf L4 R4 u5 :=
        ⟨ctxL, ctxR, ⟨hsum, hτL, hUL, hτR, hUR⟩, ht0.1, ht0.2, rfl, rfl⟩
      cases hcid : m5iCanon lf rf L4 R4 with
      | none => exact Or.inr (.m5i lf rf L4 R4 u5 hfam' hL4 hR4 hD hT d hsub hcid)
      | some cid =>
        obtain ⟨hmeta, hdmin⟩ := m5iCanon_meta hcid
        have hturn_eq : intervalTurn C r = (600 : ℝ) * ddeg - intTEff C r := by
          unfold intTEff; rw [pi_div_three_eq_ddeg]; ring
        have hLside : ∃ slL V, 0 ≤ slL ∧ slL ≤ ctxL.subConc 0 (L4 + 1) ∧
            LFlankOKV9 C r (if lf then .plain else .none) slL V ∧
            (lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) ∧ V ⊆ apexUpper C r 0 := by
          by_cases hlf : lf = true
          · rw [ite_eq_left hlf]
            by_cases h1 : L4 = 1
            · have hst : ctxL.subColState 0 = .st2 := by
                have := hlf; simp only [lf, ite_eq_left h1, decide_eq_true_eq] at this; exact this
              have hlaw := hLawAL h1 hst
              have hle := subStrip_subConc_ge_left_pair ctxL hL4
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_right (by omega : ¬ 1 < L4)] at hle
              have hgap_nn := (m5_corner_gaps d).1
              have h0_nn := cleanAt_conc_nonneg hlaw.hclean
              refine ⟨intConc C r 0 + mid5GapL C r 2 u5, (apexUpper C r 0).erase u5,
                by rw [← show L4 + 1 = 2 by omega]; linarith,
                by rw [← show L4 + 1 = 2 by omega]; exact hle,
                lFlankOKV9_lawA hlaw le_rfl, fun _ => Or.inl ⟨h1, hlaw⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
            · have hL2 : 2 ≤ L4 := by omega
              have hlf' : sL.leftFree L4 = true := by
                have := hlf; simp only [lf, ite_eq_right h1] at this; exact this
              have hLF := hLF_ge2 hL2 hlf'
              have hle := subStrip_subConc_ge_left_pair ctxL hL4
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle
              exact ⟨intConc C r 0 + intConc C r 1, apexUpper C r 0,
                add_nonneg (cleanAt_conc_nonneg hLF.1) (cleanAt_conc_nonneg hLF.2.1), hle,
                lFlankOKV9_free hLF le_rfl, fun _ => Or.inr ⟨hL2, hLF⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          · rw [ite_eq_right hlf]
            exact ⟨0, ∅, le_rfl, hcL_nn, trivial, fun h => (hlf h).elim, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
        have hRside : ∃ slR U, 0 ≤ slR ∧ slR ≤ ctxR.subConc 0 (R4 + 1) ∧
            RFlankOKV9 C r (if rf then .plain else .none) slR U ∧
            (rf = true → (R4 = 1 ∧ Mid5LawAR C r L4 u5) ∨ (2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∧ U ⊆ apexUpper C r (intLen C r - 3) := by
          by_cases hrf : rf = true
          · rw [ite_eq_left hrf]
            by_cases h1 : R4 = 1
            · have hst : ctxR.subColState 0 = .st2 := by
                have := hrf; simp only [rf, ite_eq_left h1, decide_eq_true_eq] at this; exact this
              have hlaw := hLawAR h1 hst
              have hle := subStrip_subConc_ge_right_pair ctxR hR4
              rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
                show L4 + R4 = L4 + 1 by omega] at hle
              have hgap_nn := (m5_corner_gaps d).2.1
              have h1_nn := cleanAt_conc_nonneg hlaw.hclean
              exact ⟨mid5GapR C r (L4 + 1) u5 + intConc C r (L4 + 1), (apexUpper C r L4).erase u5,
                add_nonneg hgap_nn h1_nn, hle, rFlankOKV9_lawA hlaw le_rfl,
                fun _ => Or.inl ⟨h1, hlaw⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
            · have hR2 : 2 ≤ R4 := by omega
              have hrf' : sR.rightFree R4 = true := by
                have := hrf; simp only [rf, ite_eq_right h1] at this; exact this
              have hRF := hRF_ge2 hR2 hrf'
              have hle := subStrip_subConc_ge_right_pair ctxR hR4
              rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
                show L4 + (R4 - 1) = intLen C r - 3 by omega,
                show L4 + R4 = intLen C r - 3 + 1 by omega] at hle
              exact ⟨intConc C r (intLen C r - 3) + intConc C r (intLen C r - 3 + 1),
                apexUpper C r (intLen C r - 3),
                add_nonneg (cleanAt_conc_nonneg hRF.2.1) (cleanAt_conc_nonneg hRF.2.2.1), hle,
                rFlankOKV9_free hRF le_rfl, fun _ => Or.inr ⟨hR2, hRF⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          · rw [ite_eq_right hrf]
            exact ⟨0, ∅, le_rfl, hcR_nn, trivial, fun h => (hrf h).elim, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
        obtain ⟨slL, V, hslL_nn, hslL_le, hLok, hLsem, hV⟩ := hLside
        obtain ⟨slR, U, hslR_nn, hslR_le, hRok, hRsem, hU⟩ := hRside
        have hcert : V9Cert C r 0 (if lf then V10FlankMeta.plain else .none).tag
            (if rf then V10FlankMeta.plain else .none).tag slL slR V U := by
          have htagL : (if lf then V10FlankMeta.plain else .none).tag = if lf then .plain else .none := by
            cases lf <;> rfl
          have htagR : (if rf then V10FlankMeta.plain else .none).tag = if rf then .plain else .none := by
            cases rf <;> rfl
          rw [htagL, htagR]
          exact ⟨⟨hslL_nn, hslR_nn, by push_cast; linarith⟩, hLok, hRok⟩
        exact Or.inl (realizeB hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨lf, rf, L4, R4, u5, hcid, hfam', hL4, hR4, hD, hT, d, hsub, hLsem, hRsem⟩)))))))))))
    · -- `totL + totR = 1`: corner `S3_hi`
      let lf : Bool := decide (2 ≤ L4) && sL.leftFree L4
      let rf : Bool := decide (3 ≤ R4) && sR.rightFree R4
      have hlf_iff : lf = true ↔ 2 ≤ L4 ∧ sL.leftFree L4 = true := by
        simp [lf]
      have hrf_iff : rf = true ↔ 3 ≤ R4 ∧ sR.rightFree R4 = true := by
        simp [rf]
      have hL_bound : (if lf then intConc C r 0 + intConc C r 1 else 0) +
          (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
          (300 : ℝ) * ddeg ≤ ctxL.subConc 0 (L4 + 1) + ctxR.subConc 0 (R4 + 1) := by
        have hLplain : (if lf then intConc C r 0 + intConc C r 1 else 0) ≤ ctxL.subConc 0 (L4 + 1) := by
          split_ifs with h
          · obtain ⟨hL2, _⟩ := hlf_iff.mp h
            have hle := subStrip_subConc_ge_left_pair ctxL hL4
            rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
            rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle; exact hle
          · exact hcL_nn
        have hRplain : (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) ≤
            ctxR.subConc 0 (R4 + 1) := by
          split_ifs with h
          · obtain ⟨hR2, _⟩ := hrf_iff.mp h
            have hle := subStrip_subConc_ge_right_pair ctxR hR4
            rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
            rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
              show L4 + (R4 - 1) = intLen C r - 3 by omega,
              show L4 + R4 = intLen C r - 2 by omega] at hle; exact hle
          · exact hcR_nn
        by_cases h1L : sL.total = 1
        · have hc := subStrip_subConc_ge_credit hsmallL hL4 h1L
          have hLc : (if lf then intConc C r 0 + intConc C r 1 else 0) + (300 : ℝ) * ddeg ≤
              ctxL.subConc 0 (L4 + 1) := by
            split_ifs with h
            · obtain ⟨hL2, hlf'⟩ := hlf_iff.mp h
              have hle := hc.2.1 hlf'
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle; exact hle
            · linarith [hc.1]
          linarith
        · have h1R : sR.total = 1 := by omega
          have hc := subStrip_subConc_ge_credit hsmallR hR4 h1R
          have hRc : (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
              (300 : ℝ) * ddeg ≤ ctxR.subConc 0 (R4 + 1) := by
            split_ifs with h
            · obtain ⟨hR2, hrf'⟩ := hrf_iff.mp h
              have hle := hc.2.2 hrf'
              rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
                show L4 + (R4 - 1) = intLen C r - 3 by omega,
                show L4 + R4 = intLen C r - 2 by omega] at hle; linarith
            · linarith [hc.1]
          linarith
      have htot1 : (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 := by
        change sL.total + sR.total = 1; omega
      have hLF_s : lf = true → 2 ≤ L4 ∧ LFreeAt C r := fun h =>
        let ⟨h2, h'⟩ := hlf_iff.mp h; ⟨h2, hLF_ge2 h2 h'⟩
      have hRF_s : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3) := fun h =>
        let ⟨h2, h'⟩ := hrf_iff.mp h; ⟨by omega, hRF_ge2 (by omega) h'⟩
      exact Or.inl (classifyCornerB hfam' rfl hD3 hT hflags hLA hRA (le_of_eq hsum)
        lf rf hLF_s hRF_s hL_bound
        (3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))
        (fun ⟨hR3, hp2, hRF'⟩ => corner_s3_hi_r1tau_cert hR3 hD hsmallR (by linarith)
          (by rw [hτR ⟨R4, by omega⟩]; dsimp only
              rw [ite_eq_right (by omega : ¬ R4 = 0), show L4 + R4 = intLen C r - 2 by omega])
          hp2 hRF')
        (fun cid hmem hlf_c hrf_c hff_c =>
          ⟨hT, hLA, hRA, Or.inr (Or.inr (Or.inl ⟨hfam', L4, R4, u5, ctxL, ctxR, lf, rf,
            hL4, hR4, hD, d, ⟨hsum, hτL, hUL, hτR, hUR⟩, htot1, rfl, rfl,
            by intro h355; subst h355; exact absurd hmem (by decide),
            hlf_c, hrf_c, hff_c, hLF_s, hRF_s⟩))⟩))

theorem classifyNtB (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ SemB C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  classical
  have hT56 := intTEff_le_five_pi_div_six hT
  have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
  have htriF : isTriEdge M.X C (deg3Idx C r) := hflags.ht0.mp rfl
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) :=
    hflags.htL.mp rfl
  obtain ⟨L4, wA, wB, d⟩ := mnti_corner_data_exists hfam
  set R4 := intLen C r - 3 - L4
  have hD : intLen C r = L4 + R4 + 3 := by have := d.hlen; omega
  have hD3 : 3 ≤ intLen C r := by omega
  have hcleanL : ∀ j, j < L4 → CleanAt C r j := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact d.hnt (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm))
      intro j hj
      exact ⟨hdeg4 ⟨j, by omega⟩,
        hnt.2 ⟨j + 1, by omega⟩ (fun h => by have hv : j + 1 = e.val := congrArg Fin.val h; omega),
        hnt.2 ⟨j, by omega⟩ (fun h => by have hv : j = e.val := congrArg Fin.val h; omega)⟩
  have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + 1 + j) := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact d.hnt (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm))
      intro j hj1 hj2
      exact ⟨hdeg4 ⟨L4 + 1 + j, by omega⟩,
        hnt.2 ⟨L4 + 1 + j + 1, by omega⟩ (fun h => by have hv : L4 + 1 + j + 1 = e.val := congrArg Fin.val h; omega),
        hnt.2 ⟨L4 + 1 + j, by omega⟩ (fun h => by have hv : L4 + 1 + j = e.val := congrArg Fin.val h; omega)⟩
  have hLA : LeftAnchorOK C r := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      exact leftAnchorOK_iff_first.mpr ⟨by rw [intVert_zero]; exact htriF, le_of_eq (hdeg4 ⟨0, by omega⟩)⟩
  have hRA : RightAnchorOK C r := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      refine rightAnchorOK_iff_last.mpr ⟨by rw [← intLastEdge_eq]; exact htriLast, le_of_eq ?_⟩
      simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using hdeg4 ⟨intLen C r - 2, by omega⟩
  obtain ⟨cL, cR, hsum, hcL_nn, hcR_nn, hctxL_ex, hctxR_ex⟩ :=
    exists_mnti_subStrips hT56 hD htriF htriLast d hcleanL hcleanR
  have hcL_lt : cL < 600 * ddeg := by push_cast at hT; linarith
  have hcR_lt : cR < 600 * ddeg := by push_cast at hT; linarith
  -- Summarize left and right sub-strips uniformly for `L4 = 0` / `L4 ≥ 1` and `R4 = 0` / `R4 ≥ 1`
  have hLsum : ∃ (totL : ℕ) (lf : Bool),
      totL ≤ 1 ∧ (totL = 1 → (300 : ℝ) * ddeg ≤ cL) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      ((if lf then intConc C r 0 + intConc C r 1 else 0) +
        (if totL = 1 then (300 : ℝ) * ddeg else 0) ≤ cL) ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4,
        ctxL.subConc 0 (L4 + 1) = cL ∧ MntiLeftCtx C r L4 wA ctxL ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) := by
    by_cases hL1 : 1 ≤ L4
    · obtain ⟨ctxL, hceq, hτL, hUL⟩ := hctxL_ex hL1
      have hsm : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by rw [hceq]; exact hcL_lt
      set sL := ctxL.subRawState (L4 - 1)
      have hle := ctxL.sub_raw_total_le_one hsm (by omega : L4 - 1 < L4)
      let lf : Bool := decide (2 ≤ L4) && sL.leftFree L4
      have hlf_iff : lf = true ↔ 2 ≤ L4 ∧ sL.leftFree L4 = true := by simp [lf]
      have hLF : lf = true → 2 ≤ L4 ∧ LFreeAt C r := fun h => by
        obtain ⟨h2, hlf'⟩ := hlf_iff.mp h
        have hnb : (ctxL.subRawState 0).leftBusy = false :=
          ctxL.subRawState_leftBusy_mono hsm (n₂ := L4 - 1) (Nat.zero_le _) (by omega)
            (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf'; exact hlf'.2)
        have hst2 : ctxL.subColState 0 = .st2 := by simpa [SubStripCtx.subRawState, frozenInit] using hnb
        have hc2 := (ctxL.sub_colState_st2_iff hsm (by omega : 0 < L4)).mp hst2
        rw [hUL ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_left (by omega : 1 < L4), v10Upper_succ] at hc2
        exact ⟨h2, hcleanL 0 (by omega), hcleanL 1 (by omega), by omega⟩
      refine ⟨sL.total, lf, hle, fun ht1 => ?_, hLF, ?_, fun h0 => by omega,
        fun _ => ⟨ctxL, hceq, ⟨hτL, hUL⟩, rfl, rfl⟩⟩
      · rw [← hceq]; exact (subStrip_subConc_ge_credit hsm hL1 ht1).1
      · rw [← hceq]
        by_cases ht1 : sL.total = 1
        · have hc := subStrip_subConc_ge_credit hsm hL1 ht1
          rw [ite_eq_left ht1]
          split_ifs with h
          · obtain ⟨h2, hlf'⟩ := hlf_iff.mp h
            have h' := hc.2.1 hlf'
            rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at h'; exact h'
          · linarith [hc.1]
        · rw [ite_eq_right ht1, add_zero]
          split_ifs with h
          · obtain ⟨h2, _⟩ := hlf_iff.mp h
            have h' := subStrip_subConc_ge_left_pair ctxL hL1
            rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at h'; exact h'
          · exact subStrip_subConc_nonneg ctxL
    · exact ⟨0, false, by omega, fun h => by omega, (fun h => by cases h), by simpa using hcL_nn,
        fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  have hRsum : ∃ (totR : ℕ) (rf : Bool),
      totR ≤ 1 ∧ (totR = 1 → (300 : ℝ) * ddeg ≤ cR) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)) ∧
      ((if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
        (if totR = 1 then (300 : ℝ) * ddeg else 0) ≤ cR) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4,
        ctxR.subConc 0 (R4 + 1) = cR ∧ MntiRightCtx C r L4 R4 wB ctxR ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) := by
    by_cases hR1 : 1 ≤ R4
    · obtain ⟨ctxR, hceq, hτR, hUR⟩ := hctxR_ex hR1
      have hsm : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by rw [hceq]; exact hcR_lt
      set sR := ctxR.subRawState (R4 - 1)
      have hle := ctxR.sub_raw_total_le_one hsm (by omega : R4 - 1 < R4)
      let rf : Bool := decide (2 ≤ R4) && sR.rightFree R4
      have hrf_iff : rf = true ↔ 2 ≤ R4 ∧ sR.rightFree R4 = true := by simp [rf]
      have hRF : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3) := fun h => by
        obtain ⟨h2, hrf'⟩ := hrf_iff.mp h
        have hst2 : ctxR.subColState (R4 - 1) = .st2 := by
          simp only [FrozenState.rightFree, Bool.and_eq_true] at hrf'
          exact (ctxR.subRawState_prev (R4 - 1)).symm.trans (of_decide_eq_true hrf'.1.2)
        have hc2 := (ctxR.sub_colState_st2_iff hsm (by omega : R4 - 1 < R4)).mp hst2
        rw [hUR ⟨R4 - 1, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_right (by omega : ¬ R4 - 1 = 0),
          show L4 + 1 + (R4 - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
        exact ⟨h2, by omega,
          by simpa only [show L4 + 1 + (R4 - 1) = intLen C r - 3 by omega] using hcleanR (R4 - 1) (by omega) (by omega),
          by simpa only [show L4 + 1 + R4 = intLen C r - 3 + 1 by omega] using hcleanR R4 (by omega) le_rfl,
          by omega⟩
      refine ⟨sR.total, rf, hle, fun ht1 => ?_, hRF, ?_, fun h0 => by omega,
        fun _ => ⟨ctxR, hceq, ⟨hτR, hUR⟩, rfl, rfl⟩⟩
      · rw [← hceq]; exact (subStrip_subConc_ge_credit hsm hR1 ht1).1
      · rw [← hceq]
        by_cases ht1 : sR.total = 1
        · have hc := subStrip_subConc_ge_credit hsm hR1 ht1
          rw [ite_eq_left ht1]
          split_ifs with h
          · obtain ⟨h2, hrf'⟩ := hrf_iff.mp h
            have h' := hc.2.2 hrf'
            rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
              show L4 + 1 + (R4 - 1) = intLen C r - 3 by omega,
              show L4 + 1 + R4 = intLen C r - 2 by omega] at h'; linarith
          · linarith [hc.1]
        · rw [ite_eq_right ht1, add_zero]
          split_ifs with h
          · obtain ⟨h2, _⟩ := hrf_iff.mp h
            have h' := subStrip_subConc_ge_right_pair ctxR hR1
            rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
              show L4 + 1 + (R4 - 1) = intLen C r - 3 by omega,
              show L4 + 1 + R4 = intLen C r - 2 by omega] at h'; exact h'
          · exact subStrip_subConc_nonneg ctxR
    · exact ⟨0, false, by omega, fun h => by omega, (fun h => by cases h), by simpa using hcR_nn,
        fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  obtain ⟨totL, lf, hleL, hc1L, hLF, hLb, hL0, hLctx⟩ := hLsum
  obtain ⟨totR, rf, hleR, hc1R, hRF, hRb, hR0, hRctx⟩ := hRsum
  by_cases ht0 : totL = 0 ∧ totR = 0
  · let is33 : Bool := decide (IsOnly33 C r L4 wA wB)
    have h33_iff : is33 = true ↔ IsOnly33 C r L4 wA wB := by simp [is33]
    have hsub : MntiH2Matches C r lf rf L4 R4 wA wB :=
      ⟨fun h => (hL0 h).2,
        fun h => let ⟨ctxL, _, hM, htot, hlf⟩ := hLctx h; ⟨ctxL, hM, htot.trans ht0.1, hlf⟩,
        fun h => (hR0 h).2,
        fun h => let ⟨ctxR, _, hM, htot, hrf⟩ := hRctx h; ⟨ctxR, hM, htot.trans ht0.2, hrf⟩⟩
    cases hcid : mntiCanon is33 lf rf L4 R4 with
    | none => exact Or.inr (.mnti is33 lf rf L4 R4 wA wB hfam hD hT d h33_iff hsub hcid)
    | some cid =>
      obtain ⟨hmeta, hdmin⟩ := mntiCanon_meta hcid
      -- Build LFlankV9 and RFlankV9 avoiding corner `[L4, L4 + 2)`
      have hcert_ex : ∃ sL sR V U,
          V9Cert C r (if is33 then -259 else 0)
            (if lf then V10FlankMeta.plain else .none).tag
            (if rf then V10FlankMeta.plain else .none).tag sL sR V U ∧ V ⊆ apexUpper C r 0 ∧ U ⊆ apexUpper C r (intLen C r - 3) := by
        have hmk : ∀ {tL tR lenL loR lenR eL aL eR aR V U},
            (hL : LFlankV9 C r tL lenL eL aL 0 V) → (hR : RFlankV9 C r tR loR lenR eR aR 0 U) →
            lenL ≤ L4 → L4 + 2 ≤ loR →
            V9Cert C r (if is33 then -259 else 0) tL tR (expo eL 0) (expo eR 0) V U := by
          intro tL tR lenL loR lenR eL aL eR aR V U hL hR hLm hmR
          cases h33b : is33 with
          | true => exact mnti_hi_cert_unconditional hfam d (h33_iff.mp h33b) hL hR hLm hmR
          | false => exact mnti_lo_cert hfam hL hR (by omega)
        cases hlf : lf with
        | true =>
          obtain ⟨hL2, hLF'⟩ := hLF hlf
          cases hrf : rf with
          | true =>
            obtain ⟨hR2, hRF'⟩ := hRF hrf
            exact ⟨_, _, _, _, hmk (LFlankV9.free hLF') (RFlankV9.free hRF') hL2 (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          | false =>
            exact ⟨_, _, _, _, hmk (LFlankV9.free hLF') (RFlankV9.none (L4 + 2)) hL2 le_rfl, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
        | false =>
          cases hrf : rf with
          | true =>
            obtain ⟨hR2, hRF'⟩ := hRF hrf
            exact ⟨_, _, _, _, hmk LFlankV9.none (RFlankV9.free hRF') (Nat.zero_le _) (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          | false =>
            exact ⟨_, _, _, _, hmk LFlankV9.none (RFlankV9.none (L4 + 2)) (Nat.zero_le _) le_rfl, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
      obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := hcert_ex
      exact Or.inl (realizeB hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨is33, lf, rf, L4, R4, wA, wB, hcid, hfam, hD, hT, d, h33_iff, hsub, hLF, hRF⟩))))))))))))
  · -- `totL + totR = 1`: corner `S3_hi`
    have hnotBoth : ¬ (totL = 1 ∧ totR = 1) := by
      rintro ⟨h1L, h1R⟩
      have c1 := hc1L h1L
      have c2 := hc1R h1R
      push_cast at hT; linarith
    have htot1 : totL + totR = 1 := by omega
    have hL_bound : (if lf then intConc C r 0 + intConc C r 1 else 0) +
        (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
        (300 : ℝ) * ddeg ≤ cL + cR := by
      have h1 : totL = 1 ∨ totR = 1 := by omega
      rcases h1 with hL1 | hR1
      · rw [ite_eq_left hL1] at hLb
        have hR0 : (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) ≤ cR := by
          split_ifs at hRb ⊢ <;> linarith [ddeg_pos]
        linarith
      · rw [ite_eq_left hR1] at hRb
        have hL0 : (if lf then intConc C r 0 + intConc C r 1 else 0) ≤ cL := by
          split_ifs at hLb ⊢ <;> linarith [ddeg_pos]
        linarith
    exact Or.inl (classifyCornerB hfam rfl hD3 hT hflags hLA hRA hsum lf rf hLF hRF hL_bound
      (∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))
      (fun ⟨ctxR', hMntiR', hR3, hp2, hRF'⟩ => by
        obtain ⟨ctxR0, hcR0, hMntiR0, _, _⟩ := hRctx (by omega)
        have hsubEq : ctxR'.subConc 0 (R4 + 1) = cR := by
          rw [← hcR0]; unfold SubStripCtx.subConc
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> simp [hMntiR'.1 j, hMntiR0.1 j]
        exact corner_s3_hi_r1tau_cert hR3 (by omega) (by rw [hsubEq]; exact hcR_lt)
          (by rw [hsubEq]; linarith)
          (by rw [hMntiR'.1 ⟨R4, by omega⟩]; dsimp only
              rw [ite_eq_right (by omega : ¬ R4 = 0), show L4 + 1 + R4 = intLen C r - 2 by omega])
          hp2 hRF')
      (fun cid hmem hlf_c hrf_c hff_c =>
        ⟨hT, hLA, hRA, Or.inr (Or.inr (Or.inr ⟨hfam, L4, R4, wA, wB, totL, totR, lf, rf,
          hD, d, htot1, hL0,
          fun h => let ⟨ctxL, _, hM, htot, hlf⟩ := hLctx h; ⟨ctxL, hM, htot, hlf⟩,
          hR0,
          fun h => let ⟨ctxR, _, hM, htot, hrf⟩ := hRctx h; ⟨ctxR, hM, htot, hrf⟩,
          by intro h355; subst h355; exact absurd hmem (by decide),
          hlf_c, hrf_c, hff_c, hLF, hRF⟩))⟩))


end G3b
