module

public import Erdos1066.Lower19_72_CertRule_NatExtract
public import Erdos1066.Lower19_72_CertRule_Pools
public import Erdos1066.Lower19_72_CertRule_EdgeSet

@[expose] public section

/-!
# Witness-Free, `insertMax`-Free Pure-Kernel Step & Extraction Engine (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel acceleration layer for
all multi-step DAG edge families (`S3_hi`, `mnti`, `m5i`, `endA`, `clean01`, `ch2A`, `ch2B`):

1. **`stepVecNat` & `vecLeBool`:** Pure `Nat`/`Bool` 5-choice column transition on backward-projected
   `Vec`s (`v_real = v - 4096`) WITHOUT `insertMax` deduplication and WITHOUT `(src_idx, choice_idx)`
   witnesses — empirically `~3.2×` faster in Lean 4's pure kernel (`~1.07 ms` per 5-entry vector)
   while using `0` bytes of step witnesses!
2. **`checkPoolStepFast` & `mkFixTableFast`:** Globally deduplicated `Vec` (`T16 Vec`) and `List Nat`
   pool (`T16 (List Nat)`) builders with universal sink `0` (`vecs.get 0 = .e`, `pools.get 0 = [0]`).
3. **`extractFrontierList`, `extractM1InList`, `extractEndDefectList`:** Single-pass `insertMax`-free
   witness-free extractors into `List (State13 × Int)` with direct soundness into `DP13.leBool` and
   `poolExtractRunToFrontier` / `poolExtractRunToM1In` / `DPEval.poolStepPlain13`.
-/

namespace Erdos1066.Lower19_72.CertRuleFast

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13 poolChargeXp13 poolStepPlain13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.CertRuleNat

/-! ## Section 1: Pure `Nat`/`Bool` `insertMax`-Free `stepVecNat` -/

private lemma bAnd_eq_true_left {a b : Bool} (h : bAnd a b = true) : a = true := by
  cases a <;> simp [bAnd] at h ⊢

private lemma bAnd_eq_true_right {a b : Bool} (h : bAnd a b = true) : b = true := by
  cases a
  · cases h
  · exact h

private lemma bEq_eq_true {a b : Bool} (h : bEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [bEq] at h ⊢

private lemma bEq_self (b : Bool) : bEq b b = true := by cases b <;> rfl

def st10Eq : State10 → State10 → Bool
  | ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩, ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ =>
    bAnd (bEq a1 b1) (bAnd (bEq a2 b2) (bAnd (bEq a3 b3) (bAnd (bEq a4 b4) (bAnd (bEq a5 b5)
      (bAnd (bEq a6 b6) (bAnd (bEq a7 b7) (bAnd (bEq a8 b8) (bAnd (bEq a9 b9) (bEq a10 b10)))))))))

private lemma st10Eq_eq_true {a b : State10} (h : st10Eq a b = true) : a = b := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩
  rcases b with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
  unfold st10Eq at h
  have h1 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h2 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h3 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h4 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h5 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h6 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h7 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h8 := bEq_eq_true (bAnd_eq_true_left h); have h := bAnd_eq_true_right h
  have h9 := bEq_eq_true (bAnd_eq_true_left h); have h10 := bEq_eq_true (bAnd_eq_true_right h)
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

/-- Single-choice pure `Nat`/`Bool` column transition with zero `Int` overhead (`v_real = v - 4096`). -/
def stepCoreNat (stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow : Bool)
    (s : State10) (v_src : Nat) (xp_k xq_k xt_km1 : Bool) (pos nExt : Nat) : Option (State10 × Nat) :=
  match s with
  | ⟨xp, xq, xt, cp, cq, ct, cs, cr, crPre, ne⟩ =>
    match bOr (bOr (bAnd xp xp_k) (bAnd xq xp_k)) (bOr (bAnd xp_k xq_k) (bAnd xq xq_k)) with
    | true => none
    | false =>
    match bAnd xt_km1 (bOr (bOr (bNot tEx) xq) (bOr xq_k xt)) with
    | true => none
    | false =>
    let cov_tkm1 := bAnd tEx (bOr (bOr xq xq_k) xt)
    let xt_out := match closeTNow with | true => false | false => xt_km1
    let ct_out := match closeTNow with | true => false | false => cov_tkm1
    let n1 := bAdd (bAnd (bNot xp) (bOr cp xp_k)) nExt
    let n2 := bAdd (bAnd (bNot xq) (bOr (bOr cq xp_k) (bOr xq_k xt_km1))) n1
    let n3 := bAdd (bAnd tKm2Ex (bAnd (bNot xt) (bOr ct xt_km1))) n2
    let n4 := bAdd (bAnd rKm1Op (bOr cr (bAnd xt_km1 (bNot stKm1Is3)))) n3
    let n5 := bAdd (bAnd sKm2Op (bOr cs (bAnd uS xt_km1))) n4
    let n6 := bAdd (bAnd closeTNow (bAnd tEx (bAnd (bNot xt_km1) cov_tkm1))) n5
    let pen := Nat.mul 19 n6
    let num := Nat.add v_src pos
    match Nat.ble pen num with
    | false => none
    | true =>
      let sc := Nat.sub num pen
      let st : State10 := ⟨xp_k, xq_k, xt_out,
        bOr (bOr xp xq) xq_k,
        bOr (bOr xp_k xq) xt_km1,
        ct_out,
        bAnd sKm1Op (bOr xq xt),
        bAnd rKOp (bOr crPre xq_k),
        bAnd uR xt_km1,
        bOr (bOr ne xp_k) (bOr xq_k xt_km1)⟩
      some (st, sc)

private lemma checkStepCore_of_stepCoreNat
    {stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow : Bool}
    {s st : State10} {v_src sc : Nat} {xp_k xq_k xt_km1 : Bool} {pos nExt : Nat}
    (h : stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
      s v_src xp_k xq_k xt_km1 pos nExt = some (st, sc)) :
    checkStepCore stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
      s v_src 0 xp_k xq_k xt_km1 pos nExt st sc 0 = true := by
  rcases s with ⟨xp, xq, xt, cp, cq, ct, cs, cr, crPre, ne⟩
  unfold stepCoreNat at h
  dsimp only at h
  split at h; · cases h
  rename_i hg1
  split at h; · cases h
  rename_i hg2
  split at h; · cases h
  rename_i hle
  injection h with hp
  obtain ⟨hst, hsc⟩ := Prod.mk.inj hp
  subst hst hsc
  unfold checkStepCore
  dsimp only
  have hle' : Nat.mul 19 _ ≤ Nat.add v_src pos := Nat.le_of_ble_eq_true hle
  have haux : ∀ a b c : Nat, c ≤ Nat.add a b →
      Nat.add (Nat.add (Nat.sub (Nat.add a b) c) 0) c ≤ Nat.add (Nat.add a 0) b := by
    intro a b c h'; change c ≤ a + b at h'; change (a + b - c) + 0 + c ≤ (a + 0) + b; omega
  cases closeTNow <;> simp only [bEq_self, hg1, hg2] <;> exact Nat.ble_eq.mpr (haux _ _ _ hle')

/-- Prepend all valid 5-choice transitions of one `(s, v)` entry onto `acc` (NO `insertMax`!). -/
def stepVecOne (p : RunColParams) (s : State10) (v : Nat) (acc : Vec) : Vec :=
  match p with
  | ⟨stKm1Is3, tKm2Ex, tEx, uS, uR, sKm2Op, sKm1Op, rKm1Op, rKOp, closeTNow, te, qExtK⟩ =>
    let a0 := match stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v false false false 0 0 with
      | none => acc | some (st, sc) => .c st sc acc
    let a1 := match stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v true false false 53 0 with
      | none => a0 | some (st, sc) => .c st sc a0
    let a2 := match stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v false true false 53 qExtK with
      | none => a1 | some (st, sc) => .c st sc a1
    match tEx with
    | false => a2
    | true =>
      let a3 := match stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v false false true 53 te with
        | none => a2 | some (st, sc) => .c st sc a2
      match stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v true false true 106 te with
      | none => a3 | some (st, sc) => .c st sc a3

/-- Witness-free, `insertMax`-free pure `Nat` column step on a `Vec`. -/
def stepVecNat (p : RunColParams) : Vec → Vec → Vec
  | .e, acc => acc
  | .c s v tl, acc => stepVecNat p tl (stepVecOne p s v acc)

def vecHasGe (stgt : State10) (vtgt : Nat) : Vec → Bool
  | .e => false
  | .c s v tl =>
    match st10Eq s stgt with
    | true =>
      match Nat.ble vtgt v with
      | true => true
      | false => vecHasGe stgt vtgt tl
    | false => vecHasGe stgt vtgt tl

def vecLeBool (w out : Vec) : Bool :=
  match w with
  | .e => true
  | .c s v tl =>
    match vecHasGe s v out with
    | true => vecLeBool tl out
    | false => false

private def vecMem (s : State10) (v : Nat) : Vec → Prop
  | .e => False
  | .c s0 v0 tl => (s = s0 ∧ v = v0) ∨ vecMem s v tl

private lemma vecHasGe_mem {stgt : State10} {vtgt : Nat} {out : Vec}
    (h : vecHasGe stgt vtgt out = true) :
    ∃ v', vecMem stgt v' out ∧ vtgt ≤ v' := by
  induction out with
  | e => simp [vecHasGe] at h
  | c s v tl ih =>
    unfold vecHasGe at h
    cases heq : st10Eq s stgt with
    | false =>
      rw [heq] at h
      obtain ⟨v', hm, hle⟩ := ih h
      exact ⟨v', Or.inr hm, hle⟩
    | true =>
      rw [heq] at h
      cases hle : Nat.ble vtgt v with
      | true =>
        exact ⟨v, Or.inl ⟨(st10Eq_eq_true heq).symm, rfl⟩, Nat.le_of_ble_eq_true hle⟩
      | false =>
        rw [hle] at h
        obtain ⟨v', hm, hle'⟩ := ih h
        exact ⟨v', Or.inr hm, hle'⟩

private lemma vec_mem_decodeVec {s : State10} {v : Nat} {u : Vec} (hm : vecMem s v u) :
    (s, (v : Int) - 4096) ∈ decodeVec 0 u := by
  induction u with
  | e => cases hm
  | c s0 v0 tl ih =>
    rcases hm with ⟨rfl, rfl⟩ | htl
    · simp [decodeVec]
    · exact List.mem_cons_of_mem _ (ih htl)

private lemma stepVecOne_sound {p : RunColParams} {s : State10} {v : Nat} {acc : Vec}
    {st : State10} {sc : Nat} (hm : vecMem st sc (stepVecOne p s v acc)) :
    vecMem st sc acc ∨ ∃ ch : Nat, checkStepFast p s v 0 ch st sc 0 = true := by
  rcases p with ⟨stKm1Is3, tKm2Ex, tEx, uS, uR, sKm2Op, sKm1Op, rKm1Op, rKOp, closeTNow, te, qExtK⟩
  unfold stepVecOne at hm
  dsimp only at hm
  have hstep : ∀ {tEx' xp_k xq_k xt_km1 : Bool} {pos nExt : Nat} {a : Vec},
      vecMem st sc (match stepCoreNat stKm1Is3 tKm2Ex tEx' uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v xp_k xq_k xt_km1 pos nExt with
       | none => a | some (st', sc') => Vec.c st' sc' a) →
      vecMem st sc a ∨ stepCoreNat stKm1Is3 tKm2Ex tEx' uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v xp_k xq_k xt_km1 pos nExt = some (st, sc) := by
    intro tEx' xp_k xq_k xt_km1 pos nExt a h
    cases hc : stepCoreNat stKm1Is3 tKm2Ex tEx' uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow s v xp_k xq_k xt_km1 pos nExt with
    | none => rw [hc] at h; exact Or.inl h
    | some p' =>
      rw [hc] at h
      rcases h with ⟨rfl, rfl⟩ | ha
      · exact Or.inr rfl
      · exact Or.inl ha
  cases tEx with
  | false =>
    dsimp only at hm
    rcases hstep hm with hm1 | h2
    · rcases hstep hm1 with hm0 | h1
      · rcases hstep hm0 with ha | h0
        · exact Or.inl ha
        · exact Or.inr ⟨0, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h0⟩
      · exact Or.inr ⟨1, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h1⟩
    · exact Or.inr ⟨2, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h2⟩
  | true =>
    dsimp only at hm
    rcases hstep hm with hm3 | h4
    · rcases hstep hm3 with hm2 | h3
      · rcases hstep hm2 with hm1 | h2
        · rcases hstep hm1 with hm0 | h1
          · rcases hstep hm0 with ha | h0
            · exact Or.inl ha
            · exact Or.inr ⟨0, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h0⟩
          · exact Or.inr ⟨1, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h1⟩
        · exact Or.inr ⟨2, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h2⟩
      · exact Or.inr ⟨3, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h3⟩
    · exact Or.inr ⟨4, by unfold checkStepFast; exact checkStepCore_of_stepCoreNat h4⟩

private lemma stepVecNat_mem_sound {p : RunColParams} {u acc : Vec} {st : State10} {sc : Nat}
    (hm : vecMem st sc (stepVecNat p u acc)) :
    vecMem st sc acc ∨ ∃ s v ch, vecMem s v u ∧ checkStepFast p s v 0 ch st sc 0 = true := by
  induction u generalizing acc with
  | e => exact Or.inl hm
  | c s v tl ih =>
    unfold stepVecNat at hm
    rcases ih hm with h1 | ⟨s', v', ch, htl, hchk⟩
    · rcases stepVecOne_sound h1 with ha | ⟨ch, hchk⟩
      · exact Or.inl ha
      · exact Or.inr ⟨s, v, ch, Or.inl ⟨rfl, rfl⟩, hchk⟩
    · exact Or.inr ⟨s', v', ch, Or.inr htl, hchk⟩

/-- **Core Soundness Theorem for Witness-Free `stepVecNat`:**
`vecLeBool w (stepVecNat p u .e) = true` implies `DP10.leShiftBool 0 (decodeVec 0 w) (stepColP p (decodeVec 0 u)) = true`. -/
theorem vecLeBool_stepVecNat_sound {p : RunColParams} {u w : Vec}
    (h : vecLeBool w (stepVecNat p u .e) = true) :
    DP10.leShiftBool 0 (decodeVec 0 w) (stepColP p (decodeVec 0 u)) = true := by
  unfold DP10.leShiftBool
  rw [List.all_eq_true]
  induction w with
  | e => intro _ hm; cases hm
  | c stgt vtgt wtl ih =>
    unfold vecLeBool at h
    cases hge : vecHasGe stgt vtgt (stepVecNat p u .e) with
    | false => rw [hge] at h; cases h
    | true =>
      rw [hge] at h
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hrest
      · obtain ⟨v', hm_out, hle_v⟩ := vecHasGe_mem hge
        rcases stepVecNat_mem_sound hm_out with hbot | ⟨s_src, v_src, ch, hm_u, hchk⟩
        · cases hbot
        · obtain ⟨c, hc_mem, sc_out, hstep_eq, hgt_sc, hle_sc⟩ := checkStepFast_sound hchk
          have hmem_dec : (s_src, (v_src : Int) + ((0 : Nat) : Int) - 4096) ∈ decodeVec 0 u := by
            simpa using vec_mem_decodeVec hm_u
          obtain ⟨v_fin, hm_fin, hle_fin⟩ := mem_stepColP_of_entry hmem_dec hc_mem hgt_sc hstep_eq
          rw [List.any_eq_true]
          refine ⟨(stgt, v_fin), hm_fin, ?_⟩
          simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by unfold NEG at hgt_sc ⊢; omega, by omega⟩
      · exact ih h kv hrest

/-! ## Section 2: Pool-List Decoding, Sink Pool `0`, and `mkFixTableFast` -/

/-- Decode a pool stored as a `List Nat` of `Vec` IDs (`v_real = v - 4096`, `off = 0`). -/
def decodePoolList (vecs : T16 Vec) (p : List Nat) : List DP10 :=
  p.map fun vid => decodeVec 0 (vecs.get vid)

/-- Witness-free pool-to-pool transition check using `stepVecNat` (NO `insertMax`, NO witnesses!). -/
def checkPoolStepFast (vecs : T16 Vec) (p : RunColParams) (p1 p2 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := stepVecNat p (vecs.get svid) .e
    p2.any fun dvid => vecLeBool (vecs.get dvid) out

theorem checkPoolStepFast_sound {vecs : T16 Vec} {p : RunColParams} {p1 p2 : List Nat}
    (h : checkPoolStepFast vecs p p1 p2 = true) :
    (decodePoolList vecs p1).all (fun d =>
      (decodePoolList vecs p2).any fun w => DP10.leShiftBool 0 w (stepColP p d)) = true := by
  unfold decodePoolList
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp h svid hsv_mem
  obtain ⟨dvid, hdv_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  exact ⟨decodeVec 0 (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv_mem, rfl⟩,
    vecLeBool_stepVecNat_sound hle⟩

/-- Universal backward-dead sink pool `[0]` (where `vecs.get 0 = .e`) dominates EVERY `DP10` pool! -/
theorem poolLeBool_sink_pool {vecs : T16 Vec} (h0 : vecs.get 0 = .e) (P : List DP10) :
    poolLeBool DP10.leBool (decodePoolList vecs [0]) P = true := by
  unfold poolLeBool decodePoolList
  rw [List.all_eq_true]; intro d _
  rw [List.any_eq_true]
  refine ⟨[], by simp [h0, decodeVec], ?_⟩
  simp [DP10.leBool, AssocDP.leBool]

/-- Universal sink pool `[0]` satisfies `checkFixEdge` for EVERY source pool and `RunColParams`! -/
theorem checkFixEdge_sink_pool {vecs : T16 Vec} (h0 : vecs.get 0 = .e) (p : RunColParams) (P : List DP10) :
    P.all (fun d => (decodePoolList vecs [0]).any fun w => DP10.leShiftBool 0 w (stepColP p d)) = true := by
  rw [List.all_eq_true]; intro d _
  rw [List.any_eq_true]
  exact ⟨[], by simp [decodePoolList, h0, decodeVec], rfl⟩

/-- Construct a standard `FixPoolTable` from `T16 Vec`, `T16 (List Nat)` pools, a per-node pool-ID
function `nodePool : Nat → Nat`, an `rcpTable : T16 RunColParams`, and an adjacency list tree
`adj : T16 (List (Nat × Nat))` storing `(dst_cid, rcp_id)` pairs. -/
def mkFixTableFast (N : Nat) (vecs : T16 Vec) (pools : T16 (List Nat))
    (nodePool : Nat → Nat) (rcpTable : T16 RunColParams) (adj : T16 (List (Nat × Nat))) : FixPoolTable where
  pools := List.ofFn fun i : Fin N => decodePoolList vecs (pools.get (nodePool i.val))
  edges := (List.range N).flatMap fun c1 =>
    (adj.get c1).map fun e => (c1, e.1, rcpTable.get e.2)

theorem mkFixTableFast_poolAt {N : Nat} {vecs : T16 Vec} {pools : T16 (List Nat)}
    {nodePool : Nat → Nat} {rcpTable : T16 RunColParams} {adj : T16 (List (Nat × Nat))}
    {cid : Nat} (hlt : cid < N) :
    (mkFixTableFast N vecs pools nodePool rcpTable adj).poolAt cid =
      decodePoolList vecs (pools.get (nodePool cid)) := by
  unfold FixPoolTable.poolAt mkFixTableFast
  simp [List.getD_eq_getElem?_getD, hlt]

theorem mkFixTableFast_mem_edges {N : Nat} {vecs : T16 Vec} {pools : T16 (List Nat)}
    {nodePool : Nat → Nat} {rcpTable : T16 RunColParams} {adj : T16 (List (Nat × Nat))}
    {c1 c2 rcpId : Nat} (hlt : c1 < N) (hmem : (c2, rcpId) ∈ adj.get c1) :
    (c1, c2, rcpTable.get rcpId) ∈ (mkFixTableFast N vecs pools nodePool rcpTable adj).edges := by
  unfold mkFixTableFast
  rw [List.mem_flatMap]
  exact ⟨c1, List.mem_range.mpr hlt, List.mem_map.mpr ⟨(c2, rcpId), hmem, rfl⟩⟩

theorem mkFixTableFast_closedOK {N : Nat} {vecs : T16 Vec} {pools : T16 (List Nat)}
    {nodePool : Nat → Nat} {rcpTable : T16 RunColParams} {adj : T16 (List (Nat × Nat))}
    (h0v : vecs.get 0 = .e) (h0p : pools.get 0 = [0])
    (hchk : ∀ c1 < N, ∀ e ∈ adj.get c1,
      e.1 < N ∧
      (nodePool e.1 = 0 ∨
        checkPoolStepFast vecs (rcpTable.get e.2) (pools.get (nodePool c1)) (pools.get (nodePool e.1)) = true)) :
    (mkFixTableFast N vecs pools nodePool rcpTable adj).closedOK = true := by
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  intro ed hed
  have hed' : ed ∈ (List.range N).flatMap fun c1 =>
      (adj.get c1).map fun e => (c1, e.1, rcpTable.get e.2) := hed
  rw [List.mem_flatMap] at hed'
  obtain ⟨c1, hc1_mem, hed''⟩ := hed'
  have hc1 : c1 < N := List.mem_range.mp hc1_mem
  obtain ⟨⟨c2, rcpId⟩, he_mem, rfl⟩ := List.mem_map.mp hed''
  obtain ⟨hc2, hok⟩ := hchk c1 hc1 (c2, rcpId) he_mem
  unfold checkFixEdge
  rw [mkFixTableFast_poolAt hc1, mkFixTableFast_poolAt hc2]
  rcases hok with hsink | hstep
  · rw [hsink, h0p]; exact checkFixEdge_sink_pool h0v _ _
  · exact checkPoolStepFast_sound hstep

/-! ## Section 3: Witness-Free Single-Pass `DP13` Extraction Checkers -/

/-- Check `DP13.leBool w d = true` against a non-deduplicated list `out : List (State13 × Int)`
of valid lower-bound `(s, sc)` pairs for `d`. -/
def dp13LeList (w : DP13) (out : List (State13 × Int)) : Bool :=
  State13.all.all fun s =>
    let v := w.get s
    decide (v ≤ NEG) || out.any (fun p => (p.1 == s) && decide (v ≤ p.2))

theorem dp13_leBool_of_dp13LeList {w d : DP13} {out : List (State13 × Int)}
    (hsound : ∀ p ∈ out, p.2 ≤ d.get p.1)
    (hneg : ∀ s : State13, NEG ≤ d.get s)
    (hle : dp13LeList w out = true) :
    DP13.leBool w d = true := by
  apply dp13_leBool_of_forall
  intro s
  have hs := List.all_eq_true.mp hle s (State13.mem_all s)
  rw [Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hleN | hany
  · exact le_trans hleN (hneg s)
  · obtain ⟨⟨s', v'⟩, hm', hc⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨rfl, hle'⟩
    exact le_trans hle' (hsound (s', v') hm')

private lemma extractRunToFrontier_ge_neg
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {end_ext : Nat} {d : DP10} (s : State13) :
    NEG ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get s := by
  exact extractRunToFrontier_ge_of_wit (src_idx := 0) (ch := 0) (by simp [checkExtractEntry])

/-- Single-pass 4-choice extraction of a `Vec` (`off = 0`) into `List (State13 × Int)`. -/
def extractFrontierVecList (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) : Vec → List (State13 × Int) → List (State13 × Int)
  | .e, acc => acc
  | .c k vn tl, acc =>
    let v : Int := (vn : Int) - 4096
    let addChoice (xp_b : Bool) (a : List (State13 × Int)) : List (State13 × Int) :=
      let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b
      if r1.2 ≤ NEG then a
      else
        let r2f := stepPbToEndEdge r1.1 r1.2 end_ext false
        let a1 := if r2f.2 ≤ NEG then a else r2f :: a
        if r1.1.xp then a1
        else
          let r2t := stepPbToEndEdge r1.1 r1.2 end_ext true
          if r2t.2 ≤ NEG then a1 else r2t :: a1
    extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext tl
      (addChoice true (addChoice false acc))

private lemma extractFrontierVecList_sound
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {end_ext : Nat} {u : Vec} {d : DP10} {acc : List (State13 × Int)}
    (hsub : ∀ k vn, vecMem k vn u → (k, (vn : Int) - 4096) ∈ d)
    (hacc : ∀ p ∈ acc, p.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get p.1) :
    ∀ p ∈ extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext u acc,
      p.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get p.1 := by
  induction u generalizing acc with
  | e => exact hacc
  | c k vn tl ih =>
    unfold extractFrontierVecList
    have hmem_d : (k, (vn : Int) - 4096) ∈ d := hsub k vn (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem_d
    have hadd : ∀ (xp_b : Bool) (a : List (State13 × Int)),
        (∀ p ∈ a, p.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get p.1) →
        ∀ p ∈ (let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k ((vn : Int) - 4096) xp_b
               if r1.2 ≤ NEG then a
               else
                 let r2f := stepPbToEndEdge r1.1 r1.2 end_ext false
                 let a1 := if r2f.2 ≤ NEG then a else r2f :: a
                 if r1.1.xp then a1
                 else
                   let r2t := stepPbToEndEdge r1.1 r1.2 end_ext true
                   if r2t.2 ≤ NEG then a1 else r2t :: a1),
          p.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get p.1 := by
      intro xp_b a ha p hp
      dsimp only at hp
      set r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k ((vn : Int) - 4096) xp_b
      by_cases h1 : r1.2 ≤ NEG
      · simp only [h1, ↓reduceIte] at hp; exact ha p hp
      · simp only [h1, ↓reduceIte] at hp
        have hch : ∀ (xp_e : Bool), (r1.1.xp && xp_e) = false →
            ¬ (stepPbToEndEdge r1.1 r1.2 end_ext xp_e).2 ≤ NEG →
            (stepPbToEndEdge r1.1 r1.2 end_ext xp_e).2 ≤
              (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get
                (stepPbToEndEdge r1.1 r1.2 end_ext xp_e).1 := by
          intro xp_e hno hgt2
          let ch : Nat := (if xp_b then 2 else 0) + (if xp_e then 1 else 0)
          have hxb : decide (2 ≤ ch) = xp_b := by cases xp_b <;> cases xp_e <;> decide
          have hxe : decide (ch % 2 = 1) = xp_e := by cases xp_b <;> cases xp_e <;> decide
          refine extractRunToFrontier_ge_of_wit (src_idx := idx) (ch := ch) ?_
          unfold checkExtractEntry
          simp only [hgt2, ↓reduceIte, hidx, hxb, hxe]
          change (if decide (r1.2 ≤ NEG) || (r1.1.xp && xp_e) then false else _) = true
          simp [h1, hno]
          exact ⟨rfl, le_refl _⟩
        have ha1 : ∀ q ∈ (if (stepPbToEndEdge r1.1 r1.2 end_ext false).2 ≤ NEG then a
            else stepPbToEndEdge r1.1 r1.2 end_ext false :: a),
            q.2 ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get q.1 := by
          intro q hq
          by_cases h2f : (stepPbToEndEdge r1.1 r1.2 end_ext false).2 ≤ NEG
          · simp only [h2f, ↓reduceIte] at hq; exact ha q hq
          · simp only [h2f, ↓reduceIte, List.mem_cons] at hq
            rcases hq with rfl | hqa
            · exact hch false (by simp) h2f
            · exact ha q hqa
        cases hxp : r1.1.xp with
        | true => simp only [hxp, ↓reduceIte] at hp; exact ha1 p hp
        | false =>
          simp only [hxp, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases h2t : (stepPbToEndEdge r1.1 r1.2 end_ext true).2 ≤ NEG
          · simp only [h2t, ↓reduceIte] at hp; exact ha1 p hp
          · simp only [h2t, ↓reduceIte, List.mem_cons] at hp
            rcases hp with rfl | hqa1
            · exact hch true (by simp [hxp]) h2t
            · exact ha1 p hqa1
    exact ih (fun k' vn' hm => hsub k' vn' (Or.inr hm)) (hadd true _ (hadd false _ hacc))

/-- Witness-free pool extraction check for `poolExtractRunToFrontier` into `P_out : List DP13`. -/
def checkPoolExtractFrontierFast (vecs : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) (P_out : List DP13) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext (vecs.get svid) []
    P_out.any fun w => dp13LeList w out

theorem checkPoolExtractFrontierFast_sound {vecs : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {end_ext : Nat} {P_out : List DP13} {p1 : List Nat}
    (h : checkPoolExtractFrontierFast vecs M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext P_out p1 = true) :
    poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
        (decodePoolList vecs p1)) = true := by
  unfold poolExtractRunToFrontier
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolList
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp h svid hsv_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, dp13_leBool_of_dp13LeList ?_ extractRunToFrontier_ge_neg hle⟩
  exact extractFrontierVecList_sound (fun _ _ hm => vec_mem_decodeVec hm) (fun _ hp => by cases hp)

/-- Single-pass witness-free extraction for `extractRunToM1In` (Frontier + Branch B). -/
def extractM1InVecList (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (u : Vec) : List (State13 × Int) :=
  let base := extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 u []
  if st_M_is_3 then base
  else
    let rec addB : Vec → List (State13 × Int) → List (State13 × Int)
      | .e, acc => acc
      | .c k vn tl, acc =>
        let v : Int := (vn : Int) - 4096
        if v ≤ NEG || k.xq then addB tl acc
        else
          let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
          let r_M_op : Bool := has_L_M && !t_Mm1_ex
          let sc_b : Int :=
            v +
            (if s_Mm1_op && k.cs then W_N else 0) +
            (if r_M_op && k.cr then W_N else 0) +
            (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
          let sc_q : Int := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
          addB tl ((.off true true true, sc_q) :: acc)
    addB u base

private lemma foldl_max_ge_init'' {α : Type*} (l : List α) (f : α → Int) (a : Int) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_refl _
  | cons _ tl ih => exact le_trans (le_max_left _ _) (ih _)

private lemma foldl_max_ge_mem'' {α : Type*} {l : List α} {f : α → Int} {x : α}
    (hx : x ∈ l) (a : Int) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons _ tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init'' tl f _)
    · exact ih htl _

private lemma extractM1In_ge_frontier
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool} {d : DP10} (s : State13) :
    (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d).get s ≤
      (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d).get s := by
  unfold extractRunToM1In
  rw [DP13.get_ofFn]
  split_ifs
  · exact le_max_left _ _
  · exact le_refl _

private lemma extractRunM1BranchBScore_ge_mem
    {M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex : Bool} {d : DP10} {k : State10} {v : Int}
    (hm : (k, v) ∈ d) (hng : ¬ v ≤ NEG) (hxq : k.xq = false) :
    let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
    let r_M_op : Bool := has_L_M && !t_Mm1_ex
    let sc_b : Int :=
      v + (if s_Mm1_op && k.cs then W_N else 0) + (if r_M_op && k.cr then W_N else 0) +
      (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
    sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0) ≤
      extractRunM1BranchBScore M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex false d := by
  unfold extractRunM1BranchBScore
  simp only [Bool.false_eq_true, ↓reduceIte]
  let f : State10 × Int → Int := fun kv =>
    if kv.2 ≤ NEG || kv.1.xq then NEG
    else
      let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
      let r_M_op : Bool := has_L_M && !t_Mm1_ex
      let sc_b : Int :=
        kv.2 + (if s_Mm1_op && kv.1.cs then W_N else 0) + (if r_M_op && kv.1.cr then W_N else 0) +
        (if t_Mm1_ex && !kv.1.xt && kv.1.ct then W_N else 0)
      sc_b + W_S + 4 * W_N + (if !kv.1.xp && kv.1.cp then W_N else 0)
  have hge_init : ∀ (xs : DP10) (a : Int),
      a ≤ xs.foldl (fun acc kv =>
        if kv.2 ≤ NEG || kv.1.xq then acc
        else
          let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
          let r_M_op : Bool := has_L_M && !t_Mm1_ex
          let sc_b : Int :=
            kv.2 + (if s_Mm1_op && kv.1.cs then W_N else 0) + (if r_M_op && kv.1.cr then W_N else 0) +
            (if t_Mm1_ex && !kv.1.xt && kv.1.ct then W_N else 0)
          max acc (sc_b + W_S + 4 * W_N + (if !kv.1.xp && kv.1.cp then W_N else 0))) a := by
    intro xs; induction xs with
    | nil => intro _; exact le_refl _
    | cons hd tl ih =>
      intro a; simp only [List.foldl_cons]
      by_cases hc : (decide (hd.2 ≤ NEG) || hd.1.xq) = true
      · simp only [hc, ↓reduceIte]; exact ih _
      · simp only [hc]; exact le_trans (le_max_left _ _) (ih _)
  suffices ∀ (xs : DP10) (a : Int), (k, v) ∈ xs →
      f (k, v) ≤ xs.foldl (fun acc kv =>
        if kv.2 ≤ NEG || kv.1.xq then acc
        else
          let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
          let r_M_op : Bool := has_L_M && !t_Mm1_ex
          let sc_b : Int :=
            kv.2 + (if s_Mm1_op && kv.1.cs then W_N else 0) + (if r_M_op && kv.1.cr then W_N else 0) +
            (if t_Mm1_ex && !kv.1.xt && kv.1.ct then W_N else 0)
          max acc (sc_b + W_S + 4 * W_N + (if !kv.1.xp && kv.1.cp then W_N else 0))) a by
    have hres := this d NEG hm
    simpa [f, hng, hxq] using hres
  intro xs; induction xs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro a h; simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · have hcond : (v ≤ NEG || k.xq) = false := by simp [hng, hxq]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine le_trans ?_ (hge_init tl _)
      dsimp only [f]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact le_max_right _ _
    · exact ih _ htl

def checkPoolExtractM1InFast (vecs : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (P_out : List DP13) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractM1InVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 (vecs.get svid)
    P_out.any fun w => dp13LeList w out

theorem checkPoolExtractM1InFast_sound {vecs : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {P_out : List DP13} {p1 : List Nat}
    (h : checkPoolExtractM1InFast vecs M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P_out p1 = true) :
    poolLeBool DP13.leBool P_out
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
        (decodePoolList vecs p1)) = true := by
  unfold poolExtractRunToM1In
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolList
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp h svid hsv_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, dp13_leBool_of_dp13LeList ?_
    (fun s => le_trans (extractRunToFrontier_ge_neg s) (extractM1In_ge_frontier s)) hle⟩
  unfold extractM1InVecList
  have hbase : ∀ p ∈ extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 (vecs.get svid) [],
      p.2 ≤ (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 (decodeVec 0 (vecs.get svid))).get p.1 := by
    intro p hp
    exact le_trans
      (extractFrontierVecList_sound (fun _ _ hm => vec_mem_decodeVec hm) (fun _ h => by cases h) p hp)
      (extractM1In_ge_frontier p.1)
  cases h3 : st_M_is_3 with
  | true =>
    rw [h3] at hbase
    simpa only [↓reduceIte] using hbase
  | false =>
    rw [h3] at hbase
    simp only [Bool.false_eq_true, ↓reduceIte]
    suffices ∀ (u : Vec) (acc : List (State13 × Int)),
        (∀ k vn, vecMem k vn u → (k, (vn : Int) - 4096) ∈ decodeVec 0 (vecs.get svid)) →
        (∀ p ∈ acc, p.2 ≤ (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex false (decodeVec 0 (vecs.get svid))).get p.1) →
        ∀ p ∈ extractM1InVecList.addB M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex u acc,
          p.2 ≤ (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex false (decodeVec 0 (vecs.get svid))).get p.1 from
      this (vecs.get svid) _ (fun _ _ hm => vec_mem_decodeVec hm) hbase
    intro u; induction u with
    | e => intro acc _ hacc; exact hacc
    | c k vn tl ih =>
      intro acc hsub hacc
      unfold extractM1InVecList.addB
      by_cases hbad : ((vn : Int) - 4096 ≤ NEG || k.xq) = true
      · simp only [hbad, ↓reduceIte]
        exact ih acc (fun _ _ hm => hsub _ _ (Or.inr hm)) hacc
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hbad' : ¬ ((vn : Int) - 4096 ≤ NEG) ∧ k.xq = false := by
          cases hxq : k.xq <;> simp_all
        refine ih _ (fun _ _ hm => hsub _ _ (Or.inr hm)) fun p hp => ?_
        rcases List.mem_cons.mp hp with rfl | ha
        · dsimp only
          unfold extractRunToM1In
          rw [DP13.get_ofFn]
          simp only [beq_self_eq_true, ↓reduceIte]
          exact le_trans (extractRunM1BranchBScore_ge_mem (hsub k vn (Or.inl ⟨rfl, rfl⟩)) hbad'.1 hbad'.2) (le_max_right _ _)
        · exact hacc p ha

/-- Single-pass witness-free extraction for `m5e` / `mnte` end-defect exit:
`DPEval.poolStepPlain13 0 endTri true false (poolExtractRunToFrontier ... false 1 ...)`. -/
def extractEndDefectVecList (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool)
    (u : Vec) : List (State13 × Int) :=
  let mid := extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 u []
  mid.foldl (fun acc p =>
    let r0 := DP13.stepPlainEdge p.1 p.2 0 endTri true false false
    let a1 := if r0.2 ≤ NEG then acc else r0 :: acc
    if p.1.xp then a1
    else
      let r1 := DP13.stepPlainEdge p.1 p.2 0 endTri true false true
      if r1.2 ≤ NEG then a1 else r1 :: a1) []

private lemma stepPlain_ge_of_edge {d : DP13} {endTri : Bool} {s : State13} {v : Int} {xp_n : Bool}
    (hcs : s.cs = false) (hle : v ≤ d.get s) (hgt : NEG < v) (hno : ¬ (s.xp = true ∧ xp_n = true)) :
    (DP13.stepPlainEdge s v 0 endTri true false xp_n).2 ≤
      (DP13.stepPlain d 0 endTri true false).get (DP13.stepPlainEdge s v 0 endTri true false xp_n).1 := by
  have hd0 : v ≤ d.closeS.get s := by
    cases s with
    | empty => simp only [DP13.closeS, DP13.get_ofFn]; exact hle
    | off cp cq cs =>
      cases cs
      · simp only [DP13.closeS, DP13.get_ofFn]; exact le_trans hle (le_max_left _ _)
      · cases hcs
    | on cq cs =>
      cases cs
      · simp only [DP13.closeS, DP13.get_ofFn]; exact le_trans hle (le_max_left _ _)
      · cases hcs
  have hmem : (s, xp_n) ∈ DP13.stateBoolPairs := by
    unfold DP13.stateBoolPairs; rw [List.mem_flatMap]
    exact ⟨s, State13.mem_all s, by cases xp_n <;> simp⟩
  have hmono : (DP13.stepPlainEdge s v 0 endTri true false xp_n).1 =
      (DP13.stepPlainEdge s (d.closeS.get s) 0 endTri true false xp_n).1 ∧
      (DP13.stepPlainEdge s v 0 endTri true false xp_n).2 ≤
      (DP13.stepPlainEdge s (d.closeS.get s) 0 endTri true false xp_n).2 := by
    have h1 : ¬ v ≤ NEG := not_le.mpr hgt
    have h2 : ¬ d.closeS.get s ≤ NEG := not_le.mpr (lt_of_lt_of_le hgt hd0)
    have hxp : (s.xp && xp_n) = false := by cases hx : s.xp <;> cases xp_n <;> simp_all
    unfold DP13.stepPlainEdge
    simp only [h1, h2, hxp, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  rw [hmono.1]
  unfold DP13.stepPlain
  rw [DP13.get_ofFn]
  set tgt := (DP13.stepPlainEdge s (d.closeS.get s) 0 endTri true false xp_n).1
  have hstep := foldl_max_ge_mem'' (l := DP13.stateBoolPairs)
    (f := fun sb => let (t, sc) := DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) 0 endTri true false sb.2; if t == tgt then sc else NEG)
    hmem NEG
  exact le_trans hmono.2 (by simpa [tgt] using hstep)

private lemma extractFrontierVecList_cs_false
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {end_ext : Nat} {u : Vec} {acc : List (State13 × Int)}
    (hacc : ∀ p ∈ acc, p.1.cs = false ∧ NEG < p.2) :
    ∀ p ∈ extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false end_ext u acc,
      p.1.cs = false ∧ NEG < p.2 := by
  induction u generalizing acc with
  | e => exact hacc
  | c k vn tl ih =>
    unfold extractFrontierVecList
    have hadd : ∀ (xp_b : Bool) (a : List (State13 × Int)),
        (∀ p ∈ a, p.1.cs = false ∧ NEG < p.2) →
        ∀ p ∈ (let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false k ((vn : Int) - 4096) xp_b
               if r1.2 ≤ NEG then a
               else
                 let r2f := stepPbToEndEdge r1.1 r1.2 end_ext false
                 let a1 := if r2f.2 ≤ NEG then a else r2f :: a
                 if r1.1.xp then a1
                 else
                   let r2t := stepPbToEndEdge r1.1 r1.2 end_ext true
                   if r2t.2 ≤ NEG then a1 else r2t :: a1),
          p.1.cs = false ∧ NEG < p.2 := by
      intro xp_b a ha p hp
      dsimp only at hp
      set r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false k ((vn : Int) - 4096) xp_b
      have hr1cs : r1.1.cs = false := by
        unfold r1 extractRunToPbEntry
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      have hr2cs : ∀ b, (stepPbToEndEdge r1.1 r1.2 end_ext b).1.cs = false := by
        intro b; unfold stepPbToEndEdge; split_ifs <;> first | exact rfl | (simp only [hr1cs]; split_ifs <;> rfl)
      by_cases h1 : r1.2 ≤ NEG
      · simp only [h1, ↓reduceIte] at hp; exact ha p hp
      · simp only [h1, ↓reduceIte] at hp
        have ha1 : ∀ q ∈ (if (stepPbToEndEdge r1.1 r1.2 end_ext false).2 ≤ NEG then a
            else stepPbToEndEdge r1.1 r1.2 end_ext false :: a), q.1.cs = false ∧ NEG < q.2 := by
          intro q hq
          by_cases h2f : (stepPbToEndEdge r1.1 r1.2 end_ext false).2 ≤ NEG
          · simp only [h2f, ↓reduceIte] at hq; exact ha q hq
          · simp only [h2f, ↓reduceIte, List.mem_cons] at hq
            rcases hq with rfl | hqa; exact ⟨hr2cs false, not_le.mp h2f⟩; exact ha q hqa
        cases hxp : r1.1.xp with
        | true => simp only [hxp, ↓reduceIte] at hp; exact ha1 p hp
        | false =>
          simp only [hxp, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases h2t : (stepPbToEndEdge r1.1 r1.2 end_ext true).2 ≤ NEG
          · simp only [h2t, ↓reduceIte] at hp; exact ha1 p hp
          · simp only [h2t, ↓reduceIte, List.mem_cons] at hp
            rcases hp with rfl | hqa1; exact ⟨hr2cs true, not_le.mp h2t⟩; exact ha1 p hqa1
    exact ih (hadd true _ (hadd false _ hacc))

def checkPoolExtractEndDefectFast (vecs : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool)
    (P_out : List DP13) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractEndDefectVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri (vecs.get svid)
    P_out.any fun w => dp13LeList w out

theorem checkPoolExtractEndDefectFast_sound {vecs : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool}
    {P_out : List DP13} {p1 : List Nat}
    (h : checkPoolExtractEndDefectFast vecs M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri P_out p1 = true) :
    poolLeBool DP13.leBool P_out
      (DPEval.poolStepPlain13 0 endTri true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1
          (decodePoolList vecs p1))) = true := by
  unfold DPEval.poolStepPlain13 poolExtractRunToFrontier
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro d1 hd1
  obtain ⟨d0, hd0, rfl⟩ := mem_paretoMap hd1
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd0
  have h1 := List.all_eq_true.mp h svid hsv_mem
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp h1
  rw [List.any_eq_true]
  set dF := extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 (decodeVec 0 (vecs.get svid))
  refine ⟨w, hw_mem, dp13_leBool_of_dp13LeList ?_
    (fun s => by unfold DP13.stepPlain; rw [DP13.get_ofFn]; exact foldl_max_ge_init'' _ _ NEG) hle⟩
  unfold extractEndDefectVecList
  have hmid_le := extractFrontierVecList_sound (M_ge_2 := M_ge_2) (has_R_Mm1 := has_R_Mm1)
    (has_R_M := has_R_M) (has_L_M := has_L_M) (t_Mm1_ex := t_Mm1_ex) (st_M_is_3 := st_M_is_3)
    (leave_s := false) (end_ext := 1) (u := vecs.get svid) (d := decodeVec 0 (vecs.get svid)) (acc := [])
    (fun _ _ hm => vec_mem_decodeVec hm) (fun _ h => by cases h)
  have hmid_cs := extractFrontierVecList_cs_false (M_ge_2 := M_ge_2) (has_R_Mm1 := has_R_Mm1)
    (has_R_M := has_R_M) (has_L_M := has_L_M) (t_Mm1_ex := t_Mm1_ex) (st_M_is_3 := st_M_is_3)
    (end_ext := 1) (u := vecs.get svid) (acc := []) (fun _ h => by cases h)
  suffices ∀ (xs acc : List (State13 × Int)),
      (∀ p ∈ xs, p.2 ≤ dF.get p.1 ∧ p.1.cs = false ∧ NEG < p.2) →
      (∀ q ∈ acc, q.2 ≤ (DP13.stepPlain dF 0 endTri true false).get q.1) →
      ∀ q ∈ xs.foldl (fun acc p =>
        let r0 := DP13.stepPlainEdge p.1 p.2 0 endTri true false false
        let a1 := if r0.2 ≤ NEG then acc else r0 :: acc
        if p.1.xp then a1
        else
          let r1 := DP13.stepPlainEdge p.1 p.2 0 endTri true false true
          if r1.2 ≤ NEG then a1 else r1 :: a1) acc,
        q.2 ≤ (DP13.stepPlain dF 0 endTri true false).get q.1 from
    this _ [] (fun p hp => ⟨hmid_le p hp, (hmid_cs p hp).1, (hmid_cs p hp).2⟩) (fun _ h => by cases h)
  intro xs; induction xs with
  | nil => intro acc _ hacc; exact hacc
  | cons p tl ih =>
    intro acc hxs hacc
    simp only [List.foldl_cons]
    obtain ⟨hle_p, hcs_p, hgt_p⟩ := hxs p (List.mem_cons_self ..)
    refine ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) fun q hq => ?_
    have ha1 : ∀ r ∈ (if (DP13.stepPlainEdge p.1 p.2 0 endTri true false false).2 ≤ NEG then acc
        else DP13.stepPlainEdge p.1 p.2 0 endTri true false false :: acc),
        r.2 ≤ (DP13.stepPlain dF 0 endTri true false).get r.1 := by
      intro r hr
      by_cases h0 : (DP13.stepPlainEdge p.1 p.2 0 endTri true false false).2 ≤ NEG
      · simp only [h0, ↓reduceIte] at hr; exact hacc r hr
      · simp only [h0, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hra
        · exact stepPlain_ge_of_edge hcs_p hle_p hgt_p (by simp)
        · exact hacc r hra
    cases hxp : p.1.xp with
    | true => simp only [hxp, ↓reduceIte] at hq; exact ha1 q hq
    | false =>
      simp only [hxp, Bool.false_eq_true, ↓reduceIte] at hq
      by_cases h1' : (DP13.stepPlainEdge p.1 p.2 0 endTri true false true).2 ≤ NEG
      · simp only [h1', ↓reduceIte] at hq; exact ha1 q hq
      · simp only [h1', ↓reduceIte, List.mem_cons] at hq
        rcases hq with rfl | hra1
        · exact stepPlain_ge_of_edge hcs_p hle_p hgt_p (by simp [hxp])
        · exact ha1 q hra1

/-! ## Section 4: Fast Zero-`paretoAdd` Helpers, `bsearchT16_24`, & Deduped Pool-Edge `closedOK` -/

theorem poolLeBool_paretoMap_fast_dp10 {α : Type} {f : α → DP10} {P_cert : List DP10} {P_in : List α}
    (h : P_in.all (fun d => P_cert.any (fun w => DP10.leBool w (f d))) = true) :
    poolLeBool DP10.leBool P_cert (paretoMap DP10.leBool f P_in) = true :=
  poolLeBool_paretoMap_of_forall h

theorem poolLeBool_paretoMap2_fast {α β γ : Type} {leB : γ → γ → Bool} {leB' : β → β → Bool}
    {f : α → β} {g : β → γ} {A : List γ} {P : List α}
    (h : P.all (fun x => A.any (fun a => leB a (g (f x)))) = true) :
    poolLeBool leB A (paretoMap leB g (paretoMap leB' f P)) = true := by
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_paretoMap hb
  exact List.all_eq_true.mp h x hx

theorem poolLeBool_paretoMap3_fast {α β γ δ : Type}
    {leB : δ → δ → Bool} {leB2 : γ → γ → Bool} {leB1 : β → β → Bool}
    {f : α → β} {g : β → γ} {k : γ → δ} {A : List δ} {P : List α}
    (h : P.all (fun x => A.any (fun a => leB a (k (g (f x))))) = true) :
    poolLeBool leB A (paretoMap leB k (paretoMap leB2 g (paretoMap leB1 f P))) = true := by
  apply poolLeBool_paretoMap2_fast
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_paretoMap hb
  exact List.all_eq_true.mp h x hx

theorem poolLeBool_paretoMap4_fast {α β γ δ ε : Type}
    {leB : ε → ε → Bool} {leB3 : δ → δ → Bool} {leB2 : γ → γ → Bool} {leB1 : β → β → Bool}
    {f : α → β} {g : β → γ} {k : γ → δ} {m : δ → ε} {A : List ε} {P : List α}
    (h : P.all (fun x => A.any (fun a => leB a (m (k (g (f x)))))) = true) :
    poolLeBool leB A (paretoMap leB m (paretoMap leB3 k (paretoMap leB2 g (paretoMap leB1 f P)))) = true := by
  apply poolLeBool_paretoMap3_fast
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_paretoMap hb
  exact List.all_eq_true.mp h x hx

/-- Pure `Nat.ble`/`Nat.beq` 24-step binary search on a `T16 Nat` table (up to `2^24 = 16,777,216` entries).
Returns `idx < N` with `t.get idx = key`, or `N` if not found. -/
def bsearchT16Go24 (t : T16 Nat) (N key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ =>
    match bAnd (Nat.ble (Nat.succ lo) N) (Nat.beq (t.get lo) key) with
    | true => lo
    | false => N
  | fuel + 1, lo, hi =>
    match Nat.ble hi lo with
    | true => N
    | false =>
      let mid := Nat.div (Nat.add lo hi) 2
      let v := t.get mid
      match Nat.ble (Nat.succ key) v with
      | true => bsearchT16Go24 t N key fuel lo mid
      | false =>
        match Nat.ble (Nat.succ v) key with
        | true => bsearchT16Go24 t N key fuel (Nat.succ mid) hi
        | false =>
          match Nat.ble (Nat.succ mid) N with
          | true => mid
          | false => N

def bsearchT16_24 (t : T16 Nat) (N key : Nat) : Nat :=
  bsearchT16Go24 t N key 24 0 N

private lemma bsearchT16Go24_sound {t : T16 Nat} {N key fuel lo hi : Nat}
    (h : bsearchT16Go24 t N key fuel lo hi < N) :
    t.get (bsearchT16Go24 t N key fuel lo hi) = key := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold bsearchT16Go24 at h ⊢
    cases h1 : Nat.ble (Nat.succ lo) N <;> cases h2 : Nat.beq (t.get lo) key <;>
      simp [bAnd, h1, h2] at h ⊢
    exact Nat.beq_eq.mp h2
  | succ f ih =>
    unfold bsearchT16Go24 at h ⊢
    dsimp only at h ⊢
    cases hle : Nat.ble hi lo with
    | true => simp only [hle] at h; exact absurd h (Nat.lt_irrefl N)
    | false =>
      simp only [hle] at h ⊢
      cases hlt : Nat.ble (Nat.succ key) (t.get (Nat.div (Nat.add lo hi) 2)) with
      | true => simp only [hlt] at h ⊢; exact ih h
      | false =>
        simp only [hlt] at h ⊢
        cases hgt : Nat.ble (Nat.succ (t.get (Nat.div (Nat.add lo hi) 2))) key with
        | true => simp only [hgt] at h ⊢; exact ih h
        | false =>
          simp only [hgt] at h ⊢
          cases hmid : Nat.ble (Nat.succ (Nat.div (Nat.add lo hi) 2)) N with
          | false => simp only [hmid] at h; exact absurd h (Nat.lt_irrefl N)
          | true =>
            simp only [hmid] at h ⊢
            have h1 : ¬ key + 1 ≤ t.get (Nat.div (Nat.add lo hi) 2) := by
              intro h'; exact absurd (Nat.ble_eq.mpr h') (by rw [hlt]; decide)
            have h2 : ¬ t.get (Nat.div (Nat.add lo hi) 2) + 1 ≤ key := by
              intro h'; exact absurd (Nat.ble_eq.mpr h') (by rw [hgt]; decide)
            omega

theorem bsearchT16_24_sound {t : T16 Nat} {N key : Nat}
    (h : bsearchT16_24 t N key < N) :
    t.get (bsearchT16_24 t N key) = key :=
  bsearchT16Go24_sound h

/-- Sparse `(iid, g) ↦ poolId` lookup over sorted `liveKey`/`livePool` tables, returning `0` (sink) when absent. -/
def nodePoolOf (liveKey livePool : T16 Nat) (L stride iid g : Nat) : Nat :=
  let idx := bsearchT16_24 liveKey L (Nat.add (Nat.mul iid stride) g)
  match Nat.ble (Nat.succ idx) L with
  | true => livePool.get idx
  | false => 0

theorem nodePoolOf_ne_zero {liveKey livePool : T16 Nat} {L stride iid g : Nat}
    (hne : nodePoolOf liveKey livePool L stride iid g ≠ 0) :
    ∃ idx < L, liveKey.get idx = iid * stride + g ∧
      livePool.get idx = nodePoolOf liveKey livePool L stride iid g := by
  unfold nodePoolOf at hne ⊢
  dsimp only at hne ⊢
  set idx := bsearchT16_24 liveKey L (Nat.add (Nat.mul iid stride) g)
  cases hlt : Nat.ble (Nat.succ idx) L with
  | false => simp only [hlt] at hne; exact absurd rfl hne
  | true =>
    have hidx : idx < L := Nat.le_of_ble_eq_true hlt
    refine ⟨idx, hidx, bsearchT16_24_sound hidx, ?_⟩
    simp

/-- Pack a deduplicated pool-edge triple `(rcpId, p1, p2)` into a single small `Nat`. -/
@[inline] def packEdge (M_p rcp p1 p2 : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.add (Nat.mul rcp M_p) p1) M_p) p2

/-- Check a single deduplicated pool edge at index `j` of `pEdgeKey`. -/
def checkPEdgeAt (vecs : T16 Vec) (pools : T16 (List Nat)) (rcpTable : T16 RunColParams)
    (pEdgeKey : T16 Nat) (M_p j : Nat) : Bool :=
  let k := pEdgeKey.get j
  let q := Nat.div k M_p
  let p2 := Nat.mod k M_p
  let rcp := Nat.div q M_p
  let p1 := Nat.mod q M_p
  checkPoolStepFast vecs (rcpTable.get rcp) (pools.get p1) (pools.get p2)

/-- Check that every incoming master-graph edge `(g1, rcpId) ∈ revAdj.get g2` into live entry `idx`
appears in the deduplicated `pEdgeKey` table (integer binary-search only — zero `DP10` steps!). -/
def checkLiveRevOne (liveKey livePool pEdgeKey : T16 Nat)
    (revAdj : T16 (List (Nat × Nat))) (L N_pe stride M_p idx : Nat) : Bool :=
  let key := liveKey.get idx
  let iid := Nat.div key stride
  let g2 := Nat.mod key stride
  let p2 := livePool.get idx
  bAnd (Nat.ble (Nat.succ p2) M_p)
    ((revAdj.get g2).all fun e =>
      let p1 := nodePoolOf liveKey livePool L stride iid e.1
      bAnd (Nat.ble (Nat.succ p1) M_p)
        (Nat.ble (Nat.succ (bsearchT16_24 pEdgeKey N_pe (packEdge M_p e.2 p1 p2))) N_pe))

/-- Pure `Nat`-recursion range checker (`f start && ... && f (start + len - 1)`). -/
def checkRangeFast (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, len + 1 =>
    match f start with
    | true => checkRangeFast f (Nat.succ start) len
    | false => false

theorem checkRangeFast_sound {f : Nat → Bool} {start len i : Nat}
    (h : checkRangeFast f start len = true) (hlo : start ≤ i) (hhi : i < start + len) :
    f i = true := by
  induction len generalizing start with
  | zero => omega
  | succ n ih =>
    unfold checkRangeFast at h
    cases hf : f start with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf] at h
      by_cases h0 : i = start
      · subst h0; exact hf
      · exact ih h (by omega) (by omega)

/-- **Master Deduped-Edge `closedOK` Theorem:**
Proves `(mkFixTableFast ... (nodePoolOf ... iid) ...).closedOK = true` for EVERY input `iid`
from: (1) master-graph reverse-edge symmetry `hsym`, (2) deduplicated pool-edge verification `hpe`,
and (3) live-node reverse-edge membership `hrev`! -/
theorem mkFixTableFast_closedOK_of_rev
    {N_G L N_pe stride M_p : Nat} {vecs : T16 Vec} {pools : T16 (List Nat)}
    {rcpTable : T16 RunColParams} {adj revAdj : T16 (List (Nat × Nat))}
    {liveKey livePool pEdgeKey : T16 Nat}
    (h0v : vecs.get 0 = .e) (h0p : pools.get 0 = [0])
    (hM : 0 < M_p) (hS : 0 < stride) (hG_le : N_G ≤ stride)
    (hsym : ∀ g1 < N_G, ∀ e ∈ adj.get g1, e.1 < N_G ∧ (g1, e.2) ∈ revAdj.get e.1)
    (hpe : ∀ j < N_pe, checkPEdgeAt vecs pools rcpTable pEdgeKey M_p j = true)
    (hrev : ∀ idx < L, checkLiveRevOne liveKey livePool pEdgeKey revAdj L N_pe stride M_p idx = true)
    (iid : Nat) :
    (mkFixTableFast N_G vecs pools (nodePoolOf liveKey livePool L stride iid) rcpTable adj).closedOK = true := by
  apply mkFixTableFast_closedOK h0v h0p
  intro g1 hg1 e he
  obtain ⟨hg2, hrev_mem⟩ := hsym g1 hg1 e he
  refine ⟨hg2, ?_⟩
  by_cases hp2 : nodePoolOf liveKey livePool L stride iid e.1 = 0
  · exact Or.inl hp2
  · right
    obtain ⟨idx, hidx_lt, hkey_eq, hval_eq⟩ := nodePoolOf_ne_zero hp2
    have hcr := hrev idx hidx_lt
    unfold checkLiveRevOne at hcr
    dsimp only at hcr
    have hg2_lt_s : e.1 < stride := Nat.lt_of_lt_of_le hg2 hG_le
    have hdiv : Nat.div (liveKey.get idx) stride = iid := by
      change (liveKey.get idx) / stride = iid
      rw [hkey_eq, Nat.mul_comm iid stride, Nat.mul_add_div hS, Nat.div_eq_of_lt hg2_lt_s, Nat.add_zero]
    have hmod : Nat.mod (liveKey.get idx) stride = e.1 := by
      change (liveKey.get idx) % stride = e.1
      rw [hkey_eq, Nat.mul_comm iid stride, Nat.mul_add_mod, Nat.mod_eq_of_lt hg2_lt_s]
    rw [hdiv, hmod, hval_eq] at hcr
    set p2 := nodePoolOf liveKey livePool L stride iid e.1
    cases hp2_lt_b : Nat.ble (Nat.succ p2) M_p with
    | false => rw [hp2_lt_b] at hcr; cases hcr
    | true =>
      rw [hp2_lt_b] at hcr; dsimp only [bAnd] at hcr
      have hp2_lt : p2 < M_p := Nat.le_of_ble_eq_true hp2_lt_b
      have h1 := List.all_eq_true.mp hcr (g1, e.2) hrev_mem
      set p1 := nodePoolOf liveKey livePool L stride iid g1
      cases hp1_lt_b : Nat.ble (Nat.succ p1) M_p with
      | false => rw [hp1_lt_b] at h1; cases h1
      | true =>
        rw [hp1_lt_b] at h1; dsimp only [bAnd] at h1
        have hp1_lt : p1 < M_p := Nat.le_of_ble_eq_true hp1_lt_b
        set j := bsearchT16_24 pEdgeKey N_pe (packEdge M_p e.2 p1 p2)
        have hj_lt : j < N_pe := Nat.le_of_ble_eq_true h1
        have hj_eq : pEdgeKey.get j = packEdge M_p e.2 p1 p2 := bsearchT16_24_sound hj_lt
        have hstep := hpe j hj_lt
        unfold checkPEdgeAt at hstep
        rw [hj_eq] at hstep
        unfold packEdge at hstep
        have hq_eq : Nat.div (Nat.add (Nat.mul (Nat.add (Nat.mul e.2 M_p) p1) M_p) p2) M_p = e.2 * M_p + p1 := by
          change ((e.2 * M_p + p1) * M_p + p2) / M_p = e.2 * M_p + p1
          rw [Nat.mul_comm (e.2 * M_p + p1) M_p, Nat.mul_add_div hM, Nat.div_eq_of_lt hp2_lt, Nat.add_zero]
        have hp2_eq : Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul e.2 M_p) p1) M_p) p2) M_p = p2 := by
          change ((e.2 * M_p + p1) * M_p + p2) % M_p = p2
          rw [Nat.mul_comm (e.2 * M_p + p1) M_p, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2_lt]
        have hrcp_eq : Nat.div (e.2 * M_p + p1) M_p = e.2 := by
          change (e.2 * M_p + p1) / M_p = e.2
          rw [Nat.mul_comm e.2 M_p, Nat.mul_add_div hM, Nat.div_eq_of_lt hp1_lt, Nat.add_zero]
        have hp1_eq : Nat.mod (e.2 * M_p + p1) M_p = p1 := by
          change (e.2 * M_p + p1) % M_p = p1
          rw [Nat.mul_comm e.2 M_p, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1_lt]
        simpa only [hq_eq, hp2_eq, hrcp_eq, hp1_eq] using hstep

/-- Grouped witness-free pool step: runs `stepVecNat` ONCE per `(p, svid)` for ALL `p2 ∈ p2s`! -/
def checkPoolStepMultiFast (vecs : T16 Vec) (pools : T16 (List Nat)) (p : RunColParams)
    (p1 : List Nat) (p2s : List Nat) : Bool :=
  p1.all fun svid =>
    let out := stepVecNat p (vecs.get svid) .e
    p2s.all fun p2 =>
      (pools.get p2).any fun dvid => vecLeBool (vecs.get dvid) out

theorem checkPoolStepMultiFast_sound {vecs : T16 Vec} {pools : T16 (List Nat)} {p : RunColParams}
    {p1 p2s : List Nat} {p2 : Nat}
    (h : checkPoolStepMultiFast vecs pools p p1 p2s = true) (hm : p2 ∈ p2s) :
    checkPoolStepFast vecs p p1 (pools.get p2) = true := by
  unfold checkPoolStepFast
  rw [List.all_eq_true]
  intro svid hsv
  have h1 := List.all_eq_true.mp h svid hsv
  exact List.all_eq_true.mp h1 p2 hm

/-- Check a single grouped `(rcp, p1) ↦ p2s` entry at index `j` of `pEdgeKey`/`pEdgeDsts`. -/
def checkPEdgeMultiAt (vecs : T16 Vec) (pools : T16 (List Nat)) (rcpTable : T16 RunColParams)
    (pEdgeKey : T16 Nat) (pEdgeDsts : T16 (List Nat)) (M_p j : Nat) : Bool :=
  let k := pEdgeKey.get j
  let rcp := Nat.div k M_p
  let p1 := Nat.mod k M_p
  checkPoolStepMultiFast vecs pools (rcpTable.get rcp) (pools.get p1) (pEdgeDsts.get j)

/-- Check that every incoming master-graph edge `(g1, rcpId) ∈ revAdj.get g2` into live entry `idx`
is covered by the grouped `pEdgeKey`/`pEdgeDsts` table (integer lookups only!). -/
def checkLiveRevMultiOne (liveKey livePool pEdgeKey : T16 Nat) (pEdgeDsts : T16 (List Nat))
    (revAdj : T16 (List (Nat × Nat))) (L N_pe stride M_p idx : Nat) : Bool :=
  let key := liveKey.get idx
  let iid := Nat.div key stride
  let g2 := Nat.mod key stride
  let p2 := livePool.get idx
  (revAdj.get g2).all fun e =>
    let p1 := nodePoolOf liveKey livePool L stride iid e.1
    bAnd (Nat.ble (Nat.succ p1) M_p)
      (let j := bsearchT16_24 pEdgeKey N_pe (Nat.add (Nat.mul e.2 M_p) p1)
       bAnd (Nat.ble (Nat.succ j) N_pe)
         ((pEdgeDsts.get j).any fun x => Nat.beq x p2))

/-- **Master Grouped-Edge `closedOK` Theorem (`2–3×` faster kernel verification!):**
Proves `(mkFixTableFast ... (nodePoolOf ... iid) ...).closedOK = true` for EVERY input `iid`
from grouped `(rcp, p1) ↦ p2s` checks where `stepVecNat` runs ONCE per `(rcp, p1, svid)`! -/
theorem mkFixTableFast_closedOK_of_revMulti
    {N_G L N_pe stride M_p : Nat} {vecs : T16 Vec} {pools : T16 (List Nat)}
    {rcpTable : T16 RunColParams} {adj revAdj : T16 (List (Nat × Nat))}
    {liveKey livePool pEdgeKey : T16 Nat} {pEdgeDsts : T16 (List Nat)}
    (h0v : vecs.get 0 = .e) (h0p : pools.get 0 = [0])
    (hM : 0 < M_p) (hS : 0 < stride) (hG_le : N_G ≤ stride)
    (hsym : ∀ g1 < N_G, ∀ e ∈ adj.get g1, e.1 < N_G ∧ (g1, e.2) ∈ revAdj.get e.1)
    (hpe : ∀ j < N_pe, checkPEdgeMultiAt vecs pools rcpTable pEdgeKey pEdgeDsts M_p j = true)
    (hrev : ∀ idx < L, checkLiveRevMultiOne liveKey livePool pEdgeKey pEdgeDsts revAdj L N_pe stride M_p idx = true)
    (iid : Nat) :
    (mkFixTableFast N_G vecs pools (nodePoolOf liveKey livePool L stride iid) rcpTable adj).closedOK = true := by
  apply mkFixTableFast_closedOK h0v h0p
  intro g1 hg1 e he
  obtain ⟨hg2, hrev_mem⟩ := hsym g1 hg1 e he
  refine ⟨hg2, ?_⟩
  by_cases hp2 : nodePoolOf liveKey livePool L stride iid e.1 = 0
  · exact Or.inl hp2
  · right
    obtain ⟨idx, hidx_lt, hkey_eq, hval_eq⟩ := nodePoolOf_ne_zero hp2
    have hcr := hrev idx hidx_lt
    unfold checkLiveRevMultiOne at hcr
    dsimp only at hcr
    have hg2_lt_s : e.1 < stride := Nat.lt_of_lt_of_le hg2 hG_le
    have hdiv : Nat.div (liveKey.get idx) stride = iid := by
      change (liveKey.get idx) / stride = iid
      rw [hkey_eq, Nat.mul_comm iid stride, Nat.mul_add_div hS, Nat.div_eq_of_lt hg2_lt_s, Nat.add_zero]
    have hmod : Nat.mod (liveKey.get idx) stride = e.1 := by
      change (liveKey.get idx) % stride = e.1
      rw [hkey_eq, Nat.mul_comm iid stride, Nat.mul_add_mod, Nat.mod_eq_of_lt hg2_lt_s]
    rw [hdiv, hmod, hval_eq] at hcr
    have h1 := List.all_eq_true.mp hcr (g1, e.2) hrev_mem
    set p1 := nodePoolOf liveKey livePool L stride iid g1
    set p2 := nodePoolOf liveKey livePool L stride iid e.1
    cases hp1_lt_b : Nat.ble (Nat.succ p1) M_p with
    | false => rw [hp1_lt_b] at h1; cases h1
    | true =>
      rw [hp1_lt_b] at h1; dsimp only [bAnd] at h1
      have hp1_lt : p1 < M_p := Nat.le_of_ble_eq_true hp1_lt_b
      set j := bsearchT16_24 pEdgeKey N_pe (Nat.add (Nat.mul e.2 M_p) p1)
      cases hj_b : Nat.ble (Nat.succ j) N_pe with
      | false => rw [hj_b] at h1; cases h1
      | true =>
        rw [hj_b] at h1; dsimp only [bAnd] at h1
        have hj_lt : j < N_pe := Nat.le_of_ble_eq_true hj_b
        have hj_eq : pEdgeKey.get j = e.2 * M_p + p1 := bsearchT16_24_sound hj_lt
        obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp h1
        have hp2_mem : p2 ∈ pEdgeDsts.get j := (Nat.eq_of_beq_eq_true hx_eq) ▸ hx_mem
        have hstep := hpe j hj_lt
        unfold checkPEdgeMultiAt at hstep
        dsimp only at hstep
        rw [hj_eq] at hstep
        have hrcp_eq : Nat.div (e.2 * M_p + p1) M_p = e.2 := by
          change (e.2 * M_p + p1) / M_p = e.2
          rw [Nat.mul_comm e.2 M_p, Nat.mul_add_div hM, Nat.div_eq_of_lt hp1_lt, Nat.add_zero]
        have hp1_eq : Nat.mod (e.2 * M_p + p1) M_p = p1 := by
          change (e.2 * M_p + p1) % M_p = p1
          rw [Nat.mul_comm e.2 M_p, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1_lt]
        rw [hrcp_eq, hp1_eq] at hstep
        exact checkPoolStepMultiFast_sound hstep hp2_mem

/-- Extract a standard `List DP13` from `poolGet pid_out` (returns `[]` if `.m1`). -/
def poolGetStd13 (pid : Nat) : List DP13 :=
  match CertRule.poolGet pid with
  | (.std P, _) => P
  | (.m1 _, _) => []

/-- Grouped witness-free `poolExtractRunToFrontier` check for MULTIPLE `pid_out ∈ pouts` in one pass! -/
def checkPoolExtractFrontierMultiFast (vecs : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) (pouts : List Nat) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractFrontierVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext (vecs.get svid) []
    pouts.all fun pout => (poolGetStd13 pout).any fun w => dp13LeList w out

theorem checkPoolExtractFrontierMultiFast_sound {vecs : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {end_ext : Nat} {pouts p1 : List Nat} {pout : Nat}
    (h : checkPoolExtractFrontierMultiFast vecs M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext pouts p1 = true)
    (hm : pout ∈ pouts) :
    poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
        (decodePoolList vecs p1)) = true := by
  apply checkPoolExtractFrontierFast_sound
  unfold checkPoolExtractFrontierFast
  rw [List.all_eq_true]
  intro svid hsv
  exact List.all_eq_true.mp (List.all_eq_true.mp h svid hsv) pout hm

/-- Grouped witness-free `poolExtractRunToM1In` check for MULTIPLE `pid_out ∈ pouts` in one pass! -/
def checkPoolExtractM1InMultiFast (vecs : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (pouts : List Nat) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractM1InVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 (vecs.get svid)
    pouts.all fun pout => (poolGetStd13 pout).any fun w => dp13LeList w out

theorem checkPoolExtractM1InMultiFast_sound {vecs : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {pouts p1 : List Nat} {pout : Nat}
    (h : checkPoolExtractM1InMultiFast vecs M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 pouts p1 = true)
    (hm : pout ∈ pouts) :
    poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
        (decodePoolList vecs p1)) = true := by
  apply checkPoolExtractM1InFast_sound
  unfold checkPoolExtractM1InFast
  rw [List.all_eq_true]
  intro svid hsv
  exact List.all_eq_true.mp (List.all_eq_true.mp h svid hsv) pout hm

/-- Grouped witness-free `end_defect` (`m5e`/`mnte`/`E5`/`Ent`) check for MULTIPLE `pid_out ∈ pouts` in one pass! -/
def checkPoolExtractEndDefectMultiFast (vecs : T16 Vec)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool)
    (pouts : List Nat) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := extractEndDefectVecList M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri (vecs.get svid)
    pouts.all fun pout => (poolGetStd13 pout).any fun w => dp13LeList w out

theorem checkPoolExtractEndDefectMultiFast_sound {vecs : T16 Vec}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool}
    {pouts p1 : List Nat} {pout : Nat}
    (h : checkPoolExtractEndDefectMultiFast vecs M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri pouts p1 = true)
    (hm : pout ∈ pouts) :
    poolLeBool DP13.leBool (poolGetStd13 pout)
      (DPEval.poolStepPlain13 0 endTri true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1
          (decodePoolList vecs p1))) = true := by
  apply checkPoolExtractEndDefectFast_sound
  unfold checkPoolExtractEndDefectFast
  rw [List.all_eq_true]
  intro svid hsv
  exact List.all_eq_true.mp (List.all_eq_true.mp h svid hsv) pout hm

#print axioms vecLeBool_stepVecNat_sound
#print axioms checkPoolStepFast_sound
#print axioms poolLeBool_sink_pool
#print axioms mkFixTableFast_closedOK
#print axioms mkFixTableFast_closedOK_of_rev
#print axioms mkFixTableFast_closedOK_of_revMulti
#print axioms checkPoolExtractFrontierFast_sound
#print axioms checkPoolExtractFrontierMultiFast_sound
#print axioms checkPoolExtractM1InFast_sound
#print axioms checkPoolExtractM1InMultiFast_sound
#print axioms checkPoolExtractEndDefectFast_sound
#print axioms checkPoolExtractEndDefectMultiFast_sound

end Erdos1066.Lower19_72.CertRuleFast
