module

public import Erdos1066.Lower19_72_CertRule_FastCorner

@[expose] public section

/-!
# Table-Driven, Vector-Deduplicated, Zero-Bsearch Pure-Kernel Engine (`FastStepV2`, `19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel acceleration layer for
all 7 multi-step DAG edge families (`Mnti`, `S3`, `EndA`, `Clean01`, `M5i`, `Ch2A`, `Ch2B`):

1. **`VecI` + Compact Local State Map (`stMap : T16 State10`):**
   Pure `Nat`-indexed sparse DP vectors `(s : Nat, v : Nat)` (`v_real = v - 4096`) with universal
   bias-`300` transition interpreter `stepVecI` and `vecILeBool` (`~10×` faster in the Lean 4
   kernel than `State10`-based `stepVecNat`).
2. **Pre-Computed Verified Transition Tables (`stepTbl`, `extTbl`, corner tables):**
   Every transition rule is verified ONCE per `(ruleId, s_in)` against `stepCoreNat` /
   `extractRunToFrontier` / `extractRunToM1In` / `extractEndDefect` / `DPCorner.*` at reference
   score `0`, then reused across hundreds of thousands of vectors via pure `Nat` arithmetic.
3. **Vector-Level `(ruleId, svid)` Deduplication (`vStepBySvid`, `vExtBySvid`):**
   `stepVecI` runs AT MOST ONCE per distinct `(ruleId, svid)` pair; pool-edge coverage
   `checkPEdgeByVStepAt` reduces to pure integer membership (`Nat.beq`).
4. **Zero-`bsearchT16_24` Direct Cluster-Graph Closure (`checkClusterNode`):**
   Eliminates `liveKey`, `livePool`, `gRev`, and all `bsearchT16_24` calls from `closedOK` via
   direct per-cluster `cPool : T16 Nat` and `pEdgeByP1 : T16 (List (Nat × List Nat))` lookups.
-/

namespace Erdos1066.Lower19_72.CertRuleFastV2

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
open Erdos1066.Lower19_72.CertRuleFast

/-! ## Section 1: Pure `Nat`-Indexed `VecI`, Bias-`300` `stepVecI`, and `vecILeBool` -/

inductive VecI where
  | e : VecI
  | c (s : Nat) (v : Nat) (tl : VecI) : VecI

def vecIMem (s v : Nat) : VecI → Prop
  | .e => False
  | .c s0 v0 tl => (s = s0 ∧ v = v0) ∨ vecIMem s v tl

def applyTrans300 (v : Nat) : List (Nat × Nat) → VecI → VecI
  | [], acc => acc
  | (so, dshift) :: tl, acc =>
    let sum := Nat.add v dshift
    match Nat.ble 300 sum with
    | true => applyTrans300 v tl (.c so (Nat.sub sum 300) acc)
    | false => applyTrans300 v tl acc

def stepVecI (N_s : Nat) (tbl : T16 (List (Nat × Nat))) : VecI → VecI → VecI
  | .e, acc => acc
  | .c s v tl, acc =>
    match Nat.ble (Nat.succ s) N_s with
    | true => stepVecI N_s tbl tl (applyTrans300 v (tbl.get s) acc)
    | false => stepVecI N_s tbl tl acc

def vecIHasGe (stgt vtgt : Nat) : VecI → Bool
  | .e => false
  | .c s v tl =>
    match Nat.beq s stgt with
    | true =>
      match Nat.ble vtgt v with
      | true => true
      | false => vecIHasGe stgt vtgt tl
    | false => vecIHasGe stgt vtgt tl

def vecILeBool (w out : VecI) : Bool :=
  match w with
  | .e => true
  | .c s v tl =>
    match vecIHasGe s v out with
    | true => vecILeBool tl out
    | false => false

lemma vecIHasGe_mem {stgt vtgt : Nat} {out : VecI} (h : vecIHasGe stgt vtgt out = true) :
    ∃ v', vecIMem stgt v' out ∧ vtgt ≤ v' := by
  induction out with
  | e => simp [vecIHasGe] at h
  | c s v tl ih =>
    unfold vecIHasGe at h
    cases heq : Nat.beq s stgt with
    | false =>
      rw [heq] at h
      obtain ⟨v', hm, hle⟩ := ih h
      exact ⟨v', Or.inr hm, hle⟩
    | true =>
      rw [heq] at h
      cases hle : Nat.ble vtgt v with
      | true =>
        exact ⟨v, Or.inl ⟨(Nat.eq_of_beq_eq_true heq).symm, rfl⟩, Nat.le_of_ble_eq_true hle⟩
      | false =>
        rw [hle] at h
        obtain ⟨v', hm, hle'⟩ := ih h
        exact ⟨v', Or.inr hm, hle'⟩

lemma vecILeBool_mem {w out : VecI} (h : vecILeBool w out = true)
    {s v : Nat} (hm : vecIMem s v w) :
    ∃ v', vecIMem s v' out ∧ v ≤ v' := by
  induction w with
  | e => cases hm
  | c s0 v0 tl ih =>
    unfold vecILeBool at h
    cases hge : vecIHasGe s0 v0 out with
    | false => rw [hge] at h; cases h
    | true =>
      rw [hge] at h
      rcases hm with ⟨rfl, rfl⟩ | htl
      · exact vecIHasGe_mem hge
      · exact ih h htl

private lemma applyTrans300_mem_sound {v : Nat} {ts : List (Nat × Nat)} {acc : VecI}
    {so vo : Nat} (hm : vecIMem so vo (applyTrans300 v ts acc)) :
    vecIMem so vo acc ∨ ∃ dshift, (so, dshift) ∈ ts ∧ 300 ≤ v + dshift ∧ vo = v + dshift - 300 := by
  induction ts generalizing acc with
  | nil => exact Or.inl hm
  | cons hd tl ih =>
    rcases hd with ⟨s1, d1⟩
    unfold applyTrans300 at hm
    dsimp only at hm
    cases hle : Nat.ble 300 (Nat.add v d1) with
    | false =>
      rw [hle] at hm
      rcases ih hm with ha | ⟨d, hmem, hge, heq⟩
      · exact Or.inl ha
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hmem, hge, heq⟩
    | true =>
      rw [hle] at hm
      rcases ih hm with ha | ⟨d, hmem, hge, heq⟩
      · rcases ha with ⟨hso, hvo⟩ | ha'
        · subst hso
          exact Or.inr ⟨d1, List.mem_cons_self .., Nat.le_of_ble_eq_true hle, hvo⟩
        · exact Or.inl ha'
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hmem, hge, heq⟩

lemma stepVecI_mem_sound {N_s : Nat} {tbl : T16 (List (Nat × Nat))} {u acc : VecI}
    {so vo : Nat} (hm : vecIMem so vo (stepVecI N_s tbl u acc)) :
    vecIMem so vo acc ∨
      ∃ si vi dshift, vecIMem si vi u ∧ si < N_s ∧ (so, dshift) ∈ tbl.get si ∧
        300 ≤ vi + dshift ∧ vo = vi + dshift - 300 := by
  induction u generalizing acc with
  | e => exact Or.inl hm
  | c si vi tl ih =>
    unfold stepVecI at hm
    cases hlt : Nat.ble (Nat.succ si) N_s with
    | false =>
      rw [hlt] at hm
      rcases ih hm with ha | ⟨s', v', d, hmem, hlt', htbl, hge, heq⟩
      · exact Or.inl ha
      · exact Or.inr ⟨s', v', d, Or.inr hmem, hlt', htbl, hge, heq⟩
    | true =>
      rw [hlt] at hm
      rcases ih hm with ha | ⟨s', v', d, hmem, hlt', htbl, hge, heq⟩
      · rcases applyTrans300_mem_sound ha with ha' | ⟨d, htbl, hge, heq⟩
        · exact Or.inl ha'
        · exact Or.inr ⟨si, vi, d, Or.inl ⟨rfl, rfl⟩, Nat.le_of_ble_eq_true hlt, htbl, hge, heq⟩
      · exact Or.inr ⟨s', v', d, Or.inr hmem, hlt', htbl, hge, heq⟩

/-! ## Section 2: `DP10` Decoding, `stepTbl` Verification & `vecILeBool_stepVecI_sound` -/

def decodeVecI (stMap : T16 State10) : VecI → DP10
  | .e => []
  | .c s v tl => (stMap.get s, (v : Int) - 4096) :: decodeVecI stMap tl

def decodePoolI (stMap : T16 State10) (vecs : T16 VecI) (p : List Nat) : List DP10 :=
  p.map fun vid => decodeVecI stMap (vecs.get vid)

lemma vecIMem_decodeVecI {stMap : T16 State10} {s v : Nat} {u : VecI} (hm : vecIMem s v u) :
    (stMap.get s, (v : Int) - 4096) ∈ decodeVecI stMap u := by
  induction u with
  | e => cases hm
  | c s0 v0 tl ih =>
    rcases hm with ⟨rfl, rfl⟩ | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih htl)

private lemma bAnd_left {a b : Bool} (h : bAnd a b = true) : a = true := by
  cases a <;> simp [bAnd] at h ⊢

private lemma bAnd_right {a b : Bool} (h : bAnd a b = true) : b = true := by
  cases a
  · cases h
  · exact h

private lemma bOr_elim {a b : Bool} (h : bOr a b = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private lemma bEq_self' (b : Bool) : bEq b b = true := by cases b <;> rfl

private lemma st10Eq_eq' {a b : State10} (h : st10Eq a b = true) : a = b := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩
  rcases b with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
  unfold st10Eq at h
  have bEq_t : ∀ {x y : Bool}, bEq x y = true → x = y := by
    intro x y hx; cases x <;> cases y <;> simp [bEq] at hx ⊢
  have h1 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h2 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h3 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h4 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h5 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h6 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h7 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h8 := bEq_t (bAnd_left h); have h := bAnd_right h
  have h9 := bEq_t (bAnd_left h); have h10 := bEq_t (bAnd_right h)
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

/-- Check that one bias-`300` transition `(s_out, dshift)` for `(p, s_in)` is witnessed by one
of the 5 choices of `stepCoreNat` at reference score `v_ref = 300`. -/
def checkStepTblEntry (stMap : T16 State10) (p : RunColParams) (s_in s_out dshift : Nat) : Bool :=
  let s := stMap.get s_in
  let so := stMap.get s_out
  let okChoice (xp_k xq_k xt_km1 : Bool) (pos nExt : Nat) : Bool :=
    match p with
    | ⟨stKm1Is3, tKm2Ex, tEx, uS, uR, sKm2Op, sKm1Op, rKm1Op, rKOp, closeTNow, _, _⟩ =>
      match stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
          s 300 xp_k xq_k xt_km1 pos nExt with
      | none => false
      | some (st, sc) => bAnd (st10Eq st so) (Nat.ble dshift sc)
  match p with
  | ⟨_, _, tEx, _, _, _, _, _, _, _, te, qExtK⟩ =>
    bOr (okChoice false false false 0 0)
      (bOr (okChoice true false false 53 0)
        (bOr (okChoice false true false 53 qExtK)
          (match tEx with
           | false => false
           | true => bOr (okChoice false false true 53 te) (okChoice true false true 106 te))))

/-- Verify every `(s_out, dshift)` in `(stepTbl.get rcpId).get s_in` for all `s_in < N_s`. -/
def checkStepTblRow (stMap : T16 State10) (rcpTable : T16 RunColParams)
    (stepTbl : T16 (T16 (List (Nat × Nat)))) (N_s rcpId : Nat) : Bool :=
  let p := rcpTable.get rcpId
  let tbl := stepTbl.get rcpId
  checkRangeFast (fun s_in => (tbl.get s_in).all fun e => checkStepTblEntry stMap p s_in e.1 e.2) 0 N_s

private lemma checkStepCore_of_stepCoreNat300
    {stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow : Bool}
    {s st : State10} {sc dshift v_in : Nat} {xp_k xq_k xt_km1 : Bool} {pos nExt : Nat}
    (h : stepCoreNat stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
      s 300 xp_k xq_k xt_km1 pos nExt = some (st, sc))
    (hd : dshift ≤ sc) (hge : 300 ≤ v_in + dshift) :
    checkStepCore stKm1Is3 tKm2Ex tEx uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
      s v_in 0 xp_k xq_k xt_km1 pos nExt st (v_in + dshift - 300) 0 = true := by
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
  have hle' : Nat.mul 19 _ ≤ Nat.add 300 pos := Nat.le_of_ble_eq_true hle
  have haux : ∀ a p_val d c : Nat, c ≤ Nat.add 300 p_val → d ≤ Nat.sub (Nat.add 300 p_val) c → 300 ≤ a + d →
      Nat.add (Nat.add (a + d - 300) 0) c ≤ Nat.add (Nat.add a 0) p_val := by
    intro a p_val d c h1 h2 h3
    change c ≤ 300 + p_val at h1
    change d ≤ (300 + p_val) - c at h2
    change (a + d - 300) + 0 + c ≤ (a + 0) + p_val
    omega
  cases closeTNow <;> simp only [bEq_self', hg1, hg2] <;> exact Nat.ble_eq.mpr (haux v_in pos dshift _ hle' hd hge)

private lemma checkStepTblEntry_sound {stMap : T16 State10} {p : RunColParams}
    {s_in s_out dshift v_in : Nat}
    (h : checkStepTblEntry stMap p s_in s_out dshift = true) (hge : 300 ≤ v_in + dshift) :
    ∃ ch : Nat, checkStepFast p (stMap.get s_in) v_in 0 ch (stMap.get s_out) (v_in + dshift - 300) 0 = true := by
  rcases p with ⟨stKm1Is3, tKm2Ex, tEx, uS, uR, sKm2Op, sKm1Op, rKm1Op, rKOp, closeTNow, te, qExtK⟩
  unfold checkStepTblEntry at h
  dsimp only at h
  have hch : ∀ {tEx' xp_k xq_k xt_km1 : Bool} {pos nExt : Nat},
      (match stepCoreNat stKm1Is3 tKm2Ex tEx' uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
          (stMap.get s_in) 300 xp_k xq_k xt_km1 pos nExt with
       | none => false
       | some (st, sc) => bAnd (st10Eq st (stMap.get s_out)) (Nat.ble dshift sc)) = true →
      checkStepCore stKm1Is3 tKm2Ex tEx' uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
        (stMap.get s_in) v_in 0 xp_k xq_k xt_km1 pos nExt (stMap.get s_out) (v_in + dshift - 300) 0 = true := by
    intro tEx' xp_k xq_k xt_km1 pos nExt hc
    cases hs : stepCoreNat stKm1Is3 tKm2Ex tEx' uS uR sKm2Op sKm1Op rKm1Op rKOp closeTNow
        (stMap.get s_in) 300 xp_k xq_k xt_km1 pos nExt with
    | none => rw [hs] at hc; cases hc
    | some stsc =>
      rcases stsc with ⟨st, sc⟩
      rw [hs] at hc
      have hst := st10Eq_eq' (bAnd_left hc)
      have hd := Nat.le_of_ble_eq_true (bAnd_right hc)
      subst hst
      exact checkStepCore_of_stepCoreNat300 hs hd hge
  rcases bOr_elim h with h0 | h123
  · exact ⟨0, by unfold checkStepFast; exact hch h0⟩
  · rcases bOr_elim h123 with h1 | h23
    · exact ⟨1, by unfold checkStepFast; exact hch h1⟩
    · rcases bOr_elim h23 with h2 | h34
      · exact ⟨2, by unfold checkStepFast; exact hch h2⟩
      · cases tEx with
        | false => cases h34
        | true =>
          rcases bOr_elim h34 with h3 | h4
          · exact ⟨3, by unfold checkStepFast; exact hch h3⟩
          · exact ⟨4, by unfold checkStepFast; exact hch h4⟩

/-- **Core Soundness Theorem for Table-Driven `stepVecI`:**
If `checkStepTblRow` holds for `rcpId`, then `vecILeBool w (stepVecI N_s (stepTbl.get rcpId) u .e) = true`
implies `DP10.leShiftBool 0 (decodeVecI stMap w) (stepColP (rcpTable.get rcpId) (decodeVecI stMap u)) = true`. -/
theorem vecILeBool_stepVecI_sound {stMap : T16 State10} {rcpTable : T16 RunColParams}
    {stepTbl : T16 (T16 (List (Nat × Nat)))} {N_s rcpId : Nat} {u w : VecI}
    (hrow : checkStepTblRow stMap rcpTable stepTbl N_s rcpId = true)
    (hle : vecILeBool w (stepVecI N_s (stepTbl.get rcpId) u .e) = true) :
    DP10.leShiftBool 0 (decodeVecI stMap w) (stepColP (rcpTable.get rcpId) (decodeVecI stMap u)) = true := by
  unfold DP10.leShiftBool
  rw [List.all_eq_true]
  induction w with
  | e => intro _ hm; cases hm
  | c stgt vtgt wtl ih =>
    unfold vecILeBool at hle
    cases hge : vecIHasGe stgt vtgt (stepVecI N_s (stepTbl.get rcpId) u .e) with
    | false => rw [hge] at hle; cases hle
    | true =>
      rw [hge] at hle
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hrest
      · obtain ⟨v', hm_out, hle_v⟩ := vecIHasGe_mem hge
        rcases stepVecI_mem_sound hm_out with hbot | ⟨si, vi, dshift, hm_u, hsi_lt, hmem_tbl, hge300, hvo⟩
        · cases hbot
        · have hsi_ok := checkRangeFast_sound hrow (Nat.zero_le si) (by omega)
          have hentry := List.all_eq_true.mp hsi_ok (stgt, dshift) hmem_tbl
          obtain ⟨ch, hchk⟩ := checkStepTblEntry_sound hentry hge300
          obtain ⟨c, hc_mem, sc_out, hstep_eq, hgt_sc, hle_sc⟩ := checkStepFast_sound hchk
          have hmem_dec : (stMap.get si, (vi : Int) + ((0 : Nat) : Int) - 4096) ∈ decodeVecI stMap u := by
            simpa using vecIMem_decodeVecI hm_u
          obtain ⟨v_fin, hm_fin, hle_fin⟩ := mem_stepColP_of_entry hmem_dec hc_mem hgt_sc hstep_eq
          rw [List.any_eq_true]
          refine ⟨(stMap.get stgt, v_fin), hm_fin, ?_⟩
          simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by unfold NEG at hgt_sc ⊢; omega, by omega⟩
      · exact ih hle kv hrest

/-! ## Section 3: `mkFixTableV2`, Vector-Dedup `vStepBySvid`, & Zero-Bsearch `checkClusterNode` -/

theorem poolLeBool_sink_poolI {stMap : T16 State10} {vecs : T16 VecI}
    (h0 : vecs.get 0 = .e) (P : List DP10) :
    poolLeBool DP10.leBool (decodePoolI stMap vecs [0]) P = true := by
  unfold poolLeBool decodePoolI
  rw [List.all_eq_true]; intro d _
  rw [List.any_eq_true]
  refine ⟨[], by simp [h0, decodeVecI], ?_⟩
  simp [DP10.leBool, AssocDP.leBool]

theorem checkFixEdge_sink_poolI {stMap : T16 State10} {vecs : T16 VecI}
    (h0 : vecs.get 0 = .e) (p : RunColParams) (P : List DP10) :
    P.all (fun d => (decodePoolI stMap vecs [0]).any fun w => DP10.leShiftBool 0 w (stepColP p d)) = true := by
  rw [List.all_eq_true]; intro d _
  rw [List.any_eq_true]
  exact ⟨[], by simp [decodePoolI, h0, decodeVecI], rfl⟩

def mkFixTableV2 (N : Nat) (stMap : T16 State10) (vecs : T16 VecI) (pools : T16 (List Nat))
    (nodePool : Nat → Nat) (rcpTable : T16 RunColParams) (adj : T16 (List (Nat × Nat))) : FixPoolTable where
  pools := List.ofFn fun i : Fin N => decodePoolI stMap vecs (pools.get (nodePool i.val))
  edges := (List.range N).flatMap fun c1 =>
    (adj.get c1).map fun e => (c1, e.1, rcpTable.get e.2)

theorem mkFixTableV2_poolAt {N : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {pools : T16 (List Nat)} {nodePool : Nat → Nat} {rcpTable : T16 RunColParams}
    {adj : T16 (List (Nat × Nat))} {cid : Nat} (hlt : cid < N) :
    (mkFixTableV2 N stMap vecs pools nodePool rcpTable adj).poolAt cid =
      decodePoolI stMap vecs (pools.get (nodePool cid)) := by
  unfold FixPoolTable.poolAt mkFixTableV2
  simp [List.getD_eq_getElem?_getD, hlt]

theorem mkFixTableV2_mem_edges {N : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {pools : T16 (List Nat)} {nodePool : Nat → Nat} {rcpTable : T16 RunColParams}
    {adj : T16 (List (Nat × Nat))} {c1 c2 rcpId : Nat} (hlt : c1 < N)
    (hmem : (c2, rcpId) ∈ adj.get c1) :
    (c1, c2, rcpTable.get rcpId) ∈ (mkFixTableV2 N stMap vecs pools nodePool rcpTable adj).edges := by
  unfold mkFixTableV2
  rw [List.mem_flatMap]
  exact ⟨c1, List.mem_range.mpr hlt, List.mem_map.mpr ⟨(c2, rcpId), hmem, rfl⟩⟩

/-- Vector-level step checker: runs `stepVecI` AT MOST ONCE per distinct `(rcpId, svid)`! -/
def checkVStepAt (N_s N_rcp : Nat) (vecs : T16 VecI)
    (stepTbl : T16 (T16 (List (Nat × Nat))))
    (vStepBySvid : T16 (List (Nat × List Nat))) (svid : Nat) : Bool :=
  let u := vecs.get svid
  (vStepBySvid.get svid).all fun rp =>
    bAnd (Nat.ble (Nat.succ rp.1) N_rcp)
      (let out := stepVecI N_s (stepTbl.get rp.1) u .e
       rp.2.all fun dvid => vecILeBool (vecs.get dvid) out)

/-- Pure-integer pool-edge coverage checker against `vStepBySvid` (ZERO `stepVecI`, ZERO `bsearchT16_24`!). -/
def checkPEdgeByVStepAt (M_v : Nat) (pools : T16 (List Nat))
    (vStepBySvid pEdgeByP1 : T16 (List (Nat × List Nat))) (p1 : Nat) : Bool :=
  match pEdgeByP1.get p1 with
  | [] => true
  | rps =>
    (pools.get p1).all fun svid =>
      bAnd (Nat.ble (Nat.succ svid) M_v)
        (let svTab := vStepBySvid.get svid
         rps.all fun rp =>
           match svTab.find? (fun x => Nat.beq x.1 rp.1) with
           | none => false
           | some (_, dvids) =>
             rp.2.all fun p2 =>
               (pools.get p2).any fun dvid => dvids.any fun x => Nat.beq x dvid)

/-- Direct zero-`bsearchT16_24`, zero-`gRev` node-level closure checker for a cluster table `cPool : T16 Nat`. -/
def checkClusterNode (N_G M_p : Nat) (cPool : T16 Nat)
    (pEdgeByP1 : T16 (List (Nat × List Nat)))
    (adj : T16 (List (Nat × Nat))) (g1 : Nat) : Bool :=
  match adj.get g1 with
  | [] => true
  | edges =>
    let p1 := cPool.get g1
    match Nat.beq p1 0 with
    | true => edges.all fun e => bAnd (Nat.ble (Nat.succ e.1) N_G) (Nat.beq (cPool.get e.1) 0)
    | false =>
      bAnd (Nat.ble (Nat.succ p1) M_p)
        (let p1Tab := pEdgeByP1.get p1
         edges.all fun e =>
           bAnd (Nat.ble (Nat.succ e.1) N_G)
             (let p2 := cPool.get e.1
              match Nat.beq p2 0 with
              | true => true
              | false =>
                p1Tab.any fun rp => bAnd (Nat.beq rp.1 e.2) (rp.2.any fun x => Nat.beq x p2)))

/-- **Master Zero-Bsearch, Vector-Deduplicated `closedOK` Theorem:**
Proves `(mkFixTableV2 ... (fun g => cPool.get g) ...).closedOK = true` with ZERO `revAdj`,
ZERO `liveKey`, and ZERO `bsearchT16_24` calls! -/
theorem mkFixTableV2_closedOK_of_direct
    {N_G N_s N_rcp M_v M_p : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {pools : T16 (List Nat)} {rcpTable : T16 RunColParams}
    {stepTbl : T16 (T16 (List (Nat × Nat)))}
    {vStepBySvid pEdgeByP1 adj : T16 (List (Nat × List Nat))}
    {gAdj : T16 (List (Nat × Nat))} {cPool : T16 Nat}
    (h0v : vecs.get 0 = .e) (h0p : pools.get 0 = [0])
    (htbl : ∀ r < N_rcp, checkStepTblRow stMap rcpTable stepTbl N_s r = true)
    (hvst : ∀ svid < M_v, checkVStepAt N_s N_rcp vecs stepTbl vStepBySvid svid = true)
    (hpe : ∀ p1 < M_p, checkPEdgeByVStepAt M_v pools vStepBySvid pEdgeByP1 p1 = true)
    (hnode : ∀ g1 < N_G, checkClusterNode N_G M_p cPool pEdgeByP1 gAdj g1 = true) :
    let _ := adj
    (mkFixTableV2 N_G stMap vecs pools (fun g => cPool.get g) rcpTable gAdj).closedOK = true := by
  dsimp only
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  intro ed hed
  have hed' : ed ∈ (List.range N_G).flatMap fun c1 =>
      (gAdj.get c1).map fun e => (c1, e.1, rcpTable.get e.2) := hed
  rw [List.mem_flatMap] at hed'
  obtain ⟨g1, hg1_mem, hed''⟩ := hed'
  have hg1 : g1 < N_G := List.mem_range.mp hg1_mem
  obtain ⟨⟨g2, rcpId⟩, he_mem, rfl⟩ := List.mem_map.mp hed''
  have hcn := hnode g1 hg1
  unfold checkClusterNode at hcn
  cases hadj : gAdj.get g1 with
  | nil => rw [hadj] at he_mem; cases he_mem
  | cons hd tl =>
    rw [hadj] at hcn he_mem
    dsimp only at hcn
    cases hp1_0 : Nat.beq (cPool.get g1) 0 with
    | true =>
      rw [hp1_0] at hcn
      have he_ok := List.all_eq_true.mp hcn (g2, rcpId) he_mem
      have hg2 : g2 < N_G := Nat.le_of_ble_eq_true (bAnd_left he_ok)
      have hp2_0 : cPool.get g2 = 0 := Nat.eq_of_beq_eq_true (bAnd_right he_ok)
      unfold checkFixEdge
      rw [mkFixTableV2_poolAt hg1, mkFixTableV2_poolAt hg2, hp2_0, h0p]
      exact checkFixEdge_sink_poolI h0v _ _
    | false =>
      rw [hp1_0] at hcn
      have hp1_lt : cPool.get g1 < M_p := Nat.le_of_ble_eq_true (bAnd_left hcn)
      have he_ok := List.all_eq_true.mp (bAnd_right hcn) (g2, rcpId) he_mem
      have hg2 : g2 < N_G := Nat.le_of_ble_eq_true (bAnd_left he_ok)
      have hp2_ok := bAnd_right he_ok
      unfold checkFixEdge
      rw [mkFixTableV2_poolAt hg1, mkFixTableV2_poolAt hg2]
      cases hp2_0 : Nat.beq (cPool.get g2) 0 with
      | true =>
        have hp2_eq : cPool.get g2 = 0 := Nat.eq_of_beq_eq_true hp2_0
        rw [hp2_eq, h0p]
        exact checkFixEdge_sink_poolI h0v _ _
      | false =>
        rw [hp2_0] at hp2_ok
        obtain ⟨rp, hrp_mem, hrp_ok⟩ := List.any_eq_true.mp hp2_ok
        have hrcp_eq : rp.1 = rcpId := Nat.eq_of_beq_eq_true (bAnd_left hrp_ok)
        obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp (bAnd_right hrp_ok)
        have hp2_mem : cPool.get g2 ∈ rp.2 := (Nat.eq_of_beq_eq_true hx_eq) ▸ hx_mem
        have hpe1 := hpe (cPool.get g1) hp1_lt
        unfold checkPEdgeByVStepAt at hpe1
        cases htab : pEdgeByP1.get (cPool.get g1) with
        | nil => rw [htab] at hrp_mem; cases hrp_mem
        | cons rhd rtl =>
          rw [htab] at hpe1 hrp_mem
          unfold decodePoolI
          rw [List.all_eq_true]
          intro d hd_mem
          obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd_mem
          have hsv_ok := List.all_eq_true.mp hpe1 svid hsv_mem
          have hsv_lt : svid < M_v := Nat.le_of_ble_eq_true (bAnd_left hsv_ok)
          have hrp_all := List.all_eq_true.mp (bAnd_right hsv_ok) rp hrp_mem
          cases hfind : (vStepBySvid.get svid).find? (fun x => Nat.beq x.1 rp.1) with
          | none => rw [hfind] at hrp_all; cases hrp_all
          | some sv_ent =>
            rcases sv_ent with ⟨r_ent, dvids⟩
            rw [hfind] at hrp_all
            have hfind_mem : (r_ent, dvids) ∈ vStepBySvid.get svid := List.mem_of_find?_eq_some hfind
            have hfind_pred := List.find?_some hfind
            have hr_eq : r_ent = rcpId := (Nat.eq_of_beq_eq_true hfind_pred).trans hrcp_eq
            have hp2_any := List.all_eq_true.mp hrp_all (cPool.get g2) hp2_mem
            obtain ⟨dvid, hdv_mem, hdv_any⟩ := List.any_eq_true.mp hp2_any
            obtain ⟨y, hy_mem, hy_eq⟩ := List.any_eq_true.mp hdv_any
            have hdvid_in : dvid ∈ dvids := (Nat.eq_of_beq_eq_true hy_eq) ▸ hy_mem
            have hvst1 := hvst svid hsv_lt
            unfold checkVStepAt at hvst1
            have hent_ok := List.all_eq_true.mp hvst1 (r_ent, dvids) hfind_mem
            have hr_lt : r_ent < N_rcp := Nat.le_of_ble_eq_true (bAnd_left hent_ok)
            have hle_vi := List.all_eq_true.mp (bAnd_right hent_ok) dvid hdvid_in
            rw [List.any_eq_true]
            refine ⟨decodeVecI stMap (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv_mem, rfl⟩, ?_⟩
            rw [← hr_eq]
            exact vecILeBool_stepVecI_sound (htbl r_ent hr_lt) hle_vi

/-- Cleaner alias without the unused `adj` implicit argument. -/
theorem mkFixTableV2_closedOK
    {N_G N_s N_rcp M_v M_p : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {pools : T16 (List Nat)} {rcpTable : T16 RunColParams}
    {stepTbl : T16 (T16 (List (Nat × Nat)))}
    {vStepBySvid pEdgeByP1 : T16 (List (Nat × List Nat))}
    {gAdj : T16 (List (Nat × Nat))} {cPool : T16 Nat}
    (h0v : vecs.get 0 = .e) (h0p : pools.get 0 = [0])
    (htbl : ∀ r < N_rcp, checkStepTblRow stMap rcpTable stepTbl N_s r = true)
    (hvst : ∀ svid < M_v, checkVStepAt N_s N_rcp vecs stepTbl vStepBySvid svid = true)
    (hpe : ∀ p1 < M_p, checkPEdgeByVStepAt M_v pools vStepBySvid pEdgeByP1 p1 = true)
    (hnode : ∀ g1 < N_G, checkClusterNode N_G M_p cPool pEdgeByP1 gAdj g1 = true) :
    (mkFixTableV2 N_G stMap vecs pools (fun g => cPool.get g) rcpTable gAdj).closedOK = true :=
  mkFixTableV2_closedOK_of_direct (adj := pEdgeByP1) h0v h0p htbl hvst hpe hnode

/-! ## Section 4: Pure-`Nat` Table-Driven `DP13` Extractions (`Frontier`, `M1In`, `EndDefect`) -/

def st13OfNat : Nat → State13
  | 0 => .empty
  | 1 => .off false false false
  | 2 => .off false false true
  | 3 => .off false true false
  | 4 => .off false true true
  | 5 => .off true false false
  | 6 => .off true false true
  | 7 => .off true true false
  | 8 => .off true true true
  | 9 => .on false false
  | 10 => .on false true
  | 11 => .on true false
  | _ => .on true true

def st13Idx : State13 → Nat
  | .empty => 0
  | .off false false false => 1
  | .off false false true => 2
  | .off false true false => 3
  | .off false true true => 4
  | .off true false false => 5
  | .off true false true => 6
  | .off true true false => 7
  | .off true true true => 8
  | .on false false => 9
  | .on false true => 10
  | .on true false => 11
  | .on true true => 12

lemma st13OfNat_st13Idx (s : State13) : st13OfNat (st13Idx s) = s := by
  cases s with
  | empty => rfl
  | off cp cq cs => cases cp <;> cases cq <;> cases cs <;> rfl
  | on cq cs => cases cq <;> cases cs <;> rfl

/-- Check that `w : DP13` is lower-bounded by `vi : VecI` (indexed by `st13Idx`, offset `4096`). -/
def checkDP13LeVecI (w : DP13) (vi : VecI) : Bool :=
  State13.all.all fun s =>
    let v := w.get s
    decide (v ≤ NEG) ||
      (let rec hasGe : VecI → Bool
         | .e => false
         | .c si vn tl =>
           if si == st13Idx s && decide (v ≤ (vn : Int) - 4096) then true else hasGe tl
       hasGe vi)

private lemma checkDP13LeVecI_hasGe_mem {s : State13} {v : Int} {vi : VecI}
    (h : checkDP13LeVecI.hasGe s v vi = true) :
    ∃ vn, vecIMem (st13Idx s) vn vi ∧ v ≤ (vn : Int) - 4096 := by
  induction vi with
  | e => simp [checkDP13LeVecI.hasGe] at h
  | c si vn tl ih =>
    unfold checkDP13LeVecI.hasGe at h
    by_cases hc : (si == st13Idx s && decide (v ≤ (vn : Int) - 4096)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨vn, Or.inl ⟨hc.1.symm, rfl⟩, hc.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨vn', hm, hle⟩ := ih h
      exact ⟨vn', Or.inr hm, hle⟩

lemma dp13_leBool_of_vecILeBool {w d : DP13} {vi out : VecI}
    (hw : checkDP13LeVecI w vi = true)
    (hle : vecILeBool vi out = true)
    (hsound : ∀ si vo, vecIMem si vo out → (vo : Int) - 4096 ≤ d.get (st13OfNat si))
    (hneg : ∀ s : State13, NEG ≤ d.get s) :
    DP13.leBool w d = true := by
  apply dp13_leBool_of_forall
  intro s
  have hs := List.all_eq_true.mp hw s (State13.mem_all s)
  rw [Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hleN | hge
  · exact le_trans hleN (hneg s)
  · obtain ⟨vn, hm_vi, hle_vn⟩ := checkDP13LeVecI_hasGe_mem hge
    obtain ⟨vo, hm_out, hle_vo⟩ := vecILeBool_mem hle hm_vi
    have hfin := hsound (st13Idx s) vo hm_out
    rw [st13OfNat_st13Idx] at hfin
    omega

/-- Check that every `VecI` in `outI : List VecI` is backed by some `w ∈ P_out` (`checkDP13LeVecI w vi`). -/
def checkOutPoolI (P_out : List DP13) (outI : List VecI) : Bool :=
  outI.all fun vi => P_out.any fun w => checkDP13LeVecI w vi

lemma checkOutPoolI_sound {P_out : List DP13} {outI : List VecI} {vi : VecI}
    (h : checkOutPoolI P_out outI = true) (hm : vi ∈ outI) :
    ∃ w ∈ P_out, checkDP13LeVecI w vi = true :=
  List.any_eq_true.mp (List.all_eq_true.mp h vi hm)

/-! ### Reference-Score (`v = 0`) Shift-Invariance Lemmas for `DP13` Extractions -/

private lemma extractRunToPbEntry_shift
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    {k : State10} {xp_b : Bool} {v : Int}
    (hv : -4096 ≤ v)
    (h0 : -500 < (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k 0 xp_b).2) :
    (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b).1 =
      (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k 0 xp_b).1 ∧
    (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b).2 =
      (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k 0 xp_b).2 + v := by
  unfold extractRunToPbEntry at h0 ⊢
  have hnot0 : ¬ ((0 : Int) ≤ NEG) := by decide
  have hnotv : ¬ (v ≤ NEG) := by unfold NEG; omega
  by_cases hbad : ((k.xp && xp_b) || (k.xq && xp_b)) = true
  · simp [hbad, NEG] at h0
  · have hbf : ((k.xp && xp_b) || (k.xq && xp_b)) = false := Bool.eq_false_iff.mpr hbad
    have hg0 : (((0 : Int) ≤ NEG || (k.xp && xp_b)) || (k.xq && xp_b)) = false := by
      cases hx : k.xp <;> cases hq : k.xq <;> cases xp_b <;> simp_all
    have hgv : ((v ≤ NEG || (k.xp && xp_b)) || (k.xq && xp_b)) = false := by
      cases hx : k.xp <;> cases hq : k.xq <;> cases xp_b <;> simp_all
    simp only [hg0, hgv, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩

private lemma stepPbToEndEdge_shift {s : State13} {v0 Δ : Int} {end_ext : Nat} {xp_e : Bool}
    (hv0 : -500 < v0) (hΔ : -4096 ≤ Δ)
    (h0 : -500 < (stepPbToEndEdge s v0 end_ext xp_e).2) :
    (stepPbToEndEdge s (v0 + Δ) end_ext xp_e).1 = (stepPbToEndEdge s v0 end_ext xp_e).1 ∧
    (stepPbToEndEdge s (v0 + Δ) end_ext xp_e).2 = (stepPbToEndEdge s v0 end_ext xp_e).2 + Δ := by
  unfold stepPbToEndEdge at h0 ⊢
  have hnot0 : ¬ (v0 ≤ NEG) := by unfold NEG; omega
  have hnotv : ¬ (v0 + Δ ≤ NEG) := by unfold NEG; omega
  by_cases hbad : (s.xp && xp_e) = true
  · simp [hbad, NEG] at h0
  · have hbf : (s.xp && xp_e) = false := Bool.eq_false_iff.mpr hbad
    simp only [hnot0, hnotv, hbf, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩

private lemma stepPlainEdge_shift {s : State13} {v0 Δ : Int} {endTri xp_n : Bool}
    (hv0 : -500 < v0) (hΔ : -4096 ≤ Δ)
    (h0 : -500 < (DP13.stepPlainEdge s v0 0 endTri true false xp_n).2) :
    (DP13.stepPlainEdge s (v0 + Δ) 0 endTri true false xp_n).1 = (DP13.stepPlainEdge s v0 0 endTri true false xp_n).1 ∧
    (DP13.stepPlainEdge s (v0 + Δ) 0 endTri true false xp_n).2 = (DP13.stepPlainEdge s v0 0 endTri true false xp_n).2 + Δ := by
  unfold DP13.stepPlainEdge at h0 ⊢
  have hnot0 : ¬ (v0 ≤ NEG) := by unfold NEG; omega
  have hnotv : ¬ (v0 + Δ ≤ NEG) := by unfold NEG; omega
  by_cases hbad : (s.xp && xp_n) = true
  · simp [hbad, NEG] at h0
  · have hbf : (s.xp && xp_n) = false := Bool.eq_false_iff.mpr hbad
    simp only [hnot0, hnotv, hbf, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩

/-- Reference-score (`v = 0`) single-entry checker for `extractRunToFrontier` (`dshift = 300 + dv`). -/
def checkExtFrontierTblEntry (stMap : T16 State10)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) (end_ext : Nat)
    (s_in s13 dshift : Nat) : Bool :=
  let k := stMap.get s_in
  let tgt := st13OfNat s13
  let okPair (xp_b xp_e : Bool) : Bool :=
    let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k 0 xp_b
    if decide (-500 < r1.2) && !(r1.1.xp && xp_e) then
      let r2 := stepPbToEndEdge r1.1 r1.2 end_ext xp_e
      decide (-500 < r2.2) && (r2.1 == tgt) && decide ((dshift : Int) ≤ r2.2 + 300)
    else false
  bOr (okPair false false) (bOr (okPair false true) (bOr (okPair true false) (okPair true true)))

lemma checkExtFrontierTblEntry_sound {stMap : T16 State10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    {s_in s13 dshift v_in : Nat} {d : DP10}
    (h : checkExtFrontierTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext s_in s13 dshift = true)
    (hge : 300 ≤ v_in + dshift)
    (hmem : (stMap.get s_in, (v_in : Int) - 4096) ∈ d) :
    ((v_in + dshift - 300 : Nat) : Int) - 4096 ≤
      (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get (st13OfNat s13) := by
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem
  have hpair : ∀ (xp_b xp_e : Bool),
      (let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s (stMap.get s_in) 0 xp_b
       if decide (-500 < r1.2) && !(r1.1.xp && xp_e) then
         let r2 := stepPbToEndEdge r1.1 r1.2 end_ext xp_e
         decide (-500 < r2.2) && (r2.1 == st13OfNat s13) && decide ((dshift : Int) ≤ r2.2 + 300)
       else false) = true →
      ((v_in + dshift - 300 : Nat) : Int) - 4096 ≤
        (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d).get (st13OfNat s13) := by
    intro xp_b xp_e hc
    dsimp only at hc
    set r1_0 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s (stMap.get s_in) 0 xp_b
    split_ifs at hc with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hg hc
      obtain ⟨hr1_gt, hno_xp⟩ := hg
      obtain ⟨⟨hr2_gt, hr2_st⟩, hd_le⟩ := hc
      have hsh1 := extractRunToPbEntry_shift (v := (v_in : Int) - 4096) (by omega) hr1_gt
      have hsh2 := stepPbToEndEdge_shift (Δ := (v_in : Int) - 4096) (end_ext := end_ext) (xp_e := xp_e) hr1_gt (by omega) hr2_gt
      let ch : Nat := (if xp_b then 2 else 0) + (if xp_e then 1 else 0)
      have hxb : decide (2 ≤ ch) = xp_b := by cases xp_b <;> cases xp_e <;> decide
      have hxe : decide (ch % 2 = 1) = xp_e := by cases xp_b <;> cases xp_e <;> decide
      refine extractRunToFrontier_ge_of_wit (src_idx := idx) (ch := ch) ?_
      unfold checkExtractEntry
      have hng_tgt : ¬ (((v_in + dshift - 300 : Nat) : Int) - 4096 ≤ NEG) := by unfold NEG; omega
      simp only [hng_tgt, ↓reduceIte, hidx, hxb, hxe]
      set r1_v := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s (stMap.get s_in) ((v_in : Int) - 4096) xp_b
      have hr1_eq : r1_v = (r1_0.1, r1_0.2 + ((v_in : Int) - 4096)) := Prod.ext hsh1.1 hsh1.2
      rw [hr1_eq]
      have hng1 : ¬ (r1_0.2 + ((v_in : Int) - 4096) ≤ NEG) := by unfold NEG; omega
      change (if decide (r1_0.2 + ((v_in : Int) - 4096) ≤ NEG) || (r1_0.1.xp && xp_e) then false else _) = true
      simp only [hng1, hno_xp, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [hsh2.1, hsh2.2]
      exact ⟨hr2_st, by omega⟩
  unfold checkExtFrontierTblEntry at h
  dsimp only at h
  rcases bOr_elim h with h0 | h123
  · exact hpair false false h0
  · rcases bOr_elim h123 with h1 | h23
    · exact hpair false true h1
    · rcases bOr_elim h23 with h2 | h3
      · exact hpair true false h2
      · exact hpair true true h3

/-- Reference-score (`v = 0`) single-entry checker for `extractRunToM1In` (`Frontier + Branch B`). -/
def checkExtM1InTblEntry (stMap : T16 State10)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (s_in s13 dshift : Nat) : Bool :=
  bOr (checkExtFrontierTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 s_in s13 dshift)
    (if !st_M_is_3 && (s13 == 8) then
       let k := stMap.get s_in
       if k.xq then false
       else
         let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
         let r_M_op : Bool := has_L_M && !t_Mm1_ex
         let sc_b : Int :=
           (if s_Mm1_op && k.cs then W_N else 0) +
           (if r_M_op && k.cr then W_N else 0) +
           (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
         let sc_q : Int := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
         decide ((dshift : Int) ≤ sc_q + 300)
     else false)

lemma checkExtM1InTblEntry_sound {stMap : T16 State10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {s_in s13 dshift v_in : Nat} {d : DP10}
    (h : checkExtM1InTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 s_in s13 dshift = true)
    (hge : 300 ≤ v_in + dshift)
    (hmem : (stMap.get s_in, (v_in : Int) - 4096) ∈ d) :
    ((v_in + dshift - 300 : Nat) : Int) - 4096 ≤
      (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d).get (st13OfNat s13) := by
  unfold checkExtM1InTblEntry at h
  rcases bOr_elim h with hF | hB
  · have h1 := checkExtFrontierTblEntry_sound hF hge hmem
    refine le_trans h1 ?_
    unfold extractRunToM1In
    rw [DP13.get_ofFn]
    split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  · by_cases hg : (!st_M_is_3 && (s13 == 8)) = true
    · simp only [hg, ↓reduceIte] at hB
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
      obtain ⟨hnot3, hs8⟩ := hg
      subst hnot3; subst hs8
      by_cases hxq : (stMap.get s_in).xq = true
      · simp [hxq] at hB
      · have hxq' : (stMap.get s_in).xq = false := Bool.eq_false_iff.mpr hxq
        simp only [hxq', Bool.false_eq_true, ↓reduceIte] at hB
        have hle : (dshift : Int) ≤ _ := of_decide_eq_true hB
        obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem
        have hchk : checkExtractM1InEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex false
            d (.off true true true) (((v_in + dshift - 300 : Nat) : Int) - 4096) idx 4 = true := by
          unfold checkExtractM1InEntry
          have hng : ¬ ((v_in : Int) - 4096 ≤ NEG) := by unfold NEG; omega
          simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
            hidx, hng, hxq', decide_false, decide_eq_true_eq]
          omega
        exact extractRunToM1In_ge_of_wit hchk
    · simp [hg] at hB

/-- Reference-score (`v = 0`) single-entry checker for `end_defect` (`stepPlain13 ∘ extractFrontier`). -/
def checkExtEndDefectTblEntry (stMap : T16 State10)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool)
    (s_in s13 dshift : Nat) : Bool :=
  let k := stMap.get s_in
  let tgt := st13OfNat s13
  let okTriple (xp_b xp_e xp_n : Bool) : Bool :=
    let r1 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false k 0 xp_b
    if decide (-500 < r1.2) && !(r1.1.xp && xp_e) then
      let r2 := stepPbToEndEdge r1.1 r1.2 1 xp_e
      if decide (-500 < r2.2) && !(r2.1.xp && xp_n) then
        let r3 := DP13.stepPlainEdge r2.1 r2.2 0 endTri true false xp_n
        decide (-500 < r3.2) && (r3.1 == tgt) && decide ((dshift : Int) ≤ r3.2 + 300)
      else false
    else false
  [false, true].any fun xp_b => [false, true].any fun xp_e => [false, true].any fun xp_n =>
    okTriple xp_b xp_e xp_n

private lemma foldl_max_ge_init_v2 {α : Type*} (l : List α) (f : α → Int) (a : Int) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_refl _
  | cons _ tl ih => exact le_trans (le_max_left _ _) (ih _)

private lemma foldl_max_ge_mem_v2 {α : Type*} {l : List α} {f : α → Int} {x : α}
    (hx : x ∈ l) (a : Int) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons _ tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init_v2 tl f _)
    · exact ih htl _

private lemma stepPlain_ge_of_edge_v2 {d : DP13} {endTri : Bool} {s : State13} {v : Int} {xp_n : Bool}
    (hcs : s.cs = false) (hle : v ≤ d.get s) (hgt : NEG < v) (hno : (s.xp && xp_n) = false) :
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
    unfold DP13.stepPlainEdge
    simp only [h1, h2, hno, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  rw [hmono.1]
  unfold DP13.stepPlain
  rw [DP13.get_ofFn]
  set tgt := (DP13.stepPlainEdge s (d.closeS.get s) 0 endTri true false xp_n).1
  have hstep := foldl_max_ge_mem_v2 (l := DP13.stateBoolPairs)
    (f := fun sb => let (t, sc) := DP13.stepPlainEdge sb.1 (d.closeS.get sb.1) 0 endTri true false sb.2; if t == tgt then sc else NEG)
    hmem NEG
  exact le_trans hmono.2 (by simpa [tgt] using hstep)

lemma checkExtEndDefectTblEntry_sound {stMap : T16 State10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool}
    {s_in s13 dshift v_in : Nat} {d : DP10}
    (h : checkExtEndDefectTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri s_in s13 dshift = true)
    (hge : 300 ≤ v_in + dshift)
    (hmem : (stMap.get s_in, (v_in : Int) - 4096) ∈ d) :
    ((v_in + dshift - 300 : Nat) : Int) - 4096 ≤
      (DP13.stepPlain (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d) 0 endTri true false).get (st13OfNat s13) := by
  unfold checkExtEndDefectTblEntry at h
  obtain ⟨xp_b, _, h1⟩ := List.any_eq_true.mp h
  obtain ⟨xp_e, _, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨xp_n, _, hc⟩ := List.any_eq_true.mp h2
  dsimp only at hc
  set r1_0 := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false (stMap.get s_in) 0 xp_b
  split_ifs at hc with hg1 hg2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hg1 hg2 hc
    obtain ⟨hr1_gt, hno_xe⟩ := hg1
    obtain ⟨hr2_gt, hno_xn⟩ := hg2
    obtain ⟨⟨hr3_gt, hr3_st⟩, hd_le⟩ := hc
    set r2_0 := stepPbToEndEdge r1_0.1 r1_0.2 1 xp_e
    have hr1_cs : r1_0.1.cs = false := by
      unfold r1_0 extractRunToPbEntry; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
    have hr2_cs : r2_0.1.cs = false := by
      unfold r2_0 stepPbToEndEdge; split_ifs <;> first | rfl | (simp only [hr1_cs]; split_ifs <;> rfl)
    have hsh1 := extractRunToPbEntry_shift (v := (v_in : Int) - 4096) (by omega) hr1_gt
    have hsh2 := stepPbToEndEdge_shift (Δ := (v_in : Int) - 4096) (end_ext := 1) (xp_e := xp_e) hr1_gt (by omega) hr2_gt
    have hsh3 := stepPlainEdge_shift (Δ := (v_in : Int) - 4096) (endTri := endTri) (xp_n := xp_n) hr2_gt (by omega) hr3_gt
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem
    let ch : Nat := (if xp_b then 2 else 0) + (if xp_e then 1 else 0)
    have hxb : decide (2 ≤ ch) = xp_b := by cases xp_b <;> cases xp_e <;> decide
    have hxe : decide (ch % 2 = 1) = xp_e := by cases xp_b <;> cases xp_e <;> decide
    have hmid : r2_0.2 + ((v_in : Int) - 4096) ≤
        (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1 d).get r2_0.1 := by
      refine extractRunToFrontier_ge_of_wit (src_idx := idx) (ch := ch) ?_
      unfold checkExtractEntry
      have hng_m : ¬ (r2_0.2 + ((v_in : Int) - 4096) ≤ NEG) := by unfold NEG; omega
      simp only [hng_m, ↓reduceIte, hidx, hxb, hxe]
      set r1_v := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false (stMap.get s_in) ((v_in : Int) - 4096) xp_b
      have hr1_eq : r1_v = (r1_0.1, r1_0.2 + ((v_in : Int) - 4096)) := Prod.ext hsh1.1 hsh1.2
      rw [hr1_eq]
      have hng1 : ¬ (r1_0.2 + ((v_in : Int) - 4096) ≤ NEG) := by unfold NEG; omega
      change (if decide (r1_0.2 + ((v_in : Int) - 4096) ≤ NEG) || (r1_0.1.xp && xp_e) then false else _) = true
      simp only [hng1, hno_xe, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [hsh2.1, hsh2.2]
      exact ⟨rfl, le_refl _⟩
    have hsp := stepPlain_ge_of_edge_v2 (endTri := endTri) (xp_n := xp_n) hr2_cs hmid (by unfold NEG; omega) hno_xn
    rw [hsh3.1, hsh3.2, hr3_st] at hsp
    omega

/-- Vector-level extraction checker: runs `stepVecI` AT MOST ONCE per distinct `(spId, svid)`! -/
def checkVExtAt (N_s N_sp : Nat) (vecs : T16 VecI)
    (extTbl : T16 (T16 (List (Nat × Nat))))
    (outPoolsI : T16 (List VecI))
    (vExtBySvid : T16 (List (Nat × List Nat))) (svid : Nat) : Bool :=
  let u := vecs.get svid
  (vExtBySvid.get svid).all fun sp_po =>
    bAnd (Nat.ble (Nat.succ sp_po.1) N_sp)
      (let out := stepVecI N_s (extTbl.get sp_po.1) u .e
       sp_po.2.all fun pout => (outPoolsI.get pout).any fun wi => vecILeBool wi out)

/-- Pure-integer pool-extraction coverage check against `vExtBySvid` (ZERO `stepVecI`, ZERO `Int`!). -/
def checkPoolExtByVExt (M_v : Nat) (pools : T16 (List Nat))
    (vExtBySvid : T16 (List (Nat × List Nat))) (spId p1 pout : Nat) : Bool :=
  (pools.get p1).all fun svid =>
    bAnd (Nat.ble (Nat.succ svid) M_v)
      (match (vExtBySvid.get svid).find? (fun x => Nat.beq x.1 spId) with
       | none => false
       | some (_, pouts) => pouts.any fun x => Nat.beq x pout)

/-- Generic soundness theorem linking `checkPoolExtByVExt` + `checkVExtAt` + `checkOutPoolI` to ANY
`f : DP10 → DP13` whose single-entry `extTbl` entries are sound! -/
theorem poolExtByVExt_sound {N_s N_sp M_v spId p1 pout : Nat}
    {stMap : T16 State10} {vecs : T16 VecI} {pools : T16 (List Nat)}
    {extTbl : T16 (T16 (List (Nat × Nat)))} {outPoolsI : T16 (List VecI)}
    {vExtBySvid : T16 (List (Nat × List Nat))} {P_out : List DP13} {f : DP10 → DP13}
    (hpout : checkOutPoolI P_out (outPoolsI.get pout) = true)
    (hvext : ∀ svid < M_v, checkVExtAt N_s N_sp vecs extTbl outPoolsI vExtBySvid svid = true)
    (hcov : checkPoolExtByVExt M_v pools vExtBySvid spId p1 pout = true)
    (htbl : ∀ d si s13 dshift v_in, si < N_s → (s13, dshift) ∈ (extTbl.get spId).get si →
      300 ≤ v_in + dshift → (stMap.get si, (v_in : Int) - 4096) ∈ d →
      ((v_in + dshift - 300 : Nat) : Int) - 4096 ≤ (f d).get (st13OfNat s13))
    (hneg : ∀ d s, NEG ≤ (f d).get s) :
    poolLeBool DP13.leBool P_out (paretoMap DP13.leBool f (decodePoolI stMap vecs (pools.get p1))) = true := by
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolI
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp hcov svid hsv_mem
  have hsv_lt : svid < M_v := Nat.le_of_ble_eq_true (bAnd_left h1)
  have h2 := bAnd_right h1
  cases hfind : (vExtBySvid.get svid).find? (fun x => Nat.beq x.1 spId) with
  | none => rw [hfind] at h2; cases h2
  | some ent =>
    rcases ent with ⟨sp_ent, pouts⟩
    rw [hfind] at h2
    have hfind_mem := List.mem_of_find?_eq_some hfind
    have hfind_pred := List.find?_some hfind
    have hsp_eq : sp_ent = spId := Nat.eq_of_beq_eq_true hfind_pred
    obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp h2
    have hpout_mem : pout ∈ pouts := (Nat.eq_of_beq_eq_true hx_eq) ▸ hx_mem
    have hv := List.all_eq_true.mp (hvext svid hsv_lt) (sp_ent, pouts) hfind_mem
    have hpo := List.all_eq_true.mp (bAnd_right hv) pout hpout_mem
    obtain ⟨wi, hwi_mem, hle_wi⟩ := List.any_eq_true.mp hpo
    obtain ⟨w, hw_mem, hw_le⟩ := checkOutPoolI_sound hpout hwi_mem
    rw [List.any_eq_true]
    refine ⟨w, hw_mem, dp13_leBool_of_vecILeBool hw_le hle_wi ?_ (hneg _)⟩
    intro s13 vo hm_out
    rcases stepVecI_mem_sound hm_out with hbot | ⟨si, vi, dshift, hm_u, hsi_lt, hmem_t, hge300, hvo⟩
    · cases hbot
    · rw [hsp_eq] at hmem_t
      rw [hvo]
      exact htbl _ si s13 dshift vi hsi_lt hmem_t hge300 (vecIMem_decodeVecI hm_u)

/-- Direct `poolExtractRunToFrontier` specialization of `poolExtByVExt_sound`. -/
theorem poolExtFrontierByVExt_sound {N_s N_sp M_v spId p1 pout : Nat}
    {stMap : T16 State10} {vecs : T16 VecI} {pools : T16 (List Nat)}
    {extTbl : T16 (T16 (List (Nat × Nat)))} {outPoolsI : T16 (List VecI)}
    {vExtBySvid : T16 (List (Nat × List Nat))} {P_out : List DP13}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    (hpout : checkOutPoolI P_out (outPoolsI.get pout) = true)
    (hvext : ∀ svid < M_v, checkVExtAt N_s N_sp vecs extTbl outPoolsI vExtBySvid svid = true)
    (hcov : checkPoolExtByVExt M_v pools vExtBySvid spId p1 pout = true)
    (hrow : checkRangeFast (fun si => ((extTbl.get spId).get si).all fun e =>
      checkExtFrontierTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext si e.1 e.2) 0 N_s = true) :
    poolLeBool DP13.leBool P_out
      (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
        (decodePoolI stMap vecs (pools.get p1))) = true := by
  unfold poolExtractRunToFrontier
  refine poolExtByVExt_sound hpout hvext hcov ?_ ?_
  · intro d si s13 dshift vi hsi hmem_t hge300 hmem_d
    have hsi_ok := checkRangeFast_sound hrow (Nat.zero_le si) (by omega)
    exact checkExtFrontierTblEntry_sound (List.all_eq_true.mp hsi_ok (s13, dshift) hmem_t) hge300 hmem_d
  · intro d s
    exact extractRunToFrontier_ge_of_wit (src_idx := 0) (ch := 0) (by simp [checkExtractEntry])

/-- Direct `poolExtractRunToM1In` specialization of `poolExtByVExt_sound`. -/
theorem poolExtM1InByVExt_sound {N_s N_sp M_v spId p1 pout : Nat}
    {stMap : T16 State10} {vecs : T16 VecI} {pools : T16 (List Nat)}
    {extTbl : T16 (T16 (List (Nat × Nat)))} {outPoolsI : T16 (List VecI)}
    {vExtBySvid : T16 (List (Nat × List Nat))} {P_out : List DP13}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    (hpout : checkOutPoolI P_out (outPoolsI.get pout) = true)
    (hvext : ∀ svid < M_v, checkVExtAt N_s N_sp vecs extTbl outPoolsI vExtBySvid svid = true)
    (hcov : checkPoolExtByVExt M_v pools vExtBySvid spId p1 pout = true)
    (hrow : checkRangeFast (fun si => ((extTbl.get spId).get si).all fun e =>
      checkExtM1InTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 si e.1 e.2) 0 N_s = true) :
    poolLeBool DP13.leBool P_out
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3
        (decodePoolI stMap vecs (pools.get p1))) = true := by
  unfold poolExtractRunToM1In
  refine poolExtByVExt_sound hpout hvext hcov ?_ ?_
  · intro d si s13 dshift vi hsi hmem_t hge300 hmem_d
    have hsi_ok := checkRangeFast_sound hrow (Nat.zero_le si) (by omega)
    exact checkExtM1InTblEntry_sound (List.all_eq_true.mp hsi_ok (s13, dshift) hmem_t) hge300 hmem_d
  · intro d s
    unfold extractRunToM1In
    rw [DP13.get_ofFn]
    have hf : NEG ≤ (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d).get s :=
      extractRunToFrontier_ge_of_wit (src_idx := 0) (ch := 0) (by simp [checkExtractEntry])
    split_ifs
    · exact le_trans hf (le_max_left _ _)
    · exact hf

/-- Direct `end_defect` (`DPEval.poolStepPlain13 ∘ poolExtractRunToFrontier`) specialization! -/
theorem poolExtEndDefectByVExt_sound {N_s N_sp M_v spId p1 pout : Nat}
    {stMap : T16 State10} {vecs : T16 VecI} {pools : T16 (List Nat)}
    {extTbl : T16 (T16 (List (Nat × Nat)))} {outPoolsI : T16 (List VecI)}
    {vExtBySvid : T16 (List (Nat × List Nat))} {P_out : List DP13}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri : Bool}
    (hpout : checkOutPoolI P_out (outPoolsI.get pout) = true)
    (hvext : ∀ svid < M_v, checkVExtAt N_s N_sp vecs extTbl outPoolsI vExtBySvid svid = true)
    (hcov : checkPoolExtByVExt M_v pools vExtBySvid spId p1 pout = true)
    (hrow : checkRangeFast (fun si => ((extTbl.get spId).get si).all fun e =>
      checkExtEndDefectTblEntry stMap M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 endTri si e.1 e.2) 0 N_s = true) :
    poolLeBool DP13.leBool P_out
      (DPEval.poolStepPlain13 0 endTri true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 1
          (decodePoolI stMap vecs (pools.get p1)))) = true := by
  unfold DPEval.poolStepPlain13 poolExtractRunToFrontier
  apply poolLeBool_paretoMap_of_forall
  rw [List.all_eq_true]
  intro d1 hd1
  obtain ⟨d0, hd0, rfl⟩ := mem_paretoMap hd1
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd0
  have h1 := List.all_eq_true.mp hcov svid hsv_mem
  have hsv_lt : svid < M_v := Nat.le_of_ble_eq_true (bAnd_left h1)
  have h2 := bAnd_right h1
  cases hfind : (vExtBySvid.get svid).find? (fun x => Nat.beq x.1 spId) with
  | none => rw [hfind] at h2; cases h2
  | some ent =>
    rcases ent with ⟨sp_ent, pouts⟩
    rw [hfind] at h2
    have hfind_mem := List.mem_of_find?_eq_some hfind
    have hfind_pred := List.find?_some hfind
    have hsp_eq : sp_ent = spId := Nat.eq_of_beq_eq_true hfind_pred
    obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp h2
    have hpout_mem : pout ∈ pouts := (Nat.eq_of_beq_eq_true hx_eq) ▸ hx_mem
    have hv := List.all_eq_true.mp (hvext svid hsv_lt) (sp_ent, pouts) hfind_mem
    have hpo := List.all_eq_true.mp (bAnd_right hv) pout hpout_mem
    obtain ⟨wi, hwi_mem, hle_wi⟩ := List.any_eq_true.mp hpo
    obtain ⟨w, hw_mem, hw_le⟩ := checkOutPoolI_sound hpout hwi_mem
    rw [List.any_eq_true]
    refine ⟨w, hw_mem, dp13_leBool_of_vecILeBool hw_le hle_wi ?_
      (fun s => by unfold DP13.stepPlain; rw [DP13.get_ofFn]; exact foldl_max_ge_init_v2 _ _ NEG)⟩
    intro s13 vo hm_out
    rcases stepVecI_mem_sound hm_out with hbot | ⟨si, vi, dshift, hm_u, hsi_lt, hmem_t, hge300, hvo⟩
    · cases hbot
    · rw [hsp_eq] at hmem_t
      rw [hvo]
      have hsi_ok := checkRangeFast_sound hrow (Nat.zero_le si) (by omega)
      exact checkExtEndDefectTblEntry_sound (List.all_eq_true.mp hsi_ok (s13, dshift) hmem_t) hge300 (vecIMem_decodeVecI hm_u)

/-! ## Section 5: Pure-`Nat` Table-Driven Corner Bridges (`Open6`, `Mid5`, `MidNt`) -/

def open6OfNat (n : Nat) : Open6State :=
  { xp := (n % 2) == 1
    xq := ((n / 2) % 2) == 1
    cp := ((n / 4) % 2) == 1
    cq := ((n / 8) % 2) == 1
    cs := ((n / 16) % 2) == 1
    ne := ((n / 32) % 2) == 1 }

def midNtOfNat (n : Nat) : MidNtState :=
  { xpA := (n % 2) == 1
    xwA := ((n / 2) % 2) == 1
    cpA := ((n / 4) % 2) == 1
    cwA := ((n / 8) % 2) == 1
    ne := ((n / 16) % 2) == 1 }

def decodeVecI6 : VecI → DP6
  | .e => []
  | .c s v tl => (open6OfNat s, (v : Int) - 4096) :: decodeVecI6 tl

def decodeVecIMid : VecI → DPMidNt
  | .e => []
  | .c s v tl => (midNtOfNat s, (v : Int) - 4096) :: decodeVecIMid tl

def decodePoolI6 (ps : List VecI) : List DP6 := ps.map decodeVecI6
def decodePoolIMid (ps : List VecI) : List DPMidNt := ps.map decodeVecIMid

lemma vecIMem_decodeVecI6 {s v : Nat} {u : VecI} (hm : vecIMem s v u) :
    (open6OfNat s, (v : Int) - 4096) ∈ decodeVecI6 u := by
  induction u with
  | e => cases hm
  | c s0 v0 tl ih =>
    rcases hm with ⟨rfl, rfl⟩ | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih htl)

lemma vecIMem_decodeVecIMid {s v : Nat} {u : VecI} (hm : vecIMem s v u) :
    (midNtOfNat s, (v : Int) - 4096) ∈ decodeVecIMid u := by
  induction u with
  | e => cases hm
  | c s0 v0 tl ih =>
    rcases hm with ⟨rfl, rfl⟩ | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih htl)

private lemma assocDP_leBool_of_vecILeBool {α : Type} [DecidableEq α]
    {dec : Nat → α} {w out : VecI} {d : List (α × Int)}
    (hle : vecILeBool w out = true)
    (hsound : ∀ s vo, vecIMem s vo out → ∃ v', (dec s, v') ∈ d ∧ (vo : Int) - 4096 ≤ v') :
    AssocDP.leBool (w.rec [] (fun s v _ ih => (dec s, (v : Int) - 4096) :: ih)) d = true := by
  unfold AssocDP.leBool
  rw [List.all_eq_true]
  induction w with
  | e => intro _ hm; cases hm
  | c s0 v0 tl ih =>
    unfold vecILeBool at hle
    cases hge : vecIHasGe s0 v0 out with
    | false => rw [hge] at hle; cases hle
    | true =>
      rw [hge] at hle
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hrest
      · obtain ⟨vo, hm_out, hle_vo⟩ := vecIHasGe_mem hge
        obtain ⟨v', hm_d, hle_d⟩ := hsound s0 vo hm_out
        rw [Bool.or_eq_true]; right; rw [List.any_eq_true]
        exact ⟨(dec s0, v'), hm_d, by simp; omega⟩
      · exact ih hle kv hrest

private lemma decodeVecI_eq_rec (stMap : T16 State10) (w : VecI) :
    decodeVecI stMap w = w.rec [] (fun s v _ ih => (stMap.get s, (v : Int) - 4096) :: ih) := by
  induction w with | e => rfl | c _ _ _ ih => simp [decodeVecI, ih]

private lemma decodeVecI6_eq_rec (w : VecI) :
    decodeVecI6 w = w.rec [] (fun s v _ ih => (open6OfNat s, (v : Int) - 4096) :: ih) := by
  induction w with | e => rfl | c _ _ _ ih => simp [decodeVecI6, ih]

private lemma decodeVecIMid_eq_rec (w : VecI) :
    decodeVecIMid w = w.rec [] (fun s v _ ih => (midNtOfNat s, (v : Int) - 4096) :: ih) := by
  induction w with | e => rfl | c _ _ _ ih => simp [decodeVecIMid, ih]

private lemma dp6_ins_mono {k0 k : Open6State} {v0 v : Int} {dp : DP6}
    (h : ∃ v', (k, v') ∈ dp ∧ v ≤ v') : ∃ v', (k, v') ∈ DP6.insertMax k0 v0 dp ∧ v ≤ v' := by
  obtain ⟨v', hm, hle⟩ := h
  induction dp with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold DP6.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨max v0 v', List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v', List.mem_cons_of_mem _ h2, hle⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv; exact ⟨v', List.mem_cons_self .., hle⟩
      · obtain ⟨v'', hm'', hle''⟩ := ih h2; exact ⟨v'', List.mem_cons_of_mem _ hm'', hle''⟩

private lemma dp6_ins_self {k0 : Open6State} {v0 : Int} {dp : DP6} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP6.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil => unfold DP6.insertMax; simp only [not_le.mpr hgt, ↓reduceIte]; exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩; unfold DP6.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]; have hk := eq_of_beq hb; subst hk; exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; obtain ⟨v', hm, hle⟩ := ih; exact ⟨v', List.mem_cons_of_mem _ hm, hle⟩

private lemma dp10_ins_mono {k0 k : State10} {v0 v : Int} {dp : DP10}
    (h : ∃ v', (k, v') ∈ dp ∧ v ≤ v') : ∃ v', (k, v') ∈ DP10.insertMax k0 v0 dp ∧ v ≤ v' := by
  obtain ⟨v', hm, hle⟩ := h
  induction dp with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩; unfold DP10.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨max v0 v', List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v', List.mem_cons_of_mem _ h2, hle⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv; exact ⟨v', List.mem_cons_self .., hle⟩
      · obtain ⟨v'', hm'', hle''⟩ := ih h2; exact ⟨v'', List.mem_cons_of_mem _ hm'', hle''⟩

private lemma dp10_ins_self {k0 : State10} {v0 : Int} {dp : DP10} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP10.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil => unfold DP10.insertMax; simp only [not_le.mpr hgt, ↓reduceIte]; exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩; unfold DP10.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]; have hk := eq_of_beq hb; subst hk; exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; obtain ⟨v', hm, hle⟩ := ih; exact ⟨v', List.mem_cons_of_mem _ hm, hle⟩

private lemma dpMid_ins_mono {k0 k : MidNtState} {v0 v : Int} {dp : DPMidNt}
    (h : ∃ v', (k, v') ∈ dp ∧ v ≤ v') : ∃ v', (k, v') ∈ DPMidNt.insertMax k0 v0 dp ∧ v ≤ v' := by
  obtain ⟨v', hm, hle⟩ := h
  induction dp with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩; unfold DPMidNt.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv
        exact ⟨max v0 v', List.mem_cons_self .., le_trans hle (le_max_right _ _)⟩
      · exact ⟨v', List.mem_cons_of_mem _ h2, hle⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with h1 | h2
      · injection h1 with hk hv; subst hk hv; exact ⟨v', List.mem_cons_self .., hle⟩
      · obtain ⟨v'', hm'', hle''⟩ := ih h2; exact ⟨v'', List.mem_cons_of_mem _ hm'', hle''⟩

private lemma dpMid_ins_self {k0 : MidNtState} {v0 : Int} {dp : DPMidNt} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DPMidNt.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil => unfold DPMidNt.insertMax; simp only [not_le.mpr hgt, ↓reduceIte]; exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩; unfold DPMidNt.insertMax
    by_cases hb : (k0 == kh) = true
    · simp only [hb, ↓reduceIte]; have hk := eq_of_beq hb; subst hk; exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; obtain ⟨v', hm, hle⟩ := ih; exact ⟨v', List.mem_cons_of_mem _ hm, hle⟩

private lemma foldl_opt_ins10_mono {α : Type} (f : α → Option (State10 × Int))
    (xs : List α) {k : State10} {v : Int} {acc : DP10} (h : ∃ v', (k, v') ∈ acc ∧ v ≤ v') :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DP10.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x tl ih => simp only [List.foldl_cons]; cases f x with | none => exact ih h | some _ => exact ih (dp10_ins_mono h)

private lemma foldl_opt_ins10_mem {α : Type} (f : α → Option (State10 × Int))
    {xs : List α} {x0 : α} (hx : x0 ∈ xs) {k : State10} {v : Int}
    (hf : f x0 = some (k, v)) (hgt : NEG < v) (acc : DP10) :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DP10.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hf]; exact foldl_opt_ins10_mono f tl (dp10_ins_self hgt)
    · exact ih htl _

private lemma foldl_opt_insMid_mono {α : Type} (f : α → Option (MidNtState × Int))
    (xs : List α) {k : MidNtState} {v : Int} {acc : DPMidNt} (h : ∃ v', (k, v') ∈ acc ∧ v ≤ v') :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DPMidNt.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x tl ih => simp only [List.foldl_cons]; cases f x with | none => exact ih h | some _ => exact ih (dpMid_ins_mono h)

private lemma foldl_opt_insMid_mem {α : Type} (f : α → Option (MidNtState × Int))
    {xs : List α} {x0 : α} (hx : x0 ∈ xs) {k : MidNtState} {v : Int}
    (hf : f x0 = some (k, v)) (hgt : NEG < v) (acc : DPMidNt) :
    ∃ v', (k, v') ∈ xs.foldl (fun a x => match f x with | none => a | some (k', s') => DPMidNt.insertMax k' s' a) acc ∧ v ≤ v' := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hf]; exact foldl_opt_insMid_mono f tl (dpMid_ins_self hgt)
    · exact ih htl _

/-! ### 5a. Table-Driven `extractRunToOpen6` (`VecI (State10)` → `List VecI (Open6State)`) -/

def checkExtO6TblEntry (stMap : T16 State10)
    (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool) (s_in s6 dshift : Nat) : Bool :=
  let k := stMap.get s_in
  let s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
  let r_km1_op : Bool := has_L_km1 && !t_km2_ex
  let sc : Int :=
    (if s_km2_op && k.cs then W_N else 0) +
    (if r_km1_op && k.cr then W_N else 0) +
    (if t_km2_ex && !k.xt && k.ct then W_N else 0)
  let cs_raw : Bool := has_R_km1 && (k.xq || k.xt)
  let k6 : Open6State := DP6.norm
    { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
  (k6 == open6OfNat s6) && decide ((dshift : Int) ≤ sc + 300)

def checkPoolExtO6V2 (N_s : Nat) (vecs : T16 VecI) (tbl : T16 (List (Nat × Nat)))
    (P_openI : List VecI) (p1 : List Nat) : Bool :=
  p1.all fun svid =>
    let out := stepVecI N_s tbl (vecs.get svid) .e
    P_openI.any fun w => vecILeBool w out

theorem checkPoolExtO6V2_sound {N_s : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {tbl : T16 (List (Nat × Nat))} {P_openI : List VecI} {p1 : List Nat}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    (hrow : checkRangeFast (fun si => (tbl.get si).all fun e =>
      checkExtO6TblEntry stMap L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex si e.1 e.2) 0 N_s = true)
    (h : checkPoolExtO6V2 N_s vecs tbl P_openI p1 = true) :
    poolLeBool DP6.leBool (decodePoolI6 P_openI)
      (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex (decodePoolI stMap vecs p1)) = true := by
  unfold poolExtractRunToOpen6
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolI decodePoolI6
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨svid, hsv_mem, rfl⟩ := List.mem_map.mp hd
  obtain ⟨wi, hwi_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h svid hsv_mem)
  rw [List.any_eq_true]
  refine ⟨decodeVecI6 wi, List.mem_map.mpr ⟨wi, hwi_mem, rfl⟩, ?_⟩
  rw [decodeVecI6_eq_rec]
  refine assocDP_leBool_of_vecILeBool hle ?_
  intro s6 vo hm_out
  rcases stepVecI_mem_sound hm_out with hbot | ⟨si, vi, dshift, hm_u, hsi_lt, hmem_t, hge300, hvo⟩
  · cases hbot
  · have hsi_ok := checkRangeFast_sound hrow (Nat.zero_le si) (by omega)
    have hent := List.all_eq_true.mp hsi_ok (s6, dshift) hmem_t
    unfold checkExtO6TblEntry at hent
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hent
    obtain ⟨hk6_eq, hd_le⟩ := hent
    have hmem_d := vecIMem_decodeVecI (stMap := stMap) hm_u
    have hng_in : ¬ ((vi : Int) - 4096 ≤ NEG) := by unfold NEG; omega
    set k := stMap.get si
    set sc_v : Int := ((vi : Int) - 4096) +
      (if (L4_ge_2 && has_R_km2 && !t_km2_ex) && k.cs then W_N else 0) +
      (if (has_L_km1 && !t_km2_ex) && k.cr then W_N else 0) +
      (if t_km2_ex && !k.xt && k.ct then W_N else 0)
    have hgt_sc : NEG < sc_v := by
      dsimp only [sc_v]; unfold NEG W_N; split_ifs <;> omega
    have hle_sc : (vo : Int) - 4096 ≤ sc_v := by
      dsimp only [sc_v]; simp only [Bool.and_eq_true]; omega
    unfold extractRunToOpen6
    have hmono : ∀ (xs : DP10) (acc : DP6), (∃ v', (open6OfNat s6, v') ∈ acc ∧ sc_v ≤ v') →
        ∃ v', (open6OfNat s6, v') ∈ xs.foldl (fun acc kv =>
          let k' := kv.1; let sc_p := kv.2
          if sc_p ≤ NEG then acc
          else
            let sc : Int := sc_p + (if (L4_ge_2 && has_R_km2 && !t_km2_ex) && k'.cs then W_N else 0) +
              (if (has_L_km1 && !t_km2_ex) && k'.cr then W_N else 0) + (if t_km2_ex && !k'.xt && k'.ct then W_N else 0)
            let k6 := DP6.norm { xp := k'.xp, xq := k'.xq, cp := k'.cp, cq := k'.cq, cs := has_R_km1 && (k'.xq || k'.xt), ne := k'.ne } has_R_km1
            DP6.insertMax k6 sc acc) acc ∧ sc_v ≤ v' := by
      intro xs; induction xs with
      | nil => intro _ hx; exact hx
      | cons hd tl ih =>
        intro acc hx; simp only [List.foldl_cons]
        by_cases hc : hd.2 ≤ NEG
        · simp only [hc, ↓reduceIte]; exact ih _ hx
        · simp only [hc, ↓reduceIte]; exact ih _ (dp6_ins_mono hx)
    suffices ∃ v', (open6OfNat s6, v') ∈ (decodeVecI stMap (vecs.get svid)).foldl (fun acc kv =>
        let k' := kv.1; let sc_p := kv.2
        if sc_p ≤ NEG then acc
        else
          let sc : Int := sc_p + (if (L4_ge_2 && has_R_km2 && !t_km2_ex) && k'.cs then W_N else 0) +
            (if (has_L_km1 && !t_km2_ex) && k'.cr then W_N else 0) + (if t_km2_ex && !k'.xt && k'.ct then W_N else 0)
          let k6 := DP6.norm { xp := k'.xp, xq := k'.xq, cp := k'.cp, cq := k'.cq, cs := has_R_km1 && (k'.xq || k'.xt), ne := k'.ne } has_R_km1
          DP6.insertMax k6 sc acc) [] ∧ sc_v ≤ v' by
      obtain ⟨v', hm', hv'⟩ := this; exact ⟨v', hm', le_trans hle_sc hv'⟩
    suffices ∀ (xs : DP10) (acc : DP6), (k, (vi : Int) - 4096) ∈ xs →
        ∃ v', (open6OfNat s6, v') ∈ xs.foldl (fun acc kv =>
          let k' := kv.1; let sc_p := kv.2
          if sc_p ≤ NEG then acc
          else
            let sc : Int := sc_p + (if (L4_ge_2 && has_R_km2 && !t_km2_ex) && k'.cs then W_N else 0) +
              (if (has_L_km1 && !t_km2_ex) && k'.cr then W_N else 0) + (if t_km2_ex && !k'.xt && k'.ct then W_N else 0)
            let k6 := DP6.norm { xp := k'.xp, xq := k'.xq, cp := k'.cp, cq := k'.cq, cs := has_R_km1 && (k'.xq || k'.xt), ne := k'.ne } has_R_km1
            DP6.insertMax k6 sc acc) acc ∧ sc_v ≤ v' from this _ [] hmem_d
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · simp only [hng_in, ↓reduceIte]
        have hk6' : DP6.norm { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := has_R_km1 && (k.xq || k.xt), ne := k.ne } has_R_km1 = open6OfNat s6 := hk6_eq
        rw [hk6']; exact hmono tl _ (dp6_ins_self hgt_sc)
      · exact ih _ htl

/-! ### 5b. Table-Driven `bridgeMid5ToRun` (`List VecI (Open6)` → `VecI (State10)` pool) -/

def checkBrMid5TblEntry (stMap : T16 State10)
    (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext s6 s_out dshift : Nat) : Bool :=
  let k := open6OfNat s6
  let so := stMap.get s_out
  mid5Choices.any fun ch =>
    match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext k 0 ch with
    | none => false
    | some (k10, sc) => decide (-500 < sc) && st10Eq k10 so && decide ((dshift : Int) ≤ sc + 300)

def checkPoolBrMid5V2 (vecs : T16 VecI) (tbl : T16 (List (Nat × Nat)))
    (p_dst : List Nat) (P_openI : List VecI) : Bool :=
  P_openI.all fun u =>
    let out := stepVecI 64 tbl u .e
    p_dst.any fun dvid => vecILeBool (vecs.get dvid) out

private lemma bridgeMid5Entry_shift {has_sL has_rR adj_L adj_R s_adj r_adj : Bool}
    {ext_u5 qR1_ext : Nat} {k : Open6State} {ch : Bool × Bool × Bool} {k10 : State10} {sc0 v : Int}
    (h0 : bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext k 0 ch = some (k10, sc0))
    (hv : -4096 ≤ v) :
    bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext k v ch = some (k10, sc0 + v) := by
  unfold bridgeMid5Entry at h0 ⊢
  dsimp only at h0 ⊢
  have hnot0 : ¬ ((0 : Int) ≤ NEG) := by decide
  have hnotv : ¬ (v ≤ NEG) := by unfold NEG; omega
  simp only [hnot0, hnotv, decide_false, Bool.false_or] at h0 ⊢
  by_cases hg : ((((ch.1 && (k.xp || k.xq)) || (ch.2.1 && adj_L && k.xq)) ||
      (ch.2.2 && (ch.1 || (adj_R && ch.2.1)))) || (ch.1 && ch.2.1)) = true
  · simp [hg] at h0
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    injection h0 with hp; obtain ⟨hk, hsc⟩ := Prod.mk.inj hp; subst hk hsc
    congr 1; congr 1; omega

theorem checkPoolBrMid5V2_sound {stMap : T16 State10} {vecs : T16 VecI}
    {tbl : T16 (List (Nat × Nat))} {p_dst : List Nat} {P_openI : List VecI}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (hrow : checkRangeFast (fun s6 => (tbl.get s6).all fun e =>
      checkBrMid5TblEntry stMap has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext s6 e.1 e.2) 0 64 = true)
    (h : checkPoolBrMid5V2 vecs tbl p_dst P_openI = true) :
    poolLeBool DP10.leBool (decodePoolI stMap vecs p_dst)
      (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext (decodePoolI6 P_openI)) = true := by
  unfold poolBridgeMid5ToRun
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolI6 decodePoolI
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hd
  obtain ⟨dvid, hdv_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u hu_mem)
  rw [List.any_eq_true]
  refine ⟨decodeVecI stMap (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv_mem, rfl⟩, ?_⟩
  rw [decodeVecI_eq_rec]
  refine assocDP_leBool_of_vecILeBool hle ?_
  intro s_out vo hm_out
  rcases stepVecI_mem_sound hm_out with hbot | ⟨s6, vi, dshift, hm_u, hs6_lt, hmem_t, hge300, hvo⟩
  · cases hbot
  · have hs6_ok := checkRangeFast_sound hrow (Nat.zero_le s6) (by omega)
    have hent := List.all_eq_true.mp hs6_ok (s_out, dshift) hmem_t
    unfold checkBrMid5TblEntry at hent
    obtain ⟨ch, hch_mem, hch_ok⟩ := List.any_eq_true.mp hent
    cases hbr : bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext (open6OfNat s6) 0 ch with
    | none => rw [hbr] at hch_ok; cases hch_ok
    | some ks =>
      rcases ks with ⟨k10, sc0⟩
      rw [hbr] at hch_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hch_ok
      obtain ⟨⟨hsc0_gt, hst_eq⟩, hd_le⟩ := hch_ok
      have hk10_eq : k10 = stMap.get s_out := st10Eq_eq' hst_eq
      rw [hk10_eq] at hbr
      have hbr_v := bridgeMid5Entry_shift hbr (v := (vi : Int) - 4096) (by omega)
      have hmem_d := vecIMem_decodeVecI6 hm_u
      have hgt_v : NEG < sc0 + ((vi : Int) - 4096) := by unfold NEG; omega
      have hle_v : (vo : Int) - 4096 ≤ sc0 + ((vi : Int) - 4096) := by omega
      have houter_mono : ∀ (ys : DP6) (a : DP10), (∃ v', (stMap.get s_out, v') ∈ a ∧ sc0 + ((vi : Int) - 4096) ≤ v') →
          ∃ v', (stMap.get s_out, v') ∈ ys.foldl (fun a kv =>
            mid5Choices.foldl (fun a' ch' =>
              match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch' with
              | none => a' | some (k', s') => DP10.insertMax k' s' a') a) a ∧ sc0 + ((vi : Int) - 4096) ≤ v' := by
        intro ys; induction ys with
        | nil => intro _ hx; exact hx
        | cons _ yt ih => intro a hx; simp only [List.foldl_cons]; exact ih _ (foldl_opt_ins10_mono _ _ hx)
      suffices ∃ v', (stMap.get s_out, v') ∈ bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext (decodeVecI6 u) ∧
          sc0 + ((vi : Int) - 4096) ≤ v' by
        obtain ⟨v', hm', hv'⟩ := this; exact ⟨v', hm', le_trans hle_v hv'⟩
      unfold bridgeMid5ToRun
      suffices ∀ (xs : DP6) (acc : DP10), (open6OfNat s6, (vi : Int) - 4096) ∈ xs →
          ∃ v', (stMap.get s_out, v') ∈ xs.foldl (fun a kv =>
            mid5Choices.foldl (fun a' ch' =>
              match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch' with
              | none => a' | some (k', s') => DP10.insertMax k' s' a') a) acc ∧ sc0 + ((vi : Int) - 4096) ≤ v' from
        this (decodeVecI6 u) [] hmem_d
      intro xs; induction xs with
      | nil => intro _ hm; cases hm
      | cons _ xt ih =>
        intro acc hm; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · exact houter_mono xt _ (foldl_opt_ins10_mem _ hch_mem hbr_v hgt_v acc)
        · exact ih _ htl

/-! ### 5c. Table-Driven `bridgeMidNtStepA`, `bridgeMidNtToRun`, `bridgeMidNtToR0` -/

def checkBrPhATblEntry (L4_is_zero has_sL aqL sa : Bool) (ext_wa s6 s5 dshift : Nat) : Bool :=
  let k := open6OfNat s6
  let so := midNtOfNat s5
  midNtStepAChoices.any fun ch =>
    match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa k 0 ch with
    | none => false
    | some (k5, sc) => decide (-500 < sc) && (k5 == so) && decide ((dshift : Int) ≤ sc + 300)

def checkPoolBrPhAV2 (tbl : T16 (List (Nat × Nat))) (P_midI P_openI : List VecI) : Bool :=
  P_openI.all fun u =>
    let out := stepVecI 64 tbl u .e
    P_midI.any fun w => vecILeBool w out

private lemma bridgeMidNtStepAEntry_shift {L4_is_zero has_sL aqL sa : Bool} {ext_wa : Nat}
    {k : Open6State} {ch : Bool × Bool} {k5 : MidNtState} {sc0 v : Int}
    (h0 : bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa k 0 ch = some (k5, sc0))
    (hv : -4096 ≤ v) :
    bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa k v ch = some (k5, sc0 + v) := by
  unfold bridgeMidNtStepAEntry at h0 ⊢
  dsimp only at h0 ⊢
  have hnot0 : ¬ ((0 : Int) ≤ NEG) := by decide
  have hnotv : ¬ (v ≤ NEG) := by unfold NEG; omega
  simp only [hnot0, hnotv, decide_false, Bool.false_or] at h0 ⊢
  by_cases hg : (((ch.1 && (k.xp || k.xq)) || (ch.2 && aqL && k.xq)) || (ch.1 && ch.2)) = true
  · simp [hg] at h0
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    injection h0 with hp; obtain ⟨hk, hsc⟩ := Prod.mk.inj hp; subst hk hsc
    congr 1; congr 1; omega

theorem checkPoolBrPhAV2_sound {tbl : T16 (List (Nat × Nat))} {P_midI P_openI : List VecI}
    {L4_is_zero has_sL aqL sa : Bool} {ext_wa : Nat}
    (hrow : checkRangeFast (fun s6 => (tbl.get s6).all fun e =>
      checkBrPhATblEntry L4_is_zero has_sL aqL sa ext_wa s6 e.1 e.2) 0 64 = true)
    (h : checkPoolBrPhAV2 tbl P_midI P_openI = true) :
    poolLeBool DPMidNt.leBool (decodePoolIMid P_midI)
      (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa (decodePoolI6 P_openI)) = true := by
  unfold poolBridgeMidNtStepA
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolI6 decodePoolIMid
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hd
  obtain ⟨wi, hwi_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u hu_mem)
  rw [List.any_eq_true]
  refine ⟨decodeVecIMid wi, List.mem_map.mpr ⟨wi, hwi_mem, rfl⟩, ?_⟩
  rw [decodeVecIMid_eq_rec]
  refine assocDP_leBool_of_vecILeBool hle ?_
  intro s5 vo hm_out
  rcases stepVecI_mem_sound hm_out with hbot | ⟨s6, vi, dshift, hm_u, hs6_lt, hmem_t, hge300, hvo⟩
  · cases hbot
  · have hs6_ok := checkRangeFast_sound hrow (Nat.zero_le s6) (by omega)
    have hent := List.all_eq_true.mp hs6_ok (s5, dshift) hmem_t
    unfold checkBrPhATblEntry at hent
    obtain ⟨ch, hch_mem, hch_ok⟩ := List.any_eq_true.mp hent
    cases hbr : bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa (open6OfNat s6) 0 ch with
    | none => rw [hbr] at hch_ok; cases hch_ok
    | some ks =>
      rcases ks with ⟨k5, sc0⟩
      rw [hbr] at hch_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch_ok
      obtain ⟨⟨hsc0_gt, hst_eq⟩, hd_le⟩ := hch_ok
      rw [hst_eq] at hbr
      have hbr_v := bridgeMidNtStepAEntry_shift hbr (v := (vi : Int) - 4096) (by omega)
      have hmem_d := vecIMem_decodeVecI6 hm_u
      have hgt_v : NEG < sc0 + ((vi : Int) - 4096) := by unfold NEG; omega
      have hle_v : (vo : Int) - 4096 ≤ sc0 + ((vi : Int) - 4096) := by omega
      have houter_mono : ∀ (ys : DP6) (a : DPMidNt), (∃ v', (midNtOfNat s5, v') ∈ a ∧ sc0 + ((vi : Int) - 4096) ≤ v') →
          ∃ v', (midNtOfNat s5, v') ∈ ys.foldl (fun a kv =>
            midNtStepAChoices.foldl (fun a' ch' =>
              match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch' with
              | none => a' | some (k', s') => DPMidNt.insertMax k' s' a') a) a ∧ sc0 + ((vi : Int) - 4096) ≤ v' := by
        intro ys; induction ys with
        | nil => intro _ hx; exact hx
        | cons _ yt ih => intro a hx; simp only [List.foldl_cons]; exact ih _ (foldl_opt_insMid_mono _ _ hx)
      suffices ∃ v', (midNtOfNat s5, v') ∈ bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa (decodeVecI6 u) ∧
          sc0 + ((vi : Int) - 4096) ≤ v' by
        obtain ⟨v', hm', hv'⟩ := this; exact ⟨v', hm', le_trans hle_v hv'⟩
      unfold bridgeMidNtStepA
      suffices ∀ (xs : DP6) (acc : DPMidNt), (open6OfNat s6, (vi : Int) - 4096) ∈ xs →
          ∃ v', (midNtOfNat s5, v') ∈ xs.foldl (fun a kv =>
            midNtStepAChoices.foldl (fun a' ch' =>
              match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch' with
              | none => a' | some (k', s') => DPMidNt.insertMax k' s' a') a) acc ∧ sc0 + ((vi : Int) - 4096) ≤ v' from
        this (decodeVecI6 u) [] hmem_d
      intro xs; induction xs with
      | nil => intro _ hm; cases hm
      | cons _ xt ih =>
        intro acc hm; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · exact houter_mono xt _ (foldl_opt_insMid_mem _ hch_mem hbr_v hgt_v acc)
        · exact ih _ htl

def checkBrPhBRunTblEntry (stMap : T16 State10)
    (has_rR aw aqR ra : Bool) (ext_wb qR1_ext s5 s_out dshift : Nat) : Bool :=
  let k := midNtOfNat s5
  let so := stMap.get s_out
  mid5Choices.any fun ch =>
    match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext k 0 ch with
    | none => false
    | some (k10, sc) => decide (-500 < sc) && st10Eq k10 so && decide ((dshift : Int) ≤ sc + 300)

def checkPoolBrPhBRunV2 (vecs : T16 VecI) (tbl : T16 (List (Nat × Nat)))
    (p_dst : List Nat) (P_midI : List VecI) : Bool :=
  P_midI.all fun u =>
    let out := stepVecI 32 tbl u .e
    p_dst.any fun dvid => vecILeBool (vecs.get dvid) out

private lemma bridgeMidNtToRunEntry_shift {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    {k : MidNtState} {ch : Bool × Bool × Bool} {k10 : State10} {sc0 v : Int}
    (h0 : bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext k 0 ch = some (k10, sc0))
    (hv : -4096 ≤ v) :
    bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext k v ch = some (k10, sc0 + v) := by
  unfold bridgeMidNtToRunEntry at h0 ⊢
  dsimp only at h0 ⊢
  have hnot0 : ¬ ((0 : Int) ≤ NEG) := by decide
  have hnotv : ¬ (v ≤ NEG) := by unfold NEG; omega
  simp only [hnot0, hnotv, decide_false, Bool.false_or] at h0 ⊢
  by_cases hg : ((((ch.1 && k.xpA) || (ch.2.1 && aw && k.xwA)) ||
      (ch.1 && ch.2.1)) || (ch.2.2 && (ch.1 || (aqR && ch.2.1)))) = true
  · simp [hg] at h0
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    injection h0 with hp; obtain ⟨hk, hsc⟩ := Prod.mk.inj hp; subst hk hsc
    congr 1; congr 1; omega

theorem checkPoolBrPhBRunV2_sound {stMap : T16 State10} {vecs : T16 VecI}
    {tbl : T16 (List (Nat × Nat))} {p_dst : List Nat} {P_midI : List VecI}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (hrow : checkRangeFast (fun s5 => (tbl.get s5).all fun e =>
      checkBrPhBRunTblEntry stMap has_rR aw aqR ra ext_wb qR1_ext s5 e.1 e.2) 0 32 = true)
    (h : checkPoolBrPhBRunV2 vecs tbl p_dst P_midI = true) :
    poolLeBool DP10.leBool (decodePoolI stMap vecs p_dst)
      (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext (decodePoolIMid P_midI)) = true := by
  unfold poolBridgeMidNtToRun
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolIMid decodePoolI
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hd
  obtain ⟨dvid, hdv_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u hu_mem)
  rw [List.any_eq_true]
  refine ⟨decodeVecI stMap (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv_mem, rfl⟩, ?_⟩
  rw [decodeVecI_eq_rec]
  refine assocDP_leBool_of_vecILeBool hle ?_
  intro s_out vo hm_out
  rcases stepVecI_mem_sound hm_out with hbot | ⟨s5, vi, dshift, hm_u, hs5_lt, hmem_t, hge300, hvo⟩
  · cases hbot
  · have hs5_ok := checkRangeFast_sound hrow (Nat.zero_le s5) (by omega)
    have hent := List.all_eq_true.mp hs5_ok (s_out, dshift) hmem_t
    unfold checkBrPhBRunTblEntry at hent
    obtain ⟨ch, hch_mem, hch_ok⟩ := List.any_eq_true.mp hent
    cases hbr : bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext (midNtOfNat s5) 0 ch with
    | none => rw [hbr] at hch_ok; cases hch_ok
    | some ks =>
      rcases ks with ⟨k10, sc0⟩
      rw [hbr] at hch_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hch_ok
      obtain ⟨⟨hsc0_gt, hst_eq⟩, hd_le⟩ := hch_ok
      have hk10_eq : k10 = stMap.get s_out := st10Eq_eq' hst_eq
      rw [hk10_eq] at hbr
      have hbr_v := bridgeMidNtToRunEntry_shift hbr (v := (vi : Int) - 4096) (by omega)
      have hmem_d := vecIMem_decodeVecIMid hm_u
      have hgt_v : NEG < sc0 + ((vi : Int) - 4096) := by unfold NEG; omega
      have hle_v : (vo : Int) - 4096 ≤ sc0 + ((vi : Int) - 4096) := by omega
      have houter_mono : ∀ (ys : DPMidNt) (a : DP10), (∃ v', (stMap.get s_out, v') ∈ a ∧ sc0 + ((vi : Int) - 4096) ≤ v') →
          ∃ v', (stMap.get s_out, v') ∈ ys.foldl (fun a kv =>
            mid5Choices.foldl (fun a' ch' =>
              match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch' with
              | none => a' | some (k', s') => DP10.insertMax k' s' a') a) a ∧ sc0 + ((vi : Int) - 4096) ≤ v' := by
        intro ys; induction ys with
        | nil => intro _ hx; exact hx
        | cons _ yt ih => intro a hx; simp only [List.foldl_cons]; exact ih _ (foldl_opt_ins10_mono _ _ hx)
      suffices ∃ v', (stMap.get s_out, v') ∈ bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext (decodeVecIMid u) ∧
          sc0 + ((vi : Int) - 4096) ≤ v' by
        obtain ⟨v', hm', hv'⟩ := this; exact ⟨v', hm', le_trans hle_v hv'⟩
      unfold bridgeMidNtToRun
      suffices ∀ (xs : DPMidNt) (acc : DP10), (midNtOfNat s5, (vi : Int) - 4096) ∈ xs →
          ∃ v', (stMap.get s_out, v') ∈ xs.foldl (fun a kv =>
            mid5Choices.foldl (fun a' ch' =>
              match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch' with
              | none => a' | some (k', s') => DP10.insertMax k' s' a') a) acc ∧ sc0 + ((vi : Int) - 4096) ≤ v' from
        this (decodeVecIMid u) [] hmem_d
      intro xs; induction xs with
      | nil => intro _ hm; cases hm
      | cons _ xt ih =>
        intro acc hm; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · exact houter_mono xt _ (foldl_opt_ins10_mem _ hch_mem hbr_v hgt_v acc)
        · exact ih _ htl

def checkBrPhBR0TblEntry (aw aqR : Bool) (ext_wb s5 s13 dshift : Nat) : Bool :=
  let k := midNtOfNat s5
  let tgt := st13OfNat s13
  mid5Choices.any fun ch =>
    let r := bridgeMidNtToR0Entry aw aqR ext_wb k 0 ch
    decide (-500 < r.2) && (r.1 == tgt) && decide ((dshift : Int) ≤ r.2 + 300)

def checkPoolBrPhBR0V2 (tbl : T16 (List (Nat × Nat))) (outI P_midI : List VecI) : Bool :=
  P_midI.all fun u =>
    let out := stepVecI 32 tbl u .e
    outI.any fun wi => vecILeBool wi out

private lemma bridgeMidNtToR0Entry_shift {aw aqR : Bool} {ext_wb : Nat}
    {k : MidNtState} {ch : Bool × Bool × Bool} {v : Int}
    (h0 : -500 < (bridgeMidNtToR0Entry aw aqR ext_wb k 0 ch).2) (hv : -4096 ≤ v) :
    (bridgeMidNtToR0Entry aw aqR ext_wb k v ch).1 = (bridgeMidNtToR0Entry aw aqR ext_wb k 0 ch).1 ∧
    (bridgeMidNtToR0Entry aw aqR ext_wb k v ch).2 = (bridgeMidNtToR0Entry aw aqR ext_wb k 0 ch).2 + v := by
  unfold bridgeMidNtToR0Entry at h0 ⊢
  dsimp only at h0 ⊢
  have hnot0 : ¬ ((0 : Int) ≤ NEG) := by decide
  have hnotv : ¬ (v ≤ NEG) := by unfold NEG; omega
  simp only [hnot0, hnotv, decide_false, Bool.false_or] at h0 ⊢
  by_cases hg : ((((ch.1 && k.xpA) || (ch.2.1 && aw && k.xwA)) ||
      (ch.1 && ch.2.1)) || (ch.1 && ch.2.2)) = true
  · simp [hg, NEG] at h0
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩

theorem checkPoolBrPhBR0V2_sound {tbl : T16 (List (Nat × Nat))} {outI P_midI : List VecI}
    {P_out : List DP13} {aw aqR : Bool} {ext_wb : Nat}
    (hpout : checkOutPoolI P_out outI = true)
    (hrow : checkRangeFast (fun s5 => (tbl.get s5).all fun e =>
      checkBrPhBR0TblEntry aw aqR ext_wb s5 e.1 e.2) 0 32 = true)
    (h : checkPoolBrPhBR0V2 tbl outI P_midI = true) :
    poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR ext_wb (decodePoolIMid P_midI)) = true := by
  unfold poolBridgeMidNtToR0
  apply poolLeBool_paretoMap_of_forall
  unfold decodePoolIMid
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hd
  obtain ⟨wi, hwi_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u hu_mem)
  obtain ⟨w, hw_mem, hw_le⟩ := checkOutPoolI_sound hpout hwi_mem
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, dp13_leBool_of_vecILeBool hw_le hle ?_
    (fun s => by unfold bridgeMidNtToR0; rw [DP13.get_ofFn]; exact foldl_max_ge_init_v2 _ _ NEG)⟩
  intro s13 vo hm_out
  rcases stepVecI_mem_sound hm_out with hbot | ⟨s5, vi, dshift, hm_u, hs5_lt, hmem_t, hge300, hvo⟩
  · cases hbot
  · have hs5_ok := checkRangeFast_sound hrow (Nat.zero_le s5) (by omega)
    have hent := List.all_eq_true.mp hs5_ok (s13, dshift) hmem_t
    unfold checkBrPhBR0TblEntry at hent
    obtain ⟨ch, hch_mem, hch_ok⟩ := List.any_eq_true.mp hent
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch_ok
    obtain ⟨⟨hr_gt, hr_st⟩, hd_le⟩ := hch_ok
    have hsh := bridgeMidNtToR0Entry_shift hr_gt (v := (vi : Int) - 4096) (by omega)
    have hmem_d := vecIMem_decodeVecIMid hm_u
    unfold bridgeMidNtToR0
    rw [DP13.get_ofFn]
    have hpair : ((midNtOfNat s5, (vi : Int) - 4096), ch) ∈
        (decodeVecIMid u).flatMap (fun kv' => mid5Choices.map fun ch' => (kv', ch')) := by
      rw [List.mem_flatMap]; exact ⟨_, hmem_d, List.mem_map.mpr ⟨ch, hch_mem, rfl⟩⟩
    have hge_f := foldl_max_ge_mem_v2
      (l := (decodeVecIMid u).flatMap (fun kv' => mid5Choices.map fun ch' => (kv', ch')))
      (f := fun x => let (t, sc) := bridgeMidNtToR0Entry aw aqR ext_wb x.1.1 x.1.2 x.2
        if t == st13OfNat s13 then sc else NEG) hpair NEG
    dsimp only at hge_f
    rw [hsh.1, hsh.2, hr_st] at hge_f
    simp only [beq_self_eq_true, ↓reduceIte] at hge_f
    exact le_trans (by omega) hge_f

/-! ## Section 6: Compact Definitional Abbreviations for `VecI` & `T16` Tables -/

abbrev zv : T16 VecI := .l .e
abbrev zTT : T16 (List (Nat × List Nat)) := .l []
abbrev zVI : T16 (List VecI) := .l []

abbrev vi1 (s0 x0 : Nat) : VecI := .c s0 x0 .e
abbrev vi2 (s0 x0 s1 x1 : Nat) : VecI := .c s0 x0 (.c s1 x1 .e)
abbrev vi3 (s0 x0 s1 x1 s2 x2 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 .e))
abbrev vi4 (s0 x0 s1 x1 s2 x2 s3 x3 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 .e)))
abbrev vi5 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 .e))))
abbrev vi6 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 .e)))))
abbrev vi7 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 .e))))))
abbrev vi8 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 .e)))))))
abbrev vi9 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 .e))))))))
abbrev vi10 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 .e)))))))))
abbrev vi11 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 s10 x10 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 .e))))))))))
abbrev vi12 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 s10 x10 s11 x11 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 .e)))))))))))
abbrev vi13 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 s10 x10 s11 x11 s12 x12 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 .e))))))))))))
abbrev vi14 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 s10 x10 s11 x11 s12 x12 s13 x13 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 (.c s13 x13 .e)))))))))))))
abbrev vi15 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 s10 x10 s11 x11 s12 x12 s13 x13 s14 x14 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 (.c s13 x13 (.c s14 x14 .e))))))))))))))
abbrev vi16 (s0 x0 s1 x1 s2 x2 s3 x3 s4 x4 s5 x5 s6 x6 s7 x7 s8 x8 s9 x9 s10 x10 s11 x11 s12 x12 s13 x13 s14 x14 s15 x15 : Nat) : VecI := .c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 (.c s13 x13 (.c s14 x14 (.c s15 x15 .e)))))))))))))))

abbrev q1 (a0 : VecI) : T16 VecI := .n (.l a0) zv zv zv zv zv zv zv zv zv zv zv zv zv zv zv
abbrev q2 (a0 a1 : VecI) : T16 VecI := .n (.l a0) (.l a1) zv zv zv zv zv zv zv zv zv zv zv zv zv zv
abbrev q3 (a0 a1 a2 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) zv zv zv zv zv zv zv zv zv zv zv zv zv
abbrev q4 (a0 a1 a2 a3 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) zv zv zv zv zv zv zv zv zv zv zv zv
abbrev q5 (a0 a1 a2 a3 a4 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) zv zv zv zv zv zv zv zv zv zv zv
abbrev q6 (a0 a1 a2 a3 a4 a5 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) zv zv zv zv zv zv zv zv zv zv
abbrev q7 (a0 a1 a2 a3 a4 a5 a6 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) zv zv zv zv zv zv zv zv zv
abbrev q8 (a0 a1 a2 a3 a4 a5 a6 a7 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) zv zv zv zv zv zv zv zv
abbrev q9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) zv zv zv zv zv zv zv
abbrev q10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) zv zv zv zv zv zv
abbrev q11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) zv zv zv zv zv
abbrev q12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) zv zv zv zv
abbrev q13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) zv zv zv
abbrev q14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) zv zv
abbrev q15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) zv
abbrev q16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : VecI) : T16 VecI := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) (.l a15)

end Erdos1066.Lower19_72.CertRuleFastV2
