module

public import Erdos1066.Lower19_72_DPBridge

@[expose] public section

/-!
# Corner-Interval DP Bridges (`m5i_v10`, `mnti_v10`) & Soundness (`19 / 72`)

Pure-kernel executable operators and first-principles soundness proofs for the remaining
corner-interval transitions (`propagate_open_left_sweep_v10`, `bridge_mid5_corner_to_step1`,
and `bridge_midnt_corner5_v9`) against `MinimalCounterexample19_72`
(ZERO `sorry`, ZERO `native_decide`, standard kernel axioms only):

1. **`Open6State`, `DP6`, `Open6Frontier`, `SoundDP6`**:
   - `extractRunToOpen6`: exact mirror of `extract_open` in `propagate_open_left_sweep_v10`.
   - `frontierToOpen6L0` & `m1OutToOpen6L0`: exact `L4 = 0` entry bridges for `mnti_v10`.
2. **`bridgeMid5ToRun` & `SoundDP10.bridgeMid5ToRun`**:
   Exact mirror of `bridge_mid5_corner_to_step1` (`m5i_v10`).
3. **`MidNtState`, `DPMidNt`, `MidNtFrontier`, `bridgeMidNtStepA`, `SoundDPMidNt.stepA`**:
   Exact mirror of Phase A of `bridge_midnt_corner5_v9` (`L4 = 0` and `L4 ≥ 1`).
4. **`bridgeMidNtToRun` (`R4 ≥ 1`) & `bridgeMidNtToR0` (`R4 = 0`)**:
   Exact mirrors of Phase B of `bridge_midnt_corner5_v9` with full geometric soundness.
-/

namespace Erdos1066.Lower19_72.DPCorner

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge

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

/-! ## Section 1: `Open6State`, `DP6`, `Open6Frontier`, and Left-Run Extraction -/

/-- 6-bit open-left frontier state `(xp_M, xq_M, cov_pM, cov_qM, cov_sM, ne)` entering a `mid5`
or `midnt` corner. -/
structure Open6State where
  xp : Bool
  xq : Bool
  cp : Bool
  cq : Bool
  cs : Bool
  ne : Bool
  deriving DecidableEq, Repr

/-- Sparse 6-bit DP table. -/
abbrev DP6 := List (Open6State × Int)

namespace DP6

def insertMax (k : Open6State) (v : Int) : DP6 → DP6
  | [] => if v ≤ NEG then [] else [(k, v)]
  | (k0, v0) :: rest =>
    if k == k0 then (k0, max v v0) :: rest
    else (k0, v0) :: insertMax k v rest

def norm (k : Open6State) (has_sL : Bool) : Open6State :=
  { xp := k.xp
    xq := k.xq
    cp := if k.xp then false else k.cp
    cq := if k.xq then false else k.cq
    cs := if !has_sL then false else if k.xq then true else k.cs
    ne := k.ne }

end DP6

/-- Geometric open-left frontier entering a `mid5` or `midnt` corner.
When `L4_is_zero = false`, `qM = some q` lies inside `proc` (the last `q`-vertex of the left run).
When `L4_is_zero = true`, `qM` (if `some q`) lies outside `proc` (an open boundary apex). -/
structure Open6Frontier (M : MinimalCounterexample19_72) (L4_is_zero : Bool) where
  proc : Finset Plane
  hproc_sub : proc ⊆ M.X
  charged : Finset Plane
  hcharged_sub : charged ⊆ M.X
  pM : Plane
  hpM_mem : pM ∈ proc
  hpM_not_ch : pM ∉ charged
  qM : Option Plane
  hqM_spec : ∀ q, qM = some q →
    q ∈ M.X ∧ q ∉ charged ∧ q ≠ pM ∧ (if L4_is_zero then q ∉ proc else q ∈ proc)
  sM : Option Plane
  hsM_spec : ∀ u, sM = some u →
    u ∈ M.X ∧ u ∉ proc ∧ u ∉ charged ∧ (∀ q, qM = some q → q ≠ u)

noncomputable def Open6Frontier.penScorePre {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (T pre : Finset Plane) : Int :=
  W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int)

def Open6Frontier.Realizes {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (k : Open6State) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (k.ne = true → T.Nonempty) ∧
    (F.pM ∈ T ↔ k.xp = true) ∧
    (F.pM ∈ openNbPlane M.X T → k.cp = true ∨ F.pM ∈ pre) ∧
    (L4_is_zero = false → ∀ q, F.qM = some q → (q ∈ T ↔ k.xq = true)) ∧
    (L4_is_zero = true → k.xq = false) ∧
    (∀ q, F.qM = some q → q ∈ openNbPlane M.X T → (if L4_is_zero then (k.cq || k.xp) else k.cq) = true ∨ q ∈ pre) ∧
    (∀ u, F.sM = some u → u ∈ openNbPlane M.X T → k.cs = true ∨ u ∈ pre) ∧
    val ≤ F.penScorePre T pre

def SoundDP6 {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (dp : DP6) : Prop :=
  ∀ p ∈ dp, NEG < p.2 → F.Realizes p.1 p.2

theorem SoundDP6.insertMax {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {dp : DP6} {k : Open6State} {v : Int}
    (hdp : SoundDP6 F dp) (hv : NEG < v → F.Realizes k v) :
    SoundDP6 F (DP6.insertMax k v dp) := by
  induction dp with
  | nil =>
    intro p hp hgt
    dsimp only [DP6.insertMax] at hp
    by_cases hle : v ≤ NEG
    · simp [hle] at hp
    · simp only [hle, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hv hgt
  | cons hd tl ih =>
    intro p hp hgt
    dsimp only [DP6.insertMax] at hp
    have hhd : NEG < hd.2 → F.Realizes hd.1 hd.2 := fun h => hdp hd (List.mem_cons_self ..) h
    have htl : SoundDP6 F tl := fun q hq => hdp q (List.mem_cons_of_mem _ hq)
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

/-- Exact mirror of `extract_open` in `propagate_open_left_sweep_v10`: closes `s_{k-2}`, `r_{k-1}`,
`t_{k-2}` and produces `DP6` with optional `s_{k-1}` tracked in `cs`. -/
def extractRunToOpen6 (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool) (d : DP10) : DP6 :=
  let s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
  let r_km1_op : Bool := has_L_km1 && !t_km2_ex
  d.foldl (fun acc kv =>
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
      DP6.insertMax k6 sc acc) []

/-- Soundness of `extractRunToOpen6` (`propagate_open_left_sweep_v10`). -/
theorem SoundDP6.extractRunToOpen6 {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool} {d : DP10}
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = t_km2_ex)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged))
    (hd : SoundDP10 F d) :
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
  have hstep : ∀ (xs : DP10) (acc : DP6), SoundDP10 F xs → SoundDP6 F' acc →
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
        obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, _, hsc⟩ :=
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
            have hop : t_km2_ex = true := by rw [← ht_eq, ht]; rfl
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
          obtain ⟨huNb, huCh | huPreSw⟩ := hu
          · by_cases hup : u ∈ pre
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hup⟩)
            · have huCh1 := (Finset.mem_sdiff.mp huCh).1
              rcases mem_insOpt.mp huCh1 with ht | hu1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [StPrev, ht, huNb, hup])))
              · rcases mem_insOpt.mp hu1 with hs | hu2
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup]))
                · rcases mem_insOpt.mp hu2 with hr | huOld
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup])))
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ huOld⟩)
          · rcases Finset.mem_union.mp huPreSw with huPre | huSw
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ huPre⟩)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_inter.mp (Finset.mem_inter.mp huSw).2).1⟩)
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
          rcases (hsM_spec u hu).2.2 x (hsub hxT) hdxu with rfl | htx | huCh
          · left; have h1 : k.xq = true := hxq.mp hxT; simp [DP6.norm, hRM, h1]
          · left; have h1 : k.xt = true := (hxt x htx).mp hxT; simp [DP6.norm, hRM, h1]
          · right
            have hu' : sM = some u := hu
            have huSfl : u ∈ Sfl := by unfold Sfl; simp [insOpt, hu']
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnb, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩)
        · simp only [Open6Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
          have hWN : W_N ≤ 0 := by decide
          have hm := mul_le_mul_of_nonpos_left hcard_all hWN
          rw [bool_if_mul (s_km2_op && k.cs) W_N,
              bool_if_mul (r_km1_op && k.cr) W_N,
              bool_if_mul (t_km2_ex && !k.xt && k.ct) W_N]
          linarith
  exact hstep d [] hd (fun _ h => by cases h)

/-- `L4 = 0` entry bridge from a standard `Frontier` (`from_m1 = false`) into `DP6` for `mnti_v10`. -/
def frontierToOpen6L0 (qa_in : Bool) (d : DP13) : DP6 :=
  let d0 := d.closeS
  State13.all.foldl (fun acc s =>
    let sc := d0.get s
    if sc ≤ NEG then acc
    else
      let k6 : Open6State := { xp := s.xp, xq := false, cp := s.cp, cq := qa_in && s.cq, cs := false, ne := s.ne }
      DP6.insertMax k6 sc acc) []

/-- Soundness of `frontierToOpen6L0` (`L4 = 0, from_m1 = false`). -/
theorem SoundDP6.frontierToOpen6L0 {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (qa_in : Bool) (hqa : F.qCur.isSome = qa_in)
    (hd : SoundDP13 F d) :
    SoundDP6
      ({ proc := F.proc
         hproc_sub := F.hproc_sub
         charged := match F.sCur with | some u => insert u F.charged | none => F.charged
         hcharged_sub := by
           cases hs : F.sCur with
           | none => exact F.hcharged_sub
           | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
         pM := F.pCur
         hpM_mem := F.hp_mem
         hpM_not_ch := by
           cases hs : F.sCur with
           | none => exact F.hp_not_ch
           | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩
         qM := F.qCur
         hqM_spec := fun q hq => by
           refine ⟨(F.hq_sub q hq).1, ?_, fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), (F.hq_sub q hq).2.1⟩
           cases hs : F.sCur with
           | none => exact (F.hq_sub q hq).2.2
           | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
         sM := none
         hsM_spec := fun _ h => by cases h } : Open6Frontier M true)
      (DPCorner.frontierToOpen6L0 qa_in d) := by
  have hcs := hd.closeS
  let F' : Open6Frontier M true :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      pM := F.pCur
      hpM_mem := F.hp_mem
      hpM_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩
      qM := F.qCur
      hqM_spec := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, ?_, fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), (F.hq_sub q hq).2.1⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sM := none
      hsM_spec := fun _ h => by cases h }
  have hfold : ∀ (ss : List State13) (acc : DP6), SoundDP6 F' acc →
      SoundDP6 F' (ss.foldl (fun acc s =>
        let sc := d.closeS.get s
        if sc ≤ NEG then acc
        else
          let k6 : Open6State := { xp := s.xp, xq := false, cp := s.cp, cq := qa_in && s.cq, cs := false, ne := s.ne }
          DP6.insertMax k6 sc acc) acc) := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s tl ih =>
      intro acc hacc; simp only [List.foldl_cons]
      apply ih
      by_cases hle : d.closeS.get s ≤ NEG
      · simp [hle]; exact hacc
      · simp only [hle, ↓reduceIte]
        apply SoundDP6.insertMax hacc
        intro _
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, _, _, hsc⟩ := hcs s (lt_of_not_ge hle)
        refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, (fun h => by cases h), (fun _ => rfl), ?_, (fun _ h => by cases h), hsc⟩
        intro q hq hnb
        have hqat : qa_in = true := by change F.qCur = some q at hq; rw [← hqa, hq]; rfl
        rcases hcq q hq hnb with h1 | h2
        · left; simp [hqat, h1]
        · right; exact h2
  exact hfold State13.all [] (fun _ h => by cases h)

/-- `L4 = 0` entry bridge from an `M1OutFrontier` (`from_m1 = true`) into `DP6` for `mnti_v10`. -/
def m1OutToOpen6L0 (d : DP14) : DP6 :=
  M1State.all.foldl (fun acc s =>
    let sc := d.get s
    if sc ≤ NEG then acc
    else
      let k6 : Open6State := { xp := s.xp, xq := false, cp := s.cp, cq := s.xp || s.cs, cs := false, ne := s.ne }
      DP6.insertMax k6 sc acc) []

/-- Soundness of `m1OutToOpen6L0` (`L4 = 0, from_m1 = true`) with triangle apex `qB` on `(p_b, p_a)`. -/
theorem SoundDP6.m1OutToOpen6L0 {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (qB : Plane) (hqB_X : qB ∈ M.X) (hqB_not_proc : qB ∉ F.proc) (hqB_not_ch : qB ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qB)
    (hqB_only : ∀ x ∈ F.proc, dist x qB = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hd : SoundM1Out F d) :
    SoundDP6
      ({ proc := F.proc
         hproc_sub := F.hproc_sub
         charged := insOpt F.qLeft F.charged
         hcharged_sub := insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1)
         pM := F.pCur
         hpM_mem := F.hp_mem
         hpM_not_ch := notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)
         qM := some qB
         hqM_spec := fun q hq => by
           cases hq
           exact ⟨hqB_X, notMem_insOpt hqB_not_ch hqB_ne_qL, fun h => hqB_not_proc (h ▸ F.hp_mem), hqB_not_proc⟩
         sM := none
         hsM_spec := fun _ h => by cases h } : Open6Frontier M true)
      (DPCorner.m1OutToOpen6L0 d) := by
  let F' : Open6Frontier M true :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.qLeft F.charged
      hcharged_sub := insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1)
      pM := F.pCur
      hpM_mem := F.hp_mem
      hpM_not_ch := notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)
      qM := some qB
      hqM_spec := fun q hq => by
        cases hq
        exact ⟨hqB_X, notMem_insOpt hqB_not_ch hqB_ne_qL, fun h => hqB_not_proc (h ▸ F.hp_mem), hqB_not_proc⟩
      sM := none
      hsM_spec := fun _ h => by cases h }
  have hfold : ∀ (ss : List M1State) (acc : DP6), SoundDP6 F' acc →
      SoundDP6 F' (ss.foldl (fun acc s =>
        let sc := d.get s
        if sc ≤ NEG then acc
        else
          let k6 : Open6State := { xp := s.xp, xq := false, cp := s.cp, cq := s.xp || s.cs, cs := false, ne := s.ne }
          DP6.insertMax k6 sc acc) acc) := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s tl ih =>
      intro acc hacc; simp only [List.foldl_cons]
      apply ih
      by_cases hle : d.get s ≤ NEG
      · simp [hle]; exact hacc
      · simp only [hle, ↓reduceIte]
        apply SoundDP6.insertMax hacc
        intro _
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hunp, _, hsc⟩ := hd s (lt_of_not_ge hle)
        have hnb_q := F.card_insOpt_le hqT hunp
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hnb_q hWN
        refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, (fun h => by cases h), (fun _ => rfl), ?_, (fun _ h => by cases h), ?_⟩
        · intro q hq hnb; cases hq; left
          obtain ⟨_, _, x, hxT, hdxq⟩ := Finset.mem_filter.mp hnb
          rcases hqB_only x (hsub hxT) hdxq with rfl | hqx
          · have h1 : s.xp = true := hxp.mp hxT; simp [h1]
          · have h1 : s.cs = true := (hqT x hqx).mp hxT; simp [h1]
        · simp only [Open6Frontier.penScorePre]; linarith
  exact hfold M1State.all [] (fun _ h => by cases h)

/-! ## Section 2: `bridgeMid5ToRun` (`bridge_mid5_corner_to_step1`) & Soundness -/

/-- The `6` valid `(xp_c, xu_5, xq_c)` choices across a `mid5` corner `(p_c, u_5, q_c)`. -/
def mid5Choices : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true),
   (true, false, false), (true, false, true),
   (false, true, false), (false, true, true)]

/-- Single-entry transition of `bridge_mid5_corner_to_step1`. -/
def bridgeMid5Entry (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat)
    (k : Open6State) (sc0 : Int) (ch : Bool × Bool × Bool) : Option (State10 × Int) :=
  let xp_c := ch.1; let xu_5 := ch.2.1; let xq_c := ch.2.2
  if sc0 ≤ NEG || (xp_c && (k.xp || k.xq)) || (xu_5 && adj_L && k.xq) ||
     (xq_c && (xp_c || (adj_R && xu_5))) || (xp_c && xu_5) then none
  else
    let sc_c : Int :=
      sc0 +
      W_S * ((if xp_c then (1 : Int) else 0) + (if xu_5 then 1 else 0)) +
      W_N * (if xu_5 then (ext_u5 : Int) else 0) +
      (if !k.xp && (k.cp || xp_c) then W_N else 0) +
      (if !k.xq && (k.cq || xp_c || (adj_L && xu_5)) then W_N else 0) +
      (if has_sL && (k.cs || (s_adj && xu_5)) then W_N else 0)
    let cov_pc : Bool := k.xp || k.xq || xu_5
    let cov_u5 : Bool := xp_c || (adj_L && k.xq)
    let sc : Int :=
      sc_c +
      (if xq_c then W_S + (qR1_ext : Int) * W_N else 0) +
      (if !xu_5 && (cov_u5 || (adj_R && xq_c)) then W_N else 0)
    let k10 : State10 :=
      { xp := xp_c
        xq := xq_c
        xt := false
        cp := cov_pc || xq_c
        cq := xp_c || (adj_R && xu_5)
        ct := false
        cs := false
        cr := has_rR && (xq_c || (r_adj && xu_5))
        crPre := false
        ne := k.ne || xp_c || xu_5 || xq_c }
    some (k10, sc)

/-- Pure-kernel mirror of `bridge_mid5_corner_to_step1` (`DP6 → DP10`). -/
def bridgeMid5ToRun (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat)
    (d : DP6) : DP10 :=
  d.foldl (fun acc kv =>
    mid5Choices.foldl (fun a ch =>
      match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
      | none => a
      | some (k10, sc) => DP10.insertMax k10 sc a) acc) []

/-- Geometric `mid5` corner step from `Open6Frontier M false` across `(p_c, u_5, q_c)` with
optional right-run neighbor `r_1`. -/
structure Mid5CornerStep {M : MinimalCounterexample19_72} (F : Open6Frontier M false)
    (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat) where
  qM_val : Plane
  hqM_eq : F.qM = some qM_val
  hsL_eq : F.sM.isSome = has_sL
  pC : Plane
  u5 : Plane
  qC : Plane
  r1 : Option Plane
  hpC_X : pC ∈ M.X
  hu5_X : u5 ∈ M.X
  hqC_X : qC ∈ M.X
  hr1_eq : r1.isSome = has_rR
  hpC_fresh : pC ∉ F.proc ∧ pC ∉ F.charged ∧ pC ≠ u5 ∧ pC ≠ qC ∧ (∀ u, F.sM = some u → u ≠ pC)
  hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ u5 ≠ qC ∧ (∀ u, F.sM = some u → u ≠ u5)
  hqC_fresh : qC ∉ F.proc ∧ qC ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ qC)
  hpC_only_pq : ∀ x ∈ F.proc, dist x pC = 1 → x = F.pM ∨ x = qM_val
  hpC_ext : unitNbs M.X pC ∩ (F.charged \ insOpt r1 ∅) = ∅
  hpC_no_sM : ∀ u, F.sM = some u → dist pC u ≠ 1
  hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 → adj_L = true ∧ x = qM_val
  hu5_ext : (unitNbs M.X u5 ∩ (F.charged \ insOpt r1 ∅)).card ≤ ext_u5
  hu5_sM : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true
  hqC_no_proc : ∀ x ∈ F.proc, dist x qC ≠ 1
  hqC_ext : (unitNbs M.X qC ∩ (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext
  hqC_no_sM : ∀ u, F.sM = some u → dist qC u ≠ 1
  hu5_qC : dist u5 qC = 1 → adj_R = true
  hr1_spec : ∀ r, r1 = some r →
    r ∈ M.X ∧ r ∉ insert pC (insert qC (insert u5 F.proc)) ∧
    (∀ x ∈ insert pC (insert qC F.proc), dist x r = 1 → x = qC ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
    (dist u5 r = 1 → r_adj = true)

/-- Target `RunFrontier` after crossing a `mid5` corner. -/
noncomputable def Mid5CornerStep.nextFrontier {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext) : RunFrontier M :=
  { proc := insert S.pC (insert S.qC (insert S.u5 F.proc))
    hproc_sub := Finset.insert_subset S.hpC_X (Finset.insert_subset S.hqC_X (Finset.insert_subset S.hu5_X F.hproc_sub))
    charged := insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) \ insOpt S.r1 ∅
    hcharged_sub := Finset.sdiff_subset.trans (Finset.insert_subset S.hu5_X
      (Finset.insert_subset (F.hproc_sub F.hpM_mem)
        (Finset.insert_subset (F.hqM_spec S.qM_val S.hqM_eq).1
          (insOpt_subset F.hcharged_sub (fun u hu => (F.hsM_spec u hu).1)))))
    pPrev := S.pC
    qPrev := S.qC
    hp_mem := Finset.mem_insert_self _ _
    hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    hp_not_ch := by
      intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hpC_fresh.2.2.1 h
      · exact S.hpC_fresh.1 (h ▸ F.hpM_mem)
      · exact S.hpC_fresh.1 (h ▸ (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
      · exact notMem_insOpt S.hpC_fresh.2.1 S.hpC_fresh.2.2.2.2 h
    hq_not_ch := by
      intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hu5_fresh.2.2.1.symm h
      · exact S.hqC_fresh.1 (h ▸ F.hpM_mem)
      · exact S.hqC_fresh.1 (h ▸ (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
      · exact notMem_insOpt S.hqC_fresh.2.1 S.hqC_fresh.2.2 h
    hpq_ne := S.hpC_fresh.2.2.2.1
    tPrev := none
    ht_mem := fun _ h => by cases h
    sPrev := none
    rCur := S.r1
    rNext := none
    hs_sub := fun _ h => by cases h
    hr_sub := fun r hr => ⟨(S.hr1_spec r hr).1, (S.hr1_spec r hr).2.1,
      fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hr])⟩
    hrn_sub := fun _ h => by cases h }

/-- Full geometric soundness of `bridgeMid5ToRun` (`bridge_mid5_corner_to_step1`). -/
theorem SoundDP10.bridgeMid5ToRun {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat} {d : DP6}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hd : SoundDP6 F d) :
    SoundDP10 S.nextFrontier
      (DPCorner.bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d) := by
  classical
  have hinner : ∀ (kv : Open6State × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10),
      (NEG < kv.2 → F.Realizes kv.1 kv.2) → SoundDP10 S.nextFrontier acc →
      SoundDP10 S.nextFrontier (chs.foldl (fun a ch =>
        match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
        | none => a
        | some (k10, sc) => DP10.insertMax k10 sc a) acc) := by
    intro kv chs
    induction chs with
    | nil => intro acc _ hacc; exact hacc
    | cons ch tl ih =>
      intro acc hkv hacc
      simp only [List.foldl_cons]
      apply ih _ hkv
      rcases kv with ⟨k, sc0⟩
      dsimp only at hkv
      rcases ch with ⟨xp_c, xu_5, xq_c⟩
      cases hstep : bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext k sc0 (xp_c, xu_5, xq_c) with
      | none => exact hacc
      | some p =>
        rcases p with ⟨k10, sc⟩
        apply SoundDP10.insertMax hacc
        intro _
        dsimp only [bridgeMid5Entry] at hstep
        have hguard :
            ((((sc0 ≤ NEG || (xp_c && (k.xp || k.xq))) || (xu_5 && adj_L && k.xq)) ||
              (xq_c && (xp_c || (adj_R && xu_5)))) || (xp_c && xu_5)) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hstep
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hk_eq, hsc_eq⟩
        subst hk_eq; subst hsc_eq
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hguard
        obtain ⟨⟨⟨⟨hv_not_le, hno_pc_pq⟩, hno_u5_q⟩, hno_qc⟩, hno_pc_u5⟩ := hguard
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hxq_all, _, hcq_all, hcs, hsc⟩ := hkv (lt_of_not_ge hv_not_le)
        have hxq : S.qM_val ∈ T ↔ k.xq = true := hxq_all rfl S.qM_val S.hqM_eq
        have hcq : S.qM_val ∈ openNbPlane M.X T → k.cq = true ∨ S.qM_val ∈ pre := hcq_all S.qM_val S.hqM_eq
        let Ap : Finset Plane := if xp_c then {S.pC} else ∅
        let Au : Finset Plane := if xu_5 then {S.u5} else ∅
        let Aq : Finset Plane := if xq_c then {S.qC} else ∅
        let T' : Finset Plane := T ∪ (Ap ∪ (Au ∪ Aq))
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
        have hmem_T' : ∀ x, x ∈ T' ↔
            x ∈ T ∨ (xp_c = true ∧ x = S.pC) ∨ (xu_5 = true ∧ x = S.u5) ∨ (xq_c = true ∧ x = S.qC) := by
          intro x; simp only [T', Ap, Au, Aq, Finset.mem_union]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl h
            · cases hp : xp_c <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
            · cases hu : xu_5 <;> simp [hu] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
            · cases hq : xq_c <;> simp [hq] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
          · rintro (h | ⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨hq, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl (by simp [hp]))
            · exact Or.inr (Or.inr (Or.inl (by simp [hu])))
            · exact Or.inr (Or.inr (Or.inr (by simp [hq])))
        have hT'_sub : T' ⊆ S.nextFrontier.proc := by
          intro x hx
          change x ∈ insert S.pC (insert S.qC (insert S.u5 F.proc))
          rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ | ⟨hx3, rfl⟩ <;>
            rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩ | ⟨hy3, rfl⟩
          · exact hind hxT hyT hxy hd1
          · rcases S.hpC_only_pq x (hsub hxT) hd1 with rfl | rfl
            · have h1 := hxp.mp hxT; simp [hy1, h1] at hno_pc_pq
            · have h1 := hxq.mp hxT; simp [hy1, h1] at hno_pc_pq
          · obtain ⟨haL, rfl⟩ := S.hu5_only_proc x (hsub hxT) hd1
            have h1 := hxq.mp hxT; simp [hy2, haL, h1] at hno_u5_q
          · exact S.hqC_no_proc x (hsub hxT) hd1
          · rw [dist_comm] at hd1
            rcases S.hpC_only_pq y (hsub hyT) hd1 with rfl | rfl
            · have h1 := hxp.mp hyT; simp [hx1, h1] at hno_pc_pq
            · have h1 := hxq.mp hyT; simp [hx1, h1] at hno_pc_pq
          · exact hxy rfl
          · simp [hx1, hy2] at hno_pc_u5
          · simp [hy3, hx1] at hno_qc
          · rw [dist_comm] at hd1
            obtain ⟨haL, rfl⟩ := S.hu5_only_proc y (hsub hyT) hd1
            have h1 := hxq.mp hyT; simp [hx2, haL, h1] at hno_u5_q
          · simp [hy1, hx2] at hno_pc_u5
          · exact hxy rfl
          · have haR := S.hu5_qC hd1; simp [hy3, haR, hx2] at hno_qc
          · rw [dist_comm] at hd1; exact S.hqC_no_proc y (hsub hyT) hd1
          · simp [hx3, hy1] at hno_qc
          · rw [dist_comm] at hd1; have haR := S.hu5_qC hd1; simp [hx3, haR, hy2] at hno_qc
          · exact hxy rfl
        have hT'_ne : (k.ne || xp_c || xu_5 || xq_c) = true → T'.Nonempty := by
          intro h
          by_cases h1 : k.ne = true
          · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
          · by_cases h2 : xp_c = true
            · exact ⟨S.pC, (hmem_T' S.pC).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
            · by_cases h3 : xu_5 = true
              · exact ⟨S.u5, (hmem_T' S.u5).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
              · have h4 : xq_c = true := by
                  cases h1' : k.ne <;> cases h2' : xp_c <;> cases h3' : xu_5 <;> cases h4' : xq_c <;> simp_all
                exact ⟨S.qC, (hmem_T' S.qC).mpr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
        have hT'_xp : S.pC ∈ T' ↔ xp_c = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩ | ⟨_, hne'⟩)
            · exact absurd (hsub hT) S.hpC_fresh.1
            · exact h
            · exact absurd hne' S.hpC_fresh.2.2.1
            · exact absurd hne' S.hpC_fresh.2.2.2.1
          · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
        have hT'_xq : S.qC ∈ T' ↔ xq_c = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨h, _⟩)
            · exact absurd (hsub hT) S.hqC_fresh.1
            · exact absurd hne'.symm S.hpC_fresh.2.2.2.1
            · exact absurd hne'.symm S.hu5_fresh.2.2.1
            · exact h
          · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
        have hT'_cp : S.pC ∈ openNbPlane M.X T' → (k.xp || k.xq || xu_5 || xq_c) = true ∨ S.pC ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu, rfl⟩ | ⟨hq, rfl⟩
          · rcases S.hpC_only_pq x (hsub hxT) hd1 with rfl | rfl
            · have h1 := hxp.mp hxT; simp [h1]
            · have h1 := hxq.mp hxT; simp [h1]
          · simp at hd1
          · simp [hu]
          · simp [hq]
        have hT'_cq : S.qC ∈ openNbPlane M.X T' → (xp_c || (adj_R && xu_5)) = true ∨ S.qC ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨_, rfl⟩
          · exact absurd hd1 (S.hqC_no_proc x (hsub hxT))
          · simp [hp]
          · have haR := S.hu5_qC hd1; simp [haR, hu]
          · simp at hd1
        have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → (has_rR && (xq_c || (r_adj && xu_5))) = true ∨ r ∈ pre' := by
          intro r hr hnb
          have hRR : has_rR = true := by rw [← S.hr1_eq, hr]; rfl
          obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu, rfl⟩ | ⟨hq, rfl⟩
          · rcases (S.hr1_spec r hr).2.2.1 x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))) hd1 with rfl | ⟨_, hrCh⟩
            · exact absurd (hsub hxT) S.hqC_fresh.1
            · right
              have hrnbT : r ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
              have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, hrSfl⟩⟩), hr_not_T'⟩
          · rcases (S.hr1_spec r hr).2.2.1 S.pC (Finset.mem_insert_self _ _) hd1 with heq | ⟨hpP, _⟩
            · exact absurd heq S.hpC_fresh.2.2.2.1
            · exact absurd hpP S.hpC_fresh.1
          · left; have hra := (S.hr1_spec r hr).2.2.2 hd1; simp [hRR, hra, hu]
          · left; simp [hRR, hq]
        -- Cardinality `|T'| = |T| + xp_c + xu_5 + xq_c`:
        have hdisj_TA : Disjoint T (Ap ∪ (Au ∪ Aq)) := by
          rw [Finset.disjoint_left]; intro x hxT hxA
          simp only [Ap, Au, Aq, Finset.mem_union] at hxA
          rcases hxA with h | h | h
          · cases hp : xp_c <;> simp [hp] at h; exact S.hpC_fresh.1 (h ▸ hsub hxT)
          · cases hu : xu_5 <;> simp [hu] at h; exact S.hu5_fresh.1 (h ▸ hsub hxT)
          · cases hq : xq_c <;> simp [hq] at h; exact S.hqC_fresh.1 (h ▸ hsub hxT)
        have hdisj_p : Disjoint Ap (Au ∪ Aq) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hp : xp_c <;> simp [Ap, hp] at h1
          simp only [Au, Aq, Finset.mem_union] at h2
          rcases h2 with h | h
          · cases hu : xu_5 <;> simp [hu] at h; exact S.hpC_fresh.2.2.1 (h1.symm.trans h)
          · cases hq : xq_c <;> simp [hq] at h; exact S.hpC_fresh.2.2.2.1 (h1.symm.trans h)
        have hdisj_uq : Disjoint Au Aq := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hu : xu_5 <;> simp [Au, hu] at h1
          cases hq : xq_c <;> simp [Aq, hq] at h2
          exact S.hu5_fresh.2.2.1 (h1.symm.trans h2)
        have hT'_card : (T'.card : Int) = (T.card : Int) +
            ((if xp_c then (1 : Int) else 0) + (if xu_5 then 1 else 0)) + (if xq_c then 1 else 0) := by
          have c1 := Finset.card_union_of_disjoint hdisj_TA
          have c2 := Finset.card_union_of_disjoint hdisj_p
          have c3 := Finset.card_union_of_disjoint hdisj_uq
          have hAp : (Ap.card : Int) = if xp_c then 1 else 0 := by cases xp_c <;> simp [Ap]
          have hAu : (Au.card : Int) = if xu_5 then 1 else 0 := by cases xu_5 <;> simp [Au]
          have hAq : (Aq.card : Int) = if xq_c then 1 else 0 := by cases xq_c <;> simp [Aq]
          have hc : T'.card = T.card + Ap.card + Au.card + Aq.card := by dsimp only [T']; rw [c1, c2, c3]; omega
          have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Au.card : Int) + (Aq.card : Int) := by exact_mod_cast hc
          linarith
        -- Neighborhood accounting:
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let Eu5 : Finset Plane := if xu_5 then unitNbs M.X S.u5 ∩ ch_sw else ∅
        let EqC : Finset Plane := if xq_c then unitNbs M.X S.qC ∩ ch_sw else ∅
        let SpM : Finset Plane := if F.pM ∈ openNbPlane M.X T' ∧ F.pM ∉ pre' then {F.pM} else ∅
        let SqM : Finset Plane := if S.qM_val ∈ openNbPlane M.X T' ∧ S.qM_val ∉ pre' then {S.qM_val} else ∅
        let SsM : Finset Plane := F.sM.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let Su5 : Finset Plane := if S.u5 ∈ openNbPlane M.X T' ∧ S.u5 ∉ pre' then {S.u5} else ∅
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hEu5_le : (Eu5.card : Int) ≤ if xu_5 then (ext_u5 : Int) else 0 := by
          cases hu : xu_5 <;> simp [Eu5, hu]; exact_mod_cast S.hu5_ext
        have hEqC_le : (EqC.card : Int) ≤ if xq_c then (qR1_ext : Int) else 0 := by
          cases hq : xq_c <;> simp [EqC, hq]; exact_mod_cast S.hqC_ext
        have hSpM_le : (SpM.card : Int) ≤ if !k.xp && (k.cp || xp_c) then 1 else 0 := by
          by_cases hnb : F.pM ∈ openNbPlane M.X T' ∧ F.pM ∉ pre'
          · have hEq : SpM = {F.pM} := by simp [SpM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
            have hp_not_pre : F.pM ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
            have hxp_f : k.xp = false := by
              cases h : k.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.pM ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
              have h1 : k.cp = true := (hcp hnbT).resolve_right hp_not_pre
              simp [hxp_f, h1]
            · simp [hxp_f, hp]
            · rw [dist_comm] at hdxp
              have hne' := (S.hu5_only_proc F.pM F.hpM_mem hdxp).2
              exact absurd hne'.symm (F.hqM_spec S.qM_val S.hqM_eq).2.2.1
            · rw [dist_comm] at hdxp; exact absurd hdxp (S.hqC_no_proc F.pM F.hpM_mem)
          · have hEq : SpM = ∅ := by simp [SpM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSqM_le : (SqM.card : Int) ≤ if !k.xq && (k.cq || xp_c || (adj_L && xu_5)) then 1 else 0 := by
          by_cases hnb : S.qM_val ∈ openNbPlane M.X T' ∧ S.qM_val ∉ pre'
          · have hEq : SqM = {S.qM_val} := by simp [SqM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
            have hq_not_pre : S.qM_val ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
            have hxq_f : k.xq = false := by
              cases h : k.xq with | false => rfl | true => exact absurd (hT_sub_T' (hxq.mpr h)) hq_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : S.qM_val ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
              have h1 : k.cq = true := (hcq hnbT).resolve_right hq_not_pre
              simp [hxq_f, h1]
            · simp [hxq_f, hp]
            · rw [dist_comm] at hdxq
              have haL := (S.hu5_only_proc S.qM_val (F.hqM_spec S.qM_val S.hqM_eq).2.2.2 hdxq).1
              simp [hxq_f, haL, hu]
            · rw [dist_comm] at hdxq; exact absurd hdxq (S.hqC_no_proc S.qM_val (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
          · have hEq : SqM = ∅ := by simp [SqM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSsM_le : (SsM.card : Int) ≤ if has_sL && (k.cs || (s_adj && xu_5)) then 1 else 0 := by
          cases hs : F.sM with
          | none => simp only [SsM, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hsL : has_sL = true := by rw [← S.hsL_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SsM = {u} := by simp [SsM, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
              rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu5, rfl⟩ | ⟨_, rfl⟩
              · have hnbT : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
                have h1 : k.cs = true := (hcs u hs hnbT).resolve_right hu_not_pre
                simp [hsL, h1]
              · exact absurd hdxu (S.hpC_no_sM u hs)
              · have hsa := S.hu5_sM u hs hdxu; simp [hsL, hsa, hu5]
              · exact absurd hdxu (S.hqC_no_sM u hs)
            · have hEq : SsM = ∅ := by simp [SsM, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSu5_le : (Su5.card : Int) ≤ if !xu_5 && ((xp_c || (adj_L && k.xq)) || (adj_R && xq_c)) then 1 else 0 := by
          by_cases hnb : S.u5 ∈ openNbPlane M.X T' ∧ S.u5 ∉ pre'
          · have hEq : Su5 = {S.u5} := by simp [Su5, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨_, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
            have hu5_f : xu_5 = false := by
              cases h : xu_5 with
              | false => rfl
              | true => exact absurd ((hmem_T' S.u5).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))) hu_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hu5, rfl⟩ | ⟨hq, rfl⟩
            · obtain ⟨haL, rfl⟩ := S.hu5_only_proc x (hsub hxT) hdxu
              have h1 := hxq.mp hxT; simp [hu5_f, haL, h1]
            · simp [hu5_f, hp]
            · simp [hu5_f] at hu5
            · rw [dist_comm] at hdxu; have haR := S.hu5_qC hdxu; simp [hu5_f, haR, hq]
          · have hEq : Su5 = ∅ := by simp [Su5, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hpre_sw_in_C0 : ∀ v ∈ pre_sw, v ∈ C0 := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvP | hvS
          · exact Finset.mem_inter.mpr ⟨hpre hvP, Finset.mem_union_right _ hvP⟩
          · obtain ⟨hvNbT, hvCS⟩ := Finset.mem_inter.mp hvS
            exact Finset.mem_inter.mpr ⟨hvNbT, Finset.mem_union_left _ (Finset.mem_inter.mp hvCS).1⟩
        have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (Eu5 ∪ (EqC ∪ (SpM ∪ (SqM ∪ (SsM ∪ Su5))))) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union] at hv
          obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
          · by_cases hvp : v ∈ pre'
            · exact Finset.mem_union_left _ (hpre_sw_in_C0 v (Finset.mem_sdiff.mp hvp).1)
            · obtain ⟨hvCh1, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
              rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Su5, hvNb, hvp]))))))
              · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ (by simp [SpM, hvNb, hvp]))))
                · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SqM, hvNb, hvp])))))
                  · rcases mem_insOpt.mp hv3 with hs | hvOld
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsM, hs, hvNb, hvp]))))))
                    · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu5, rfl⟩ | ⟨hq, rfl⟩
                      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                          ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
                      · have hm : v ∈ unitNbs M.X S.pC ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩
                        rw [S.hpC_ext] at hm; cases hm
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                          simp only [Eu5, hu5, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                          exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩))
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by
                          simp only [EqC, hq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                          exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩)))
          · exact Finset.mem_union_left _ (hpre_sw_in_C0 v (Finset.mem_sdiff.mp hvPre').1)
        have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
            (C0.card : Int) + (if xu_5 then (ext_u5 : Int) else 0) + (if xq_c then (qR1_ext : Int) else 0) +
            (if !k.xp && (k.cp || xp_c) then 1 else 0) +
            (if !k.xq && (k.cq || xp_c || (adj_L && xu_5)) then 1 else 0) +
            (if has_sL && (k.cs || (s_adj && xu_5)) then 1 else 0) +
            (if !xu_5 && ((xp_c || (adj_L && k.xq)) || (adj_R && xq_c)) then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (Eu5 ∪ (EqC ∪ (SpM ∪ (SqM ∪ (SsM ∪ Su5)))))
          have c2 := Finset.card_union_le Eu5 (EqC ∪ (SpM ∪ (SqM ∪ (SsM ∪ Su5))))
          have c3 := Finset.card_union_le EqC (SpM ∪ (SqM ∪ (SsM ∪ Su5)))
          have c4 := Finset.card_union_le SpM (SqM ∪ (SsM ∪ Su5))
          have c5 := Finset.card_union_le SqM (SsM ∪ Su5)
          have c6 := Finset.card_union_le SsM Su5
          have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (Eu5.card : Int) + (EqC.card : Int) +
              (SpM.card : Int) + (SqM.card : Int) + (SsM.card : Int) + (Su5.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + Eu5.card + EqC.card + SpM.card + SqM.card + SsM.card + Su5.card)
          linarith
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
          by cases k.ne <;> cases xp_c <;> cases xu_5 <;> cases xq_c <;> simp,
          hT'_xp, hT'_xq, fun _ h => (by cases h),
          hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), ?_⟩
        simp only [Open6Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        have h1 : (if xq_c then W_S + (qR1_ext : Int) * W_N else 0) =
            W_S * (if xq_c then (1 : Int) else 0) + W_N * (if xq_c then (qR1_ext : Int) else 0) := by
          cases xq_c <;> simp [mul_comm]
        rw [h1,
            bool_if_mul (!k.xp && (k.cp || xp_c)) W_N,
            bool_if_mul (!k.xq && (k.cq || xp_c || (adj_L && xu_5))) W_N,
            bool_if_mul (has_sL && (k.cs || (s_adj && xu_5))) W_N,
            bool_if_mul (!xu_5 && ((xp_c || (adj_L && k.xq)) || (adj_R && xq_c))) W_N]
        linarith
  have houter : ∀ (xs : DP6) (acc : DP10), SoundDP6 F xs → SoundDP10 S.nextFrontier acc →
      SoundDP10 S.nextFrontier (xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
          | none => a
          | some (k10, sc) => DP10.insertMax k10 sc a) acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        (hinner kv mid5Choices acc (hxs kv (List.mem_cons_self ..)) hacc)
  exact houter d [] hd (fun _ h => by cases h)

/-! ## Section 3: `MidNtState`, `DPMidNt`, `MidNtFrontier`, and `bridgeMidNtStepA` -/

/-- 5-bit intermediate frontier state `(xp_a, xw_a, cov_pa, cov_wa, ne)` inside a `midnt` corner. -/
structure MidNtState where
  xpA : Bool
  xwA : Bool
  cpA : Bool
  cwA : Bool
  ne : Bool
  deriving DecidableEq, Repr

/-- Sparse 5-bit DP table inside a `midnt` corner. -/
abbrev DPMidNt := List (MidNtState × Int)

namespace DPMidNt

def insertMax (k : MidNtState) (v : Int) : DPMidNt → DPMidNt
  | [] => if v ≤ NEG then [] else [(k, v)]
  | (k0, v0) :: rest =>
    if k == k0 then (k0, max v v0) :: rest
    else (k0, v0) :: insertMax k v rest

end DPMidNt

/-- Geometric frontier halfway through a `midnt` corner at `(p_a, w_a)`. -/
structure MidNtFrontier (M : MinimalCounterexample19_72) where
  proc : Finset Plane
  hproc_sub : proc ⊆ M.X
  charged : Finset Plane
  hcharged_sub : charged ⊆ M.X
  pA : Plane
  wA : Plane
  hpA_mem : pA ∈ proc
  hwA_mem : wA ∈ proc
  hpA_not_ch : pA ∉ charged
  hwA_not_ch : wA ∉ charged
  hpw_ne : pA ≠ wA

noncomputable def MidNtFrontier.penScorePre {M : MinimalCounterexample19_72} (F : MidNtFrontier M)
    (T pre : Finset Plane) : Int :=
  W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int)

def MidNtFrontier.Realizes {M : MinimalCounterexample19_72} (F : MidNtFrontier M)
    (k : MidNtState) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (k.ne = true → T.Nonempty) ∧
    ((k.xpA || k.xwA) = true → k.ne = true) ∧
    (F.pA ∈ T ↔ k.xpA = true) ∧
    (F.wA ∈ T ↔ k.xwA = true) ∧
    (F.pA ∈ openNbPlane M.X T → k.cpA = true ∨ F.pA ∈ pre) ∧
    (F.wA ∈ openNbPlane M.X T → k.cwA = true ∨ F.wA ∈ pre) ∧
    val ≤ F.penScorePre T pre

def SoundDPMidNt {M : MinimalCounterexample19_72} (F : MidNtFrontier M) (dp : DPMidNt) : Prop :=
  ∀ p ∈ dp, NEG < p.2 → F.Realizes p.1 p.2

theorem SoundDPMidNt.insertMax {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {dp : DPMidNt} {k : MidNtState} {v : Int}
    (hdp : SoundDPMidNt F dp) (hv : NEG < v → F.Realizes k v) :
    SoundDPMidNt F (DPMidNt.insertMax k v dp) := by
  induction dp with
  | nil =>
    intro p hp hgt
    dsimp only [DPMidNt.insertMax] at hp
    by_cases hle : v ≤ NEG
    · simp [hle] at hp
    · simp only [hle, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hv hgt
  | cons hd tl ih =>
    intro p hp hgt
    dsimp only [DPMidNt.insertMax] at hp
    have hhd : NEG < hd.2 → F.Realizes hd.1 hd.2 := fun h => hdp hd (List.mem_cons_self ..) h
    have htl : SoundDPMidNt F tl := fun q hq => hdp q (List.mem_cons_of_mem _ hq)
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

/-- The `3` valid `(xp_a, xw_a)` choices for Phase A of `bridge_midnt_corner5_v9`. -/
def midNtStepAChoices : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true)]

/-- Single-entry transition of Phase A of `bridge_midnt_corner5_v9` (`DP6 → DPMidNt`). -/
def bridgeMidNtStepAEntry (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat)
    (k : Open6State) (sc0 : Int) (ch : Bool × Bool) : Option (MidNtState × Int) :=
  let xp_a := ch.1; let xw_a := ch.2
  if sc0 ≤ NEG || (xp_a && (k.xp || k.xq)) || (xw_a && aqL && k.xq) || (xp_a && xw_a) then none
  else
    let q_ch : Bool :=
      if L4_is_zero then (k.cq || k.xp || xp_a || (aqL && xw_a))
      else (!k.xq && (k.cq || xp_a || (aqL && xw_a)))
    let sc : Int :=
      sc0 +
      W_S * ((if xp_a then (1 : Int) else 0) + (if xw_a then 1 else 0)) +
      W_N * (if xw_a then (ext_wa : Int) else 0) +
      (if !k.xp && (k.cp || xp_a) then W_N else 0) +
      (if q_ch then W_N else 0) +
      (if has_sL && (k.cs || (sa && xw_a)) then W_N else 0)
    let cov_pa : Bool := k.xp || k.xq || xw_a
    let cov_wa : Bool := xp_a || (aqL && k.xq)
    let k5 : MidNtState :=
      { xpA := xp_a
        xwA := xw_a
        cpA := if xp_a then false else cov_pa
        cwA := if xw_a then false else cov_wa
        ne := k.ne || xp_a || xw_a }
    some (k5, sc)

/-- Pure-kernel mirror of Phase A of `bridge_midnt_corner5_v9` (`DP6 → DPMidNt`). -/
def bridgeMidNtStepA (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat) (d : DP6) : DPMidNt :=
  d.foldl (fun acc kv =>
    midNtStepAChoices.foldl (fun a ch =>
      match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
      | none => a
      | some (k5, sc) => DPMidNt.insertMax k5 sc a) acc) []

/-- Geometric Phase-A step of a `midnt` corner across `(p_a, w_a)` (handles both `L4 = 0` and `L4 ≥ 1`). -/
structure MidNtStepA {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (has_sL aqL sa : Bool) (ext_wa : Nat) where
  hsL_eq : F.sM.isSome = has_sL
  pA : Plane
  wA : Plane
  hpA_X : pA ∈ M.X
  hwA_X : wA ∈ M.X
  hpA_fresh : pA ∉ F.proc ∧ pA ∉ F.charged ∧ pA ≠ wA ∧
    (∀ q, F.qM = some q → q ≠ pA) ∧ (∀ u, F.sM = some u → u ≠ pA)
  hwA_fresh : wA ∉ F.proc ∧ wA ∉ F.charged ∧
    (∀ q, F.qM = some q → q ≠ wA) ∧ (∀ u, F.sM = some u → u ≠ wA)
  hpA_only_pq : ∀ x ∈ F.proc, dist x pA = 1 → x = F.pM ∨ F.qM = some x
  hpA_ext : unitNbs M.X pA ∩ F.charged = ∅
  hpA_no_sM : ∀ u, F.sM = some u → dist pA u ≠ 1
  hwA_only_proc : ∀ x ∈ F.proc, dist x wA = 1 → aqL = true ∧ F.qM = some x
  hwA_qM : ∀ q, F.qM = some q → dist wA q = 1 → aqL = true
  hwA_ext : (unitNbs M.X wA ∩ F.charged).card ≤ ext_wa
  hwA_sM : ∀ u, F.sM = some u → dist wA u = 1 → sa = true

/-- Target `MidNtFrontier` after Phase A across `(p_a, w_a)`. -/
noncomputable def MidNtStepA.nextFrontier {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {has_sL aqL sa : Bool} {ext_wa : Nat}
    (S : MidNtStepA F has_sL aqL sa ext_wa) : MidNtFrontier M :=
  { proc := insert S.pA (insert S.wA F.proc)
    hproc_sub := Finset.insert_subset S.hpA_X (Finset.insert_subset S.hwA_X F.hproc_sub)
    charged := insert F.pM (insOpt F.qM (insOpt F.sM F.charged))
    hcharged_sub := Finset.insert_subset (F.hproc_sub F.hpM_mem)
      (insOpt_subset (insOpt_subset F.hcharged_sub (fun u hu => (F.hsM_spec u hu).1))
        (fun q hq => (F.hqM_spec q hq).1))
    pA := S.pA
    wA := S.wA
    hpA_mem := Finset.mem_insert_self _ _
    hwA_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    hpA_not_ch := by
      rw [Finset.mem_insert]; push Not
      exact ⟨fun h => S.hpA_fresh.1 (h ▸ F.hpM_mem),
        notMem_insOpt (notMem_insOpt S.hpA_fresh.2.1 S.hpA_fresh.2.2.2.2) S.hpA_fresh.2.2.2.1⟩
    hwA_not_ch := by
      rw [Finset.mem_insert]; push Not
      exact ⟨fun h => S.hwA_fresh.1 (h ▸ F.hpM_mem),
        notMem_insOpt (notMem_insOpt S.hwA_fresh.2.1 S.hwA_fresh.2.2.2) S.hwA_fresh.2.2.1⟩
    hpw_ne := S.hpA_fresh.2.2.1 }

/-- Full geometric soundness of `bridgeMidNtStepA` (`bridge_midnt_corner5_v9`, Phase A). -/
theorem SoundDPMidNt.stepA {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {has_sL aqL sa : Bool} {ext_wa : Nat} {d : DP6}
    (S : MidNtStepA F has_sL aqL sa ext_wa)
    (hd : SoundDP6 F d) :
    SoundDPMidNt S.nextFrontier
      (DPCorner.bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa d) := by
  classical
  have hinner : ∀ (kv : Open6State × Int) (chs : List (Bool × Bool)) (acc : DPMidNt),
      (NEG < kv.2 → F.Realizes kv.1 kv.2) → SoundDPMidNt S.nextFrontier acc →
      SoundDPMidNt S.nextFrontier (chs.foldl (fun a ch =>
        match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
        | none => a
        | some (k5, sc) => DPMidNt.insertMax k5 sc a) acc) := by
    intro kv chs
    induction chs with
    | nil => intro acc _ hacc; exact hacc
    | cons ch tl ih =>
      intro acc hkv hacc
      simp only [List.foldl_cons]
      apply ih _ hkv
      rcases kv with ⟨k, sc0⟩
      dsimp only at hkv
      rcases ch with ⟨xp_a, xw_a⟩
      cases hstep : bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa k sc0 (xp_a, xw_a) with
      | none => exact hacc
      | some p =>
        rcases p with ⟨k5, sc⟩
        apply SoundDPMidNt.insertMax hacc
        intro _
        dsimp only [bridgeMidNtStepAEntry] at hstep
        have hguard : (((sc0 ≤ NEG || (xp_a && (k.xp || k.xq))) || (xw_a && aqL && k.xq)) || (xp_a && xw_a)) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hstep
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hk_eq, hsc_eq⟩
        subst hk_eq; subst hsc_eq
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
        obtain ⟨⟨⟨hv_not_le, hno_pa_pq⟩, hno_wa_q⟩, hno_pa_wa⟩ := hguard
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hxq_f, hxq_t, hcq_all, hcs, hsc⟩ := hkv (lt_of_not_ge hv_not_le)
        have hq_in_T_imp : ∀ q, F.qM = some q → q ∈ T → k.xq = true := by
          intro q hq hqT
          cases hL : L4_is_zero with
          | false => exact (hxq_f hL q hq).mp hqT
          | true =>
            have hnot := (F.hqM_spec q hq).2.2.2
            simp only [hL, ↓reduceIte] at hnot
            exact absurd (hsub hqT) hnot
        let Ap : Finset Plane := if xp_a then {S.pA} else ∅
        let Aw : Finset Plane := if xw_a then {S.wA} else ∅
        let T' : Finset Plane := T ∪ (Ap ∪ Aw)
        let pre' : Finset Plane := pre \ T'
        have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
        have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
          intro v hv; rw [Finset.mem_sdiff] at hv
          obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre hv.1)
          exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
        have hmem_T' : ∀ x, x ∈ T' ↔ x ∈ T ∨ (xp_a = true ∧ x = S.pA) ∨ (xw_a = true ∧ x = S.wA) := by
          intro x; simp only [T', Ap, Aw, Finset.mem_union]
          constructor
          · rintro (h | h | h)
            · exact Or.inl h
            · cases hp : xp_a <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
            · cases hw : xw_a <;> simp [hw] at h; exact Or.inr (Or.inr ⟨rfl, h⟩)
          · rintro (h | ⟨hp, rfl⟩ | ⟨hw, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl (by simp [hp]))
            · exact Or.inr (Or.inr (by simp [hw]))
        have hT'_sub : T' ⊆ S.nextFrontier.proc := by
          intro x hx
          change x ∈ insert S.pA (insert S.wA F.proc)
          rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ <;>
            rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩
          · exact hind hxT hyT hxy hd1
          · rcases S.hpA_only_pq x (hsub hxT) hd1 with rfl | hqx
            · have h1 := hxp.mp hxT; simp [hy1, h1] at hno_pa_pq
            · have h1 := hq_in_T_imp x hqx hxT; simp [hy1, h1] at hno_pa_pq
          · obtain ⟨haL, hqx⟩ := S.hwA_only_proc x (hsub hxT) hd1
            have h1 := hq_in_T_imp x hqx hxT; simp [hy2, haL, h1] at hno_wa_q
          · rw [dist_comm] at hd1
            rcases S.hpA_only_pq y (hsub hyT) hd1 with rfl | hqy
            · have h1 := hxp.mp hyT; simp [hx1, h1] at hno_pa_pq
            · have h1 := hq_in_T_imp y hqy hyT; simp [hx1, h1] at hno_pa_pq
          · exact hxy rfl
          · simp [hx1, hy2] at hno_pa_wa
          · rw [dist_comm] at hd1
            obtain ⟨haL, hqy⟩ := S.hwA_only_proc y (hsub hyT) hd1
            have h1 := hq_in_T_imp y hqy hyT; simp [hx2, haL, h1] at hno_wa_q
          · simp [hy1, hx2] at hno_pa_wa
          · exact hxy rfl
        have hT'_ne : (k.ne || xp_a || xw_a) = true → T'.Nonempty := by
          intro h
          by_cases h1 : k.ne = true
          · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
          · by_cases h2 : xp_a = true
            · exact ⟨S.pA, (hmem_T' S.pA).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
            · have h3 : xw_a = true := by cases h1' : k.ne <;> cases h2' : xp_a <;> cases h3' : xw_a <;> simp_all
              exact ⟨S.wA, (hmem_T' S.wA).mpr (Or.inr (Or.inr ⟨h3, rfl⟩))⟩
        have hT'_xpA : S.pA ∈ T' ↔ xp_a = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩)
            · exact absurd (hsub hT) S.hpA_fresh.1
            · exact h
            · exact absurd hne' S.hpA_fresh.2.2.1
          · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
        have hT'_xwA : S.wA ∈ T' ↔ xw_a = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨_, hne'⟩ | ⟨h, _⟩)
            · exact absurd (hsub hT) S.hwA_fresh.1
            · exact absurd hne'.symm S.hpA_fresh.2.2.1
            · exact h
          · intro h; exact Or.inr (Or.inr ⟨h, rfl⟩)
        have hT'_cpA : S.pA ∈ openNbPlane M.X T' → (if xp_a then false else (k.xp || k.xq || xw_a)) = true ∨ S.pA ∈ pre' := by
          intro hnb; left
          obtain ⟨_, hp_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          have hpf : xp_a = false := by
            cases h : xp_a with | false => rfl | true => exact absurd (hT'_xpA.mpr h) hp_not_T'
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, _⟩ | ⟨hw, rfl⟩
          · rcases S.hpA_only_pq x (hsub hxT) hd1 with rfl | hqx
            · have h1 := hxp.mp hxT; simp [h1]
            · have h1 := hq_in_T_imp x hqx hxT; simp [h1]
          · simp [hpf] at hp
          · simp [hw]
        have hT'_cwA : S.wA ∈ openNbPlane M.X T' → (if xw_a then false else (xp_a || (aqL && k.xq))) = true ∨ S.wA ∈ pre' := by
          intro hnb; left
          obtain ⟨_, hw_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          have hwf : xw_a = false := by
            cases h : xw_a with | false => rfl | true => exact absurd (hT'_xwA.mpr h) hw_not_T'
          simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, _⟩
          · obtain ⟨haL, hqx⟩ := S.hwA_only_proc x (hsub hxT) hd1
            have h1 := hq_in_T_imp x hqx hxT; simp [haL, h1]
          · simp [hp]
          · simp [hwf] at hw
        have hdisj_TA : Disjoint T (Ap ∪ Aw) := by
          rw [Finset.disjoint_left]; intro x hxT hxA
          simp only [Ap, Aw, Finset.mem_union] at hxA
          rcases hxA with h | h
          · cases hp : xp_a <;> simp [hp] at h; exact S.hpA_fresh.1 (h ▸ hsub hxT)
          · cases hw : xw_a <;> simp [hw] at h; exact S.hwA_fresh.1 (h ▸ hsub hxT)
        have hdisj_pw : Disjoint Ap Aw := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hp : xp_a <;> simp [Ap, hp] at h1
          cases hw : xw_a <;> simp [Aw, hw] at h2
          exact S.hpA_fresh.2.2.1 (h1.symm.trans h2)
        have hT'_card : (T'.card : Int) = (T.card : Int) + ((if xp_a then (1 : Int) else 0) + (if xw_a then 1 else 0)) := by
          have c1 := Finset.card_union_of_disjoint hdisj_TA
          have c2 := Finset.card_union_of_disjoint hdisj_pw
          have hAp : (Ap.card : Int) = if xp_a then 1 else 0 := by cases xp_a <;> simp [Ap]
          have hAw : (Aw.card : Int) = if xw_a then 1 else 0 := by cases xw_a <;> simp [Aw]
          have hc : T'.card = T.card + Ap.card + Aw.card := by dsimp only [T']; rw [c1, c2]; omega
          have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aw.card : Int) := by exact_mod_cast hc
          linarith
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let EwA : Finset Plane := if xw_a then unitNbs M.X S.wA ∩ F.charged else ∅
        let SpM : Finset Plane := if F.pM ∈ openNbPlane M.X T' ∧ F.pM ∉ pre' then {F.pM} else ∅
        let SqM : Finset Plane := F.qM.elim ∅ (fun q => if q ∈ openNbPlane M.X T' ∧ q ∉ pre' then {q} else ∅)
        let SsM : Finset Plane := F.sM.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hEwA_le : (EwA.card : Int) ≤ if xw_a then (ext_wa : Int) else 0 := by
          cases hw : xw_a <;> simp [EwA, hw]; exact_mod_cast S.hwA_ext
        have hSpM_le : (SpM.card : Int) ≤ if !k.xp && (k.cp || xp_a) then 1 else 0 := by
          by_cases hnb : F.pM ∈ openNbPlane M.X T' ∧ F.pM ∉ pre'
          · have hEq : SpM = {F.pM} := by simp [SpM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
            have hp_not_pre : F.pM ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, hp_not_T'⟩)
            have hxp_f : k.xp = false := by
              cases h : k.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.pM ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
              have h1 : k.cp = true := (hcp hnbT).resolve_right hp_not_pre
              simp [hxp_f, h1]
            · simp [hxp_f, hp]
            · rw [dist_comm] at hdxp
              have hqm := (S.hwA_only_proc F.pM F.hpM_mem hdxp).2
              exact absurd rfl (F.hqM_spec F.pM hqm).2.2.1
          · have hEq : SpM = ∅ := by simp [SpM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSqM_le : (SqM.card : Int) ≤
            if (if L4_is_zero then (k.cq || k.xp || xp_a || (aqL && xw_a))
                else (!k.xq && (k.cq || xp_a || (aqL && xw_a)))) then 1 else 0 := by
          cases hq : F.qM with
          | none => simp only [SqM, hq, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some q =>
            by_cases hnb : q ∈ openNbPlane M.X T' ∧ q ∉ pre'
            · have hEq : SqM = {q} := by simp [SqM, hq, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
              have hq_not_pre : q ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, hq_not_T'⟩)
              have hxq_f0 : L4_is_zero = false → k.xq = false := by
                intro hL
                cases h : k.xq with
                | false => rfl
                | true => exact absurd (hT_sub_T' ((hxq_f hL q hq).mpr h)) hq_not_T'
              rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, rfl⟩
              · have hnbT : q ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
                have h1 := (hcq_all q hq hnbT).resolve_right hq_not_pre
                cases hL : L4_is_zero with
                | true => simp [hL] at h1 ⊢; rcases h1 with h1 | h1 <;> simp [h1]
                | false =>
                  have hqf := hxq_f0 hL
                  simp [hL] at h1; simp [hqf, h1]
              · cases hL : L4_is_zero with
                | true => simp [hp]
                | false => simp [hxq_f0 hL, hp]
              · have haL := S.hwA_qM q hq hdxq
                cases hL : L4_is_zero with
                | true => simp [haL, hw]
                | false => simp [hxq_f0 hL, haL, hw]
            · have hEq : SqM = ∅ := by simp [SqM, hq, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSsM_le : (SsM.card : Int) ≤ if has_sL && (k.cs || (sa && xw_a)) then 1 else 0 := by
          cases hs : F.sM with
          | none => simp only [SsM, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hsL : has_sL = true := by rw [← S.hsL_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SsM = {u} := by simp [SsM, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, hu_not_T'⟩)
              rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩
              · have hnbT : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
                have h1 : k.cs = true := (hcs u hs hnbT).resolve_right hu_not_pre
                simp [hsL, h1]
              · exact absurd hdxu (S.hpA_no_sM u hs)
              · have hsa := S.hwA_sM u hs hdxu; simp [hsL, hsa, hw]
            · have hEq : SsM = ∅ := by simp [SsM, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (EwA ∪ (SpM ∪ (SqM ∪ SsM))) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union] at hv
          obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
          · by_cases hvp : v ∈ pre'
            · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvp).1
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
            · change v ∈ insert F.pM (insOpt F.qM (insOpt F.sM F.charged)) at hvCh
              rcases Finset.mem_insert.mp hvCh with rfl | hv1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SpM, hvNb, hvp])))
              · rcases mem_insOpt.mp hv1 with hq | hv2
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ (by simp [SqM, hq, hvNb, hvp]))))
                · rcases mem_insOpt.mp hv2 with hs | hvOld
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (by simp [SsM, hs, hvNb, hvp]))))
                  · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                        ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
                    · have hm : v ∈ unitNbs M.X S.pA ∩ F.charged := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvOld⟩
                      rw [S.hpA_ext] at hm; cases hm
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                        simp only [EwA, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                        exact ⟨⟨hvX, hdxv⟩, hvOld⟩))
          · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvPre').1
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
        have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
            (C0.card : Int) + (if xw_a then (ext_wa : Int) else 0) +
            (if !k.xp && (k.cp || xp_a) then 1 else 0) +
            (if (if L4_is_zero then (k.cq || k.xp || xp_a || (aqL && xw_a))
                 else (!k.xq && (k.cq || xp_a || (aqL && xw_a)))) then 1 else 0) +
            (if has_sL && (k.cs || (sa && xw_a)) then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (EwA ∪ (SpM ∪ (SqM ∪ SsM)))
          have c2 := Finset.card_union_le EwA (SpM ∪ (SqM ∪ SsM))
          have c3 := Finset.card_union_le SpM (SqM ∪ SsM)
          have c4 := Finset.card_union_le SqM SsM
          have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (EwA.card : Int) + (SpM.card : Int) + (SqM.card : Int) + (SsM.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + EwA.card + SpM.card + SqM.card + SsM.card)
          linarith
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
          by cases k.ne <;> cases xp_a <;> cases xw_a <;> simp,
          hT'_xpA, hT'_xwA, hT'_cpA, hT'_cwA, ?_⟩
        simp only [Open6Frontier.penScorePre, MidNtFrontier.penScorePre] at hsc ⊢
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        rw [bool_if_mul (!k.xp && (k.cp || xp_a)) W_N,
            bool_if_mul (if L4_is_zero then (k.cq || k.xp || xp_a || (aqL && xw_a))
                         else (!k.xq && (k.cq || xp_a || (aqL && xw_a)))) W_N,
            bool_if_mul (has_sL && (k.cs || (sa && xw_a))) W_N]
        linarith
  have houter : ∀ (xs : DP6) (acc : DPMidNt), SoundDP6 F xs → SoundDPMidNt S.nextFrontier acc →
      SoundDPMidNt S.nextFrontier (xs.foldl (fun acc kv =>
        midNtStepAChoices.foldl (fun a ch =>
          match bridgeMidNtStepAEntry L4_is_zero has_sL aqL sa ext_wa kv.1 kv.2 ch with
          | none => a
          | some (k5, sc) => DPMidNt.insertMax k5 sc a) acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        (hinner kv midNtStepAChoices acc (hxs kv (List.mem_cons_self ..)) hacc)
  exact houter d [] hd (fun _ h => by cases h)

/-! ## Section 4: `bridgeMidNtToRun` (`R4 ≥ 1`) & `bridgeMidNtToR0` (`R4 = 0`) -/

/-- Single-entry transition of `bridge_midnt_corner5_v9` Phase B (`R4 ≥ 1`: `DPMidNt → DP10`). -/
def bridgeMidNtToRunEntry (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat)
    (k : MidNtState) (sc0 : Int) (ch : Bool × Bool × Bool) : Option (State10 × Int) :=
  let xp_b := ch.1; let xw_b := ch.2.1; let xq_b := ch.2.2
  if sc0 ≤ NEG || (xp_b && k.xpA) || (xw_b && aw && k.xwA) ||
     (xp_b && xw_b) || (xq_b && (xp_b || (aqR && xw_b))) then none
  else
    let sc_b : Int :=
      sc0 +
      W_S * ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) +
      W_N * (if xw_b then (ext_wb : Int) else 0) +
      (if !k.xpA && (k.cpA || xp_b) then W_N else 0) +
      (if !k.xwA && (k.cwA || (aw && xw_b)) then W_N else 0)
    let cov_pb : Bool := k.xpA || xw_b
    let cov_wb : Bool := xp_b || (aw && k.xwA)
    let sc : Int :=
      sc_b +
      (if xq_b then W_S + (qR1_ext : Int) * W_N else 0) +
      (if !xw_b && (cov_wb || (aqR && xq_b)) then W_N else 0)
    let k10 : State10 :=
      { xp := xp_b
        xq := xq_b
        xt := false
        cp := cov_pb || xq_b
        cq := xp_b || (aqR && xw_b)
        ct := false
        cs := false
        cr := has_rR && (xq_b || (ra && xw_b))
        crPre := false
        ne := k.ne || xp_b || xw_b || xq_b }
    some (k10, sc)

/-- Pure-kernel mirror of `bridge_midnt_corner5_v9` Phase B (`R4 ≥ 1`, `DPMidNt → DP10`). -/
def bridgeMidNtToRun (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat) (d : DPMidNt) : DP10 :=
  d.foldl (fun acc kv =>
    mid5Choices.foldl (fun a ch =>
      match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
      | none => a
      | some (k10, sc) => DP10.insertMax k10 sc a) acc) []

/-- Geometric Phase-B (`R4 ≥ 1`) step from `MidNtFrontier` across `(p_b, w_b, q_b)` into `RunFrontier`. -/
structure MidNtToRunStep {M : MinimalCounterexample19_72} (F : MidNtFrontier M)
    (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat) where
  pB : Plane
  wB : Plane
  qB : Plane
  r1 : Option Plane
  hpB_X : pB ∈ M.X
  hwB_X : wB ∈ M.X
  hqB_X : qB ∈ M.X
  hr1_eq : r1.isSome = has_rR
  hpB_fresh : pB ∉ F.proc ∧ pB ∉ F.charged ∧ pB ≠ wB ∧ pB ≠ qB
  hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged ∧ wB ≠ qB
  hqB_fresh : qB ∉ F.proc ∧ qB ∉ F.charged
  hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pA
  hpB_ext : unitNbs M.X pB ∩ (F.charged \ insOpt r1 ∅) = ∅
  hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA
  hwB_ext : (unitNbs M.X wB ∩ (F.charged \ insOpt r1 ∅)).card ≤ ext_wb
  hqB_no_proc : ∀ x ∈ F.proc, dist x qB ≠ 1
  hqB_ext : (unitNbs M.X qB ∩ (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext
  hwB_qB : dist wB qB = 1 → aqR = true
  hr1_spec : ∀ r, r1 = some r →
    r ∈ M.X ∧ r ∉ insert pB (insert qB (insert wB F.proc)) ∧
    (∀ x ∈ insert pB (insert qB F.proc), dist x r = 1 → x = qB ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
    (dist wB r = 1 → ra = true)

noncomputable def MidNtToRunStep.nextFrontier {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext) : RunFrontier M :=
  { proc := insert S.pB (insert S.qB (insert S.wB F.proc))
    hproc_sub := Finset.insert_subset S.hpB_X (Finset.insert_subset S.hqB_X (Finset.insert_subset S.hwB_X F.hproc_sub))
    charged := insert S.wB (insert F.pA (insert F.wA F.charged)) \ insOpt S.r1 ∅
    hcharged_sub := Finset.sdiff_subset.trans (Finset.insert_subset S.hwB_X
      (Finset.insert_subset (F.hproc_sub F.hpA_mem) (Finset.insert_subset (F.hproc_sub F.hwA_mem) F.hcharged_sub)))
    pPrev := S.pB
    qPrev := S.qB
    hp_mem := Finset.mem_insert_self _ _
    hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    hp_not_ch := by
      intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hpB_fresh.2.2.1 h
      · exact S.hpB_fresh.1 (h ▸ F.hpA_mem)
      · exact S.hpB_fresh.1 (h ▸ F.hwA_mem)
      · exact S.hpB_fresh.2.1 h
    hq_not_ch := by
      intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hwB_fresh.2.2.symm h
      · exact S.hqB_fresh.1 (h ▸ F.hpA_mem)
      · exact S.hqB_fresh.1 (h ▸ F.hwA_mem)
      · exact S.hqB_fresh.2 h
    hpq_ne := S.hpB_fresh.2.2.2
    tPrev := none
    ht_mem := fun _ h => by cases h
    sPrev := none
    rCur := S.r1
    rNext := none
    hs_sub := fun _ h => by cases h
    hr_sub := fun r hr => ⟨(S.hr1_spec r hr).1, (S.hr1_spec r hr).2.1,
      fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hr])⟩
    hrn_sub := fun _ h => by cases h }

/-- Full geometric soundness of `bridgeMidNtToRun` (`bridge_midnt_corner5_v9`, `R4 ≥ 1`). -/
theorem SoundDP10.bridgeMidNtToRun {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat} {d : DPMidNt}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext)
    (hd : SoundDPMidNt F d) :
    SoundDP10 S.nextFrontier
      (DPCorner.bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d) := by
  classical
  have hinner : ∀ (kv : MidNtState × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10),
      (NEG < kv.2 → F.Realizes kv.1 kv.2) → SoundDP10 S.nextFrontier acc →
      SoundDP10 S.nextFrontier (chs.foldl (fun a ch =>
        match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
        | none => a
        | some (k10, sc) => DP10.insertMax k10 sc a) acc) := by
    intro kv chs
    induction chs with
    | nil => intro acc _ hacc; exact hacc
    | cons ch tl ih =>
      intro acc hkv hacc
      simp only [List.foldl_cons]
      apply ih _ hkv
      rcases kv with ⟨k, sc0⟩
      dsimp only at hkv
      rcases ch with ⟨xp_b, xw_b, xq_b⟩
      cases hstep : bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext k sc0 (xp_b, xw_b, xq_b) with
      | none => exact hacc
      | some p =>
        rcases p with ⟨k10, sc⟩
        apply SoundDP10.insertMax hacc
        intro _
        dsimp only [bridgeMidNtToRunEntry] at hstep
        have hguard :
            ((((sc0 ≤ NEG || (xp_b && k.xpA)) || (xw_b && aw && k.xwA)) ||
              (xp_b && xw_b)) || (xq_b && (xp_b || (aqR && xw_b)))) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hstep
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hk_eq, hsc_eq⟩
        subst hk_eq; subst hsc_eq
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hguard
        obtain ⟨⟨⟨⟨hv_not_le, hno_pb_pa⟩, hno_wb_wa⟩, hno_pb_wb⟩, hno_qb⟩ := hguard
        obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxpA, hxwA, hcpA, hcwA, hsc⟩ := hkv (lt_of_not_ge hv_not_le)
        let Ap : Finset Plane := if xp_b then {S.pB} else ∅
        let Aw : Finset Plane := if xw_b then {S.wB} else ∅
        let Aq : Finset Plane := if xq_b then {S.qB} else ∅
        let T' : Finset Plane := T ∪ (Ap ∪ (Aw ∪ Aq))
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
        have hmem_T' : ∀ x, x ∈ T' ↔
            x ∈ T ∨ (xp_b = true ∧ x = S.pB) ∨ (xw_b = true ∧ x = S.wB) ∨ (xq_b = true ∧ x = S.qB) := by
          intro x; simp only [T', Ap, Aw, Aq, Finset.mem_union]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl h
            · cases hp : xp_b <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
            · cases hw : xw_b <;> simp [hw] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
            · cases hq : xq_b <;> simp [hq] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
          · rintro (h | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl (by simp [hp]))
            · exact Or.inr (Or.inr (Or.inl (by simp [hw])))
            · exact Or.inr (Or.inr (Or.inr (by simp [hq])))
        have hT'_sub : T' ⊆ S.nextFrontier.proc := by
          intro x hx
          change x ∈ insert S.pB (insert S.qB (insert S.wB F.proc))
          rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ | ⟨hx3, rfl⟩ <;>
            rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩ | ⟨hy3, rfl⟩
          · exact hind hxT hyT hxy hd1
          · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hd1) ▸ hxT); simp [hy1, h1] at hno_pb_pa
          · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hd1
            have h1 := hxwA.mp hxT; simp [hy2, haw, h1] at hno_wb_wa
          · exact S.hqB_no_proc x (hsub hxT) hd1
          · rw [dist_comm] at hd1
            have h1 := hxpA.mp ((S.hpB_only_pA y (hsub hyT) hd1) ▸ hyT); simp [hx1, h1] at hno_pb_pa
          · exact hxy rfl
          · simp [hx1, hy2] at hno_pb_wb
          · simp [hy3, hx1] at hno_qb
          · rw [dist_comm] at hd1
            obtain ⟨haw, rfl⟩ := S.hwB_only_wA y (hsub hyT) hd1
            have h1 := hxwA.mp hyT; simp [hx2, haw, h1] at hno_wb_wa
          · simp [hy1, hx2] at hno_pb_wb
          · exact hxy rfl
          · have haR := S.hwB_qB hd1; simp [hy3, haR, hx2] at hno_qb
          · rw [dist_comm] at hd1; exact S.hqB_no_proc y (hsub hyT) hd1
          · simp [hx3, hy1] at hno_qb
          · rw [dist_comm] at hd1; have haR := S.hwB_qB hd1; simp [hx3, haR, hy2] at hno_qb
          · exact hxy rfl
        have hT'_ne : (k.ne || xp_b || xw_b || xq_b) = true → T'.Nonempty := by
          intro h
          by_cases h1 : k.ne = true
          · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
          · by_cases h2 : xp_b = true
            · exact ⟨S.pB, (hmem_T' S.pB).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
            · by_cases h3 : xw_b = true
              · exact ⟨S.wB, (hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
              · have h4 : xq_b = true := by
                  cases h1' : k.ne <;> cases h2' : xp_b <;> cases h3' : xw_b <;> cases h4' : xq_b <;> simp_all
                exact ⟨S.qB, (hmem_T' S.qB).mpr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
        have hT'_xp : S.pB ∈ T' ↔ xp_b = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩ | ⟨_, hne'⟩)
            · exact absurd (hsub hT) S.hpB_fresh.1
            · exact h
            · exact absurd hne' S.hpB_fresh.2.2.1
            · exact absurd hne' S.hpB_fresh.2.2.2
          · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
        have hT'_xq : S.qB ∈ T' ↔ xq_b = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨h, _⟩)
            · exact absurd (hsub hT) S.hqB_fresh.1
            · exact absurd hne'.symm S.hpB_fresh.2.2.2
            · exact absurd hne'.symm S.hwB_fresh.2.2
            · exact h
          · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
        have hT'_cp : S.pB ∈ openNbPlane M.X T' → (k.xpA || xw_b || xq_b) = true ∨ S.pB ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩
          · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hd1) ▸ hxT); simp [h1]
          · simp at hd1
          · simp [hw]
          · simp [hq]
        have hT'_cq : S.qB ∈ openNbPlane M.X T' → (xp_b || (aqR && xw_b)) = true ∨ S.qB ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
          · exact absurd hd1 (S.hqB_no_proc x (hsub hxT))
          · simp [hp]
          · have haR := S.hwB_qB hd1; simp [haR, hw]
          · simp at hd1
        have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → (has_rR && (xq_b || (ra && xw_b))) = true ∨ r ∈ pre' := by
          intro r hr hnb
          have hRR : has_rR = true := by rw [← S.hr1_eq, hr]; rfl
          obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩
          · rcases (S.hr1_spec r hr).2.2.1 x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))) hd1 with rfl | ⟨_, hrCh⟩
            · exact absurd (hsub hxT) S.hqB_fresh.1
            · right
              have hrnbT : r ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
              have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, hrSfl⟩⟩), hr_not_T'⟩
          · rcases (S.hr1_spec r hr).2.2.1 S.pB (Finset.mem_insert_self _ _) hd1 with heq | ⟨hpP, _⟩
            · exact absurd heq S.hpB_fresh.2.2.2
            · exact absurd hpP S.hpB_fresh.1
          · left; have hra := (S.hr1_spec r hr).2.2.2 hd1; simp [hRR, hra, hw]
          · left; simp [hRR, hq]
        have hdisj_TA : Disjoint T (Ap ∪ (Aw ∪ Aq)) := by
          rw [Finset.disjoint_left]; intro x hxT hxA
          simp only [Ap, Aw, Aq, Finset.mem_union] at hxA
          rcases hxA with h | h | h
          · cases hp : xp_b <;> simp [hp] at h; exact S.hpB_fresh.1 (h ▸ hsub hxT)
          · cases hw : xw_b <;> simp [hw] at h; exact S.hwB_fresh.1 (h ▸ hsub hxT)
          · cases hq : xq_b <;> simp [hq] at h; exact S.hqB_fresh.1 (h ▸ hsub hxT)
        have hdisj_p : Disjoint Ap (Aw ∪ Aq) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hp : xp_b <;> simp [Ap, hp] at h1
          simp only [Aw, Aq, Finset.mem_union] at h2
          rcases h2 with h | h
          · cases hw : xw_b <;> simp [hw] at h; exact S.hpB_fresh.2.2.1 (h1.symm.trans h)
          · cases hq : xq_b <;> simp [hq] at h; exact S.hpB_fresh.2.2.2 (h1.symm.trans h)
        have hdisj_wq : Disjoint Aw Aq := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hw : xw_b <;> simp [Aw, hw] at h1
          cases hq : xq_b <;> simp [Aq, hq] at h2
          exact S.hwB_fresh.2.2 (h1.symm.trans h2)
        have hT'_card : (T'.card : Int) = (T.card : Int) +
            ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) + (if xq_b then 1 else 0) := by
          have c1 := Finset.card_union_of_disjoint hdisj_TA
          have c2 := Finset.card_union_of_disjoint hdisj_p
          have c3 := Finset.card_union_of_disjoint hdisj_wq
          have hAp : (Ap.card : Int) = if xp_b then 1 else 0 := by cases xp_b <;> simp [Ap]
          have hAw : (Aw.card : Int) = if xw_b then 1 else 0 := by cases xw_b <;> simp [Aw]
          have hAq : (Aq.card : Int) = if xq_b then 1 else 0 := by cases xq_b <;> simp [Aq]
          have hc : T'.card = T.card + Ap.card + Aw.card + Aq.card := by dsimp only [T']; rw [c1, c2, c3]; omega
          have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aw.card : Int) + (Aq.card : Int) := by exact_mod_cast hc
          linarith
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let EwB : Finset Plane := if xw_b then unitNbs M.X S.wB ∩ ch_sw else ∅
        let EqB : Finset Plane := if xq_b then unitNbs M.X S.qB ∩ ch_sw else ∅
        let SpA : Finset Plane := if F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre' then {F.pA} else ∅
        let SwA : Finset Plane := if F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre' then {F.wA} else ∅
        let SwB : Finset Plane := if S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre' then {S.wB} else ∅
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hEwB_le : (EwB.card : Int) ≤ if xw_b then (ext_wb : Int) else 0 := by
          cases hw : xw_b <;> simp [EwB, hw]; exact_mod_cast S.hwB_ext
        have hEqB_le : (EqB.card : Int) ≤ if xq_b then (qR1_ext : Int) else 0 := by
          cases hq : xq_b <;> simp [EqB, hq]; exact_mod_cast S.hqB_ext
        have hSpA_le : (SpA.card : Int) ≤ if !k.xpA && (k.cpA || xp_b) then 1 else 0 := by
          by_cases hnb : F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre'
          · have hEq : SpA = {F.pA} := by simp [SpA, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
            have hp_not_pre : F.pA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
            have hxp_f : k.xpA = false := by
              cases h : k.xpA with | false => rfl | true => exact absurd (hT_sub_T' (hxpA.mpr h)) hp_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.pA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
              have h1 : k.cpA = true := (hcpA hnbT).resolve_right hp_not_pre
              simp [hxp_f, h1]
            · simp [hxp_f, hp]
            · rw [dist_comm] at hdxp; exact absurd (S.hwB_only_wA F.pA F.hpA_mem hdxp).2 F.hpw_ne
            · rw [dist_comm] at hdxp; exact absurd hdxp (S.hqB_no_proc F.pA F.hpA_mem)
          · have hEq : SpA = ∅ := by simp [SpA, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSwA_le : (SwA.card : Int) ≤ if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0 := by
          by_cases hnb : F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre'
          · have hEq : SwA = {F.wA} := by simp [SwA, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hwX, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
            have hw_not_pre : F.wA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hw_not_T'⟩)
            have hxw_f : k.xwA = false := by
              cases h : k.xwA with | false => rfl | true => exact absurd (hT_sub_T' (hxwA.mpr h)) hw_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.wA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hwX, fun h => hw_not_T' (hT_sub_T' h), x, hxT, hdxw⟩
              have h1 : k.cwA = true := (hcwA hnbT).resolve_right hw_not_pre
              simp [hxw_f, h1]
            · rw [dist_comm] at hdxw; exact absurd (S.hpB_only_pA F.wA F.hwA_mem hdxw) F.hpw_ne.symm
            · rw [dist_comm] at hdxw; have haw := (S.hwB_only_wA F.wA F.hwA_mem hdxw).1; simp [hxw_f, haw, hw]
            · rw [dist_comm] at hdxw; exact absurd hdxw (S.hqB_no_proc F.wA F.hwA_mem)
          · have hEq : SwA = ∅ := by simp [SwA, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSwB_le : (SwB.card : Int) ≤ if !xw_b && ((xp_b || (aw && k.xwA)) || (aqR && xq_b)) then 1 else 0 := by
          by_cases hnb : S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre'
          · have hEq : SwB = {S.wB} := by simp [SwB, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨_, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
            have hwf : xw_b = false := by
              cases h : xw_b with
              | false => rfl
              | true => exact absurd ((hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))) hw_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, _⟩ | ⟨hq, rfl⟩
            · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hdxw
              have h1 := hxwA.mp hxT; simp [hwf, haw, h1]
            · simp [hwf, hp]
            · simp [hwf] at hw
            · rw [dist_comm] at hdxw; have haR := S.hwB_qB hdxw; simp [hwf, haR, hq]
          · have hEq : SwB = ∅ := by simp [SwB, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hpre_sw_in_C0 : ∀ v ∈ pre_sw, v ∈ C0 := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvP | hvS
          · exact Finset.mem_inter.mpr ⟨hpre hvP, Finset.mem_union_right _ hvP⟩
          · obtain ⟨hvNbT, hvCS⟩ := Finset.mem_inter.mp hvS
            exact Finset.mem_inter.mpr ⟨hvNbT, Finset.mem_union_left _ (Finset.mem_inter.mp hvCS).1⟩
        have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (EwB ∪ (EqB ∪ (SpA ∪ (SwA ∪ SwB)))) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union] at hv
          obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
          · by_cases hvp : v ∈ pre'
            · exact Finset.mem_union_left _ (hpre_sw_in_C0 v (Finset.mem_sdiff.mp hvp).1)
            · obtain ⟨hvCh1, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
              rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SwB, hvNb, hvp])))))
              · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ (by simp [SpA, hvNb, hvp]))))
                · rcases Finset.mem_insert.mp hv2 with rfl | hvOld
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SwA, hvNb, hvp])))))
                  · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                        ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
                    · have hm : v ∈ unitNbs M.X S.pB ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩
                      rw [S.hpB_ext] at hm; cases hm
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                        simp only [EwB, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                        exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by
                        simp only [EqB, hq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                        exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩)))
          · exact Finset.mem_union_left _ (hpre_sw_in_C0 v (Finset.mem_sdiff.mp hvPre').1)
        have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
            (C0.card : Int) + (if xw_b then (ext_wb : Int) else 0) + (if xq_b then (qR1_ext : Int) else 0) +
            (if !k.xpA && (k.cpA || xp_b) then 1 else 0) +
            (if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0) +
            (if !xw_b && ((xp_b || (aw && k.xwA)) || (aqR && xq_b)) then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (EwB ∪ (EqB ∪ (SpA ∪ (SwA ∪ SwB))))
          have c2 := Finset.card_union_le EwB (EqB ∪ (SpA ∪ (SwA ∪ SwB)))
          have c3 := Finset.card_union_le EqB (SpA ∪ (SwA ∪ SwB))
          have c4 := Finset.card_union_le SpA (SwA ∪ SwB)
          have c5 := Finset.card_union_le SwA SwB
          have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (EwB.card : Int) + (EqB.card : Int) +
              (SpA.card : Int) + (SwA.card : Int) + (SwB.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + EwB.card + EqB.card + SpA.card + SwA.card + SwB.card)
          linarith
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
          by cases k.ne <;> cases xp_b <;> cases xw_b <;> cases xq_b <;> simp,
          hT'_xp, hT'_xq, fun _ h => (by cases h),
          hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), ?_⟩
        simp only [MidNtFrontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        have h1 : (if xq_b then W_S + (qR1_ext : Int) * W_N else 0) =
            W_S * (if xq_b then (1 : Int) else 0) + W_N * (if xq_b then (qR1_ext : Int) else 0) := by
          cases xq_b <;> simp [mul_comm]
        rw [h1,
            bool_if_mul (!k.xpA && (k.cpA || xp_b)) W_N,
            bool_if_mul (!k.xwA && (k.cwA || (aw && xw_b))) W_N,
            bool_if_mul (!xw_b && ((xp_b || (aw && k.xwA)) || (aqR && xq_b))) W_N]
        linarith
  have houter : ∀ (xs : DPMidNt) (acc : DP10), SoundDPMidNt F xs → SoundDP10 S.nextFrontier acc →
      SoundDP10 S.nextFrontier (xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
          | none => a
          | some (k10, sc) => DP10.insertMax k10 sc a) acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        (hinner kv mid5Choices acc (hxs kv (List.mem_cons_self ..)) hacc)
  exact houter d [] hd (fun _ h => by cases h)

/-- Single-entry transition of `bridge_midnt_corner5_v9` Phase B (`R4 = 0`: `DPMidNt → DP13`). -/
def bridgeMidNtToR0Entry (aw aqR : Bool) (ext_wb : Nat) (k : MidNtState) (sc0 : Int)
    (ch : Bool × Bool × Bool) : State13 × Int :=
  let xp_b := ch.1; let xw_b := ch.2.1; let xp_D := ch.2.2
  if sc0 ≤ NEG || (xp_b && k.xpA) || (xw_b && aw && k.xwA) || (xp_b && xw_b) || (xp_b && xp_D) then
    (.empty, NEG)
  else
    let sc_b : Int :=
      sc0 +
      W_S * ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) +
      W_N * (if xw_b then (ext_wb : Int) else 0) +
      (if !k.xpA && (k.cpA || xp_b) then W_N else 0) +
      (if !k.xwA && (k.cwA || (aw && xw_b)) then W_N else 0) +
      (if !xw_b && (xp_b || (aw && k.xwA)) then W_N else 0)
    let sc : Int :=
      sc_b + (if xp_D then W_S else 0) +
      (if !xp_b && (k.xpA || xw_b || xp_D) then W_N else 0)
    let cov_qb : Bool := xp_b || xp_D || (aqR && xw_b)
    let new_ne : Bool := k.ne || xp_b || xw_b || xp_D
    let s' : State13 :=
      if !new_ne then .empty
      else if xp_D then .on cov_qb false
      else .off xp_b cov_qb false
    (s', sc)

/-- Pure-kernel mirror of `bridge_midnt_corner5_v9` Phase B (`R4 = 0`, `DPMidNt → DP13`). -/
def bridgeMidNtToR0 (aw aqR : Bool) (ext_wb : Nat) (d : DPMidNt) : DP13 :=
  DP13.ofFn fun s' =>
    (d.flatMap fun kv => mid5Choices.map fun ch => (kv, ch)).foldl (fun acc x =>
      let (t, sc) := bridgeMidNtToR0Entry aw aqR ext_wb x.1.1 x.1.2 x.2
      max acc (if t == s' then sc else NEG)) NEG

/-- Geometric Phase-B (`R4 = 0`) step from `MidNtFrontier` across `(p_b, w_b, p_D)` with apex `q_b`. -/
structure MidNtToR0Step {M : MinimalCounterexample19_72} (F : MidNtFrontier M) (aw aqR : Bool) (ext_wb : Nat) where
  pB : Plane
  wB : Plane
  pD : Plane
  qB : Plane
  hpB_X : pB ∈ M.X
  hwB_X : wB ∈ M.X
  hpD_X : pD ∈ M.X
  hqB_X : qB ∈ M.X
  hpB_fresh : pB ∉ F.proc ∧ pB ∉ F.charged ∧ pB ≠ wB ∧ pB ≠ pD ∧ pB ≠ qB
  hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged ∧ wB ≠ pD ∧ wB ≠ qB
  hpD_fresh : pD ∉ F.proc ∧ pD ∉ F.charged ∧ pD ≠ qB
  hqB_fresh : qB ∉ F.proc ∧ qB ∉ F.charged
  hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pA
  hpB_ext : unitNbs M.X pB ∩ F.charged = ∅
  hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA
  hwB_ext : (unitNbs M.X wB ∩ F.charged).card ≤ ext_wb
  hpD_no_proc : ∀ x ∈ F.proc, dist x pD ≠ 1
  hpD_no_wB : dist wB pD ≠ 1
  hpD_ext : unitNbs M.X pD ∩ F.charged = ∅
  hqB_no_proc : ∀ x ∈ F.proc, dist x qB ≠ 1
  hqB_wB : dist wB qB = 1 → aqR = true

noncomputable def MidNtToR0Step.nextFrontier {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {aw aqR : Bool} {ext_wb : Nat} (S : MidNtToR0Step F aw aqR ext_wb) : Frontier M :=
  { proc := insert S.pD (insert S.pB (insert S.wB F.proc))
    hproc_sub := Finset.insert_subset S.hpD_X (Finset.insert_subset S.hpB_X (Finset.insert_subset S.hwB_X F.hproc_sub))
    charged := insert S.pB (insert S.wB (insert F.pA (insert F.wA F.charged)))
    hcharged_sub := Finset.insert_subset S.hpB_X (Finset.insert_subset S.hwB_X
      (Finset.insert_subset (F.hproc_sub F.hpA_mem) (Finset.insert_subset (F.hproc_sub F.hwA_mem) F.hcharged_sub)))
    pCur := S.pD
    hp_mem := Finset.mem_insert_self _ _
    hp_not_ch := by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert]; push Not
      exact ⟨S.hpB_fresh.2.2.2.1.symm, S.hwB_fresh.2.2.1.symm,
        fun h => S.hpD_fresh.1 (h ▸ F.hpA_mem), fun h => S.hpD_fresh.1 (h ▸ F.hwA_mem), S.hpD_fresh.2.1⟩
    qCur := some S.qB
    sCur := none
    hq_sub := fun q hq => by
      cases hq
      refine ⟨S.hqB_X, ?_, ?_⟩
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert]; push Not
        exact ⟨S.hpD_fresh.2.2.symm, S.hpB_fresh.2.2.2.2.symm, S.hwB_fresh.2.2.2.symm, S.hqB_fresh.1⟩
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert]; push Not
        exact ⟨S.hpB_fresh.2.2.2.2.symm, S.hwB_fresh.2.2.2.symm,
          fun h => S.hqB_fresh.1 (h ▸ F.hpA_mem), fun h => S.hqB_fresh.1 (h ▸ F.hwA_mem), S.hqB_fresh.2⟩
    hs_sub := fun _ h => by cases h
    hqs_ne := fun _ _ _ h => by cases h }

/-- Full geometric soundness of `bridgeMidNtToR0` (`bridge_midnt_corner5_v9`, `R4 = 0`). -/
theorem SoundDP13.bridgeMidNtToR0 {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {aw aqR : Bool} {ext_wb : Nat} {d : DPMidNt}
    (S : MidNtToR0Step F aw aqR ext_wb) (hd : SoundDPMidNt F d) :
    SoundDP13 S.nextFrontier (DPCorner.bridgeMidNtToR0 aw aqR ext_wb d) := by
  classical
  intro s' hgt
  rw [DPCorner.bridgeMidNtToR0, DP13.get_ofFn] at hgt ⊢
  set pairs := d.flatMap (fun kv => mid5Choices.map fun ch => (kv, ch))
  set evalX : (MidNtState × Int) × (Bool × Bool × Bool) → Int := fun x =>
    let (t, sc) := bridgeMidNtToR0Entry aw aqR ext_wb x.1.1 x.1.2 x.2
    if t == s' then sc else NEG
  obtain ⟨⟨⟨k, sc0⟩, ⟨xp_b, xw_b, xp_D⟩⟩, hx_mem, hx_eq⟩ := exists_eq_foldl_max_of_gt pairs evalX NEG hgt
  rw [← hx_eq] at hgt ⊢
  dsimp only [evalX] at hgt ⊢
  have hkv : (k, sc0) ∈ d := by
    rw [List.mem_flatMap] at hx_mem
    obtain ⟨kv, hkv_m, hch_m⟩ := hx_mem
    rw [List.mem_map] at hch_m
    obtain ⟨_, _, heq⟩ := hch_m
    have := Prod.mk.inj heq |>.1
    exact this ▸ hkv_m
  set res := bridgeMidNtToR0Entry aw aqR ext_wb k sc0 (xp_b, xw_b, xp_D) with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : ((((sc0 ≤ NEG || (xp_b && k.xpA)) || (xw_b && aw && k.xwA)) || (xp_b && xw_b)) || (xp_b && xp_D)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, bridgeMidNtToR0Entry, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  have hres_eq :
      res =
        (let sc_b : Int :=
          sc0 +
          W_S * ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) +
          W_N * (if xw_b then (ext_wb : Int) else 0) +
          (if !k.xpA && (k.cpA || xp_b) then W_N else 0) +
          (if !k.xwA && (k.cwA || (aw && xw_b)) then W_N else 0) +
          (if !xw_b && (xp_b || (aw && k.xwA)) then W_N else 0)
         let sc : Int :=
          sc_b + (if xp_D then W_S else 0) + (if !xp_b && (k.xpA || xw_b || xp_D) then W_N else 0)
         let cov_qb : Bool := xp_b || xp_D || (aqR && xw_b)
         let new_ne : Bool := k.ne || xp_b || xw_b || xp_D
         let t' : State13 := if !new_ne then .empty else if xp_D then .on cov_qb false else .off xp_b cov_qb false
         (t', sc)) := by
    simp only [hres_def, bridgeMidNtToR0Entry, hguard, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hguard
  obtain ⟨⟨⟨⟨hv_not_le, hno_pb_pa⟩, hno_wb_wa⟩, hno_pb_wb⟩, hno_pb_pD⟩ := hguard
  obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxpA, hxwA, hcpA, hcwA, hsc⟩ := hd (k, sc0) hkv (lt_of_not_ge hv_not_le)
  dsimp only at hne hxpA hxwA hcpA hcwA hsc
  let Ap : Finset Plane := if xp_b then {S.pB} else ∅
  let Aw : Finset Plane := if xw_b then {S.wB} else ∅
  let AD : Finset Plane := if xp_D then {S.pD} else ∅
  let T' : Finset Plane := T ∪ (Ap ∪ (Aw ∪ AD))
  let pre' : Finset Plane := pre \ T'
  have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hmem_T' : ∀ x, x ∈ T' ↔
      x ∈ T ∨ (xp_b = true ∧ x = S.pB) ∨ (xw_b = true ∧ x = S.wB) ∨ (xp_D = true ∧ x = S.pD) := by
    intro x; simp only [T', Ap, Aw, AD, Finset.mem_union]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · cases hp : xp_b <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · cases hw : xw_b <;> simp [hw] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · cases hD : xp_D <;> simp [hD] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · rintro (h | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨hD, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [hp]))
      · exact Or.inr (Or.inr (Or.inl (by simp [hw])))
      · exact Or.inr (Or.inr (Or.inr (by simp [hD])))
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    intro x hx
    change x ∈ insert S.pD (insert S.pB (insert S.wB F.proc))
    rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_self _ _
  have hT'_ind : IsIndepPlane T' := by
    intro x hx y hy hxy hd1
    rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ | ⟨hx3, rfl⟩ <;>
      rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩ | ⟨hy3, rfl⟩
    · exact hind hxT hyT hxy hd1
    · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hd1) ▸ hxT); simp [hy1, h1] at hno_pb_pa
    · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hd1
      have h1 := hxwA.mp hxT; simp [hy2, haw, h1] at hno_wb_wa
    · exact S.hpD_no_proc x (hsub hxT) hd1
    · rw [dist_comm] at hd1
      have h1 := hxpA.mp ((S.hpB_only_pA y (hsub hyT) hd1) ▸ hyT); simp [hx1, h1] at hno_pb_pa
    · exact hxy rfl
    · simp [hx1, hy2] at hno_pb_wb
    · simp [hx1, hy3] at hno_pb_pD
    · rw [dist_comm] at hd1
      obtain ⟨haw, rfl⟩ := S.hwB_only_wA y (hsub hyT) hd1
      have h1 := hxwA.mp hyT; simp [hx2, haw, h1] at hno_wb_wa
    · simp [hy1, hx2] at hno_pb_wb
    · exact hxy rfl
    · exact S.hpD_no_wB hd1
    · rw [dist_comm] at hd1; exact S.hpD_no_proc y (hsub hyT) hd1
    · simp [hy1, hx3] at hno_pb_pD
    · rw [dist_comm] at hd1; exact S.hpD_no_wB hd1
    · exact hxy rfl
  have hs'_fields :
      (s'.ne = (k.ne || xp_b || xw_b || xp_D)) ∧
      (s'.xp = xp_D) ∧
      (s'.cp = if xp_D then false else if (k.ne || xp_b || xw_b) then xp_b else false) ∧
      (s'.cq = if !(k.ne || xp_b || xw_b || xp_D) then false else (xp_b || xp_D || (aqR && xw_b))) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases hne_b : k.ne <;> cases hp : xp_b <;> cases hw : xw_b <;> cases hD : xp_D <;>
      simp [State13.ne, State13.xp, State13.cp, State13.cq]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro h; rw [hs'_fields.1] at h
    by_cases h1 : k.ne = true
    · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
    · by_cases h2 : xp_b = true
      · exact ⟨S.pB, (hmem_T' S.pB).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · by_cases h3 : xw_b = true
        · exact ⟨S.wB, (hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
        · have h4 : xp_D = true := by
            cases h1' : k.ne <;> cases h2' : xp_b <;> cases h3' : xw_b <;> cases h4' : xp_D <;> simp_all
          exact ⟨S.pD, (hmem_T' S.pD).mpr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
  have hT'_xp : S.pD ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1, hmem_T']; constructor
    · rintro (hT | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨h, _⟩)
      · exact absurd (hsub hT) S.hpD_fresh.1
      · exact absurd hne'.symm S.hpB_fresh.2.2.2.1
      · exact absurd hne'.symm S.hwB_fresh.2.2.1
      · exact h
    · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
  have hT'_cp : S.pD ∈ openNbPlane M.X T' → s'.cp = true ∨ S.pD ∈ pre' := by
    intro hnb; left
    obtain ⟨_, hpD_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    have hDf : xp_D = false := by
      cases h : xp_D with
      | false => rfl
      | true => exact absurd ((hmem_T' S.pD).mpr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))) hpD_not_T'
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨hD, _⟩
    · exact absurd hd1 (S.hpD_no_proc x (hsub hxT))
    · rw [hs'_fields.2.2.1, hDf, hp]; simp
    · exact absurd hd1 S.hpD_no_wB
    · simp [hDf] at hD
  have hT'_cq : ∀ q, some S.qB = some q → q ∈ openNbPlane M.X T' → s'.cq = true ∨ q ∈ pre' := by
    intro q hq hnb; cases hq; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨hD, rfl⟩
    · exact absurd hd1 (S.hqB_no_proc x (hsub hxT))
    · rw [hs'_fields.2.2.2, hp]; simp
    · have haR := S.hqB_wB hd1; rw [hs'_fields.2.2.2, hw, haR]; simp
    · rw [hs'_fields.2.2.2, hD]; simp
  have hdisj_TA : Disjoint T (Ap ∪ (Aw ∪ AD)) := by
    rw [Finset.disjoint_left]; intro x hxT hxA
    simp only [Ap, Aw, AD, Finset.mem_union] at hxA
    rcases hxA with h | h | h
    · cases hp : xp_b <;> simp [hp] at h; exact S.hpB_fresh.1 (h ▸ hsub hxT)
    · cases hw : xw_b <;> simp [hw] at h; exact S.hwB_fresh.1 (h ▸ hsub hxT)
    · cases hD : xp_D <;> simp [hD] at h; exact S.hpD_fresh.1 (h ▸ hsub hxT)
  have hdisj_p : Disjoint Ap (Aw ∪ AD) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    cases hp : xp_b <;> simp [Ap, hp] at h1
    simp only [Aw, AD, Finset.mem_union] at h2
    rcases h2 with h | h
    · cases hw : xw_b <;> simp [hw] at h; exact S.hpB_fresh.2.2.1 (h1.symm.trans h)
    · cases hD : xp_D <;> simp [hD] at h; exact S.hpB_fresh.2.2.2.1 (h1.symm.trans h)
  have hdisj_wD : Disjoint Aw AD := by
    rw [Finset.disjoint_left]; intro x h1 h2
    cases hw : xw_b <;> simp [Aw, hw] at h1
    cases hD : xp_D <;> simp [AD, hD] at h2
    exact S.hwB_fresh.2.2.1 (h1.symm.trans h2)
  have hT'_card : (T'.card : Int) = (T.card : Int) +
      ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) + (if xp_D then 1 else 0) := by
    have c1 := Finset.card_union_of_disjoint hdisj_TA
    have c2 := Finset.card_union_of_disjoint hdisj_p
    have c3 := Finset.card_union_of_disjoint hdisj_wD
    have hAp : (Ap.card : Int) = if xp_b then 1 else 0 := by cases xp_b <;> simp [Ap]
    have hAw : (Aw.card : Int) = if xw_b then 1 else 0 := by cases xw_b <;> simp [Aw]
    have hAD : (AD.card : Int) = if xp_D then 1 else 0 := by cases xp_D <;> simp [AD]
    have hc : T'.card = T.card + Ap.card + Aw.card + AD.card := by dsimp only [T']; rw [c1, c2, c3]; omega
    have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aw.card : Int) + (AD.card : Int) := by exact_mod_cast hc
    linarith
  let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
  let EwB : Finset Plane := if xw_b then unitNbs M.X S.wB ∩ F.charged else ∅
  let SpA : Finset Plane := if F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre' then {F.pA} else ∅
  let SwA : Finset Plane := if F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre' then {F.wA} else ∅
  let SwB : Finset Plane := if S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre' then {S.wB} else ∅
  let SpB : Finset Plane := if S.pB ∈ openNbPlane M.X T' ∧ S.pB ∉ pre' then {S.pB} else ∅
  have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
  have hEwB_le : (EwB.card : Int) ≤ if xw_b then (ext_wb : Int) else 0 := by
    cases hw : xw_b <;> simp [EwB, hw]; exact_mod_cast S.hwB_ext
  have hSpA_le : (SpA.card : Int) ≤ if !k.xpA && (k.cpA || xp_b) then 1 else 0 := by
    by_cases hnb : F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre'
    · have hEq : SpA = {F.pA} := by simp [SpA, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, hp_not_T'⟩)
      have hxp_f : k.xpA = false := by
        cases h : k.xpA with | false => rfl | true => exact absurd (hT_sub_T' (hxpA.mpr h)) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hnbT : F.pA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
        have h1 : k.cpA = true := (hcpA hnbT).resolve_right hp_not_pre
        simp [hxp_f, h1]
      · simp [hxp_f, hp]
      · rw [dist_comm] at hdxp; exact absurd (S.hwB_only_wA F.pA F.hpA_mem hdxp).2 F.hpw_ne
      · rw [dist_comm] at hdxp; exact absurd hdxp (S.hpD_no_proc F.pA F.hpA_mem)
    · have hEq : SpA = ∅ := by simp [SpA, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSwA_le : (SwA.card : Int) ≤ if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0 := by
    by_cases hnb : F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre'
    · have hEq : SwA = {F.wA} := by simp [SwA, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hwX, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
      have hw_not_pre : F.wA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, hw_not_T'⟩)
      have hxw_f : k.xwA = false := by
        cases h : k.xwA with | false => rfl | true => exact absurd (hT_sub_T' (hxwA.mpr h)) hw_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
      · have hnbT : F.wA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hwX, fun h => hw_not_T' (hT_sub_T' h), x, hxT, hdxw⟩
        have h1 : k.cwA = true := (hcwA hnbT).resolve_right hw_not_pre
        simp [hxw_f, h1]
      · rw [dist_comm] at hdxw; exact absurd (S.hpB_only_pA F.wA F.hwA_mem hdxw) F.hpw_ne.symm
      · rw [dist_comm] at hdxw; have haw := (S.hwB_only_wA F.wA F.hwA_mem hdxw).1; simp [hxw_f, haw, hw]
      · rw [dist_comm] at hdxw; exact absurd hdxw (S.hpD_no_proc F.wA F.hwA_mem)
    · have hEq : SwA = ∅ := by simp [SwA, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSwB_le : (SwB.card : Int) ≤ if !xw_b && (xp_b || (aw && k.xwA)) then 1 else 0 := by
    by_cases hnb : S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre'
    · have hEq : SwB = {S.wB} := by simp [SwB, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨_, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
      have hwf : xw_b = false := by
        cases h : xw_b with
        | false => rfl
        | true => exact absurd ((hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))) hw_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, _⟩ | ⟨_, rfl⟩
      · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hdxw
        have h1 := hxwA.mp hxT; simp [hwf, haw, h1]
      · simp [hwf, hp]
      · simp [hwf] at hw
      · rw [dist_comm] at hdxw; exact absurd hdxw S.hpD_no_wB
    · have hEq : SwB = ∅ := by simp [SwB, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSpB_le : (SpB.card : Int) ≤ if !xp_b && (k.xpA || xw_b || xp_D) then 1 else 0 := by
    by_cases hnb : S.pB ∈ openNbPlane M.X T' ∧ S.pB ∉ pre'
    · have hEq : SpB = {S.pB} := by simp [SpB, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨_, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hpf : xp_b = false := by
        cases h : xp_b with
        | false => rfl
        | true => exact absurd ((hmem_T' S.pB).mpr (Or.inr (Or.inl ⟨h, rfl⟩))) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, _⟩ | ⟨hw, rfl⟩ | ⟨hD, rfl⟩
      · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hdxp) ▸ hxT); simp [hpf, h1]
      · simp [hpf] at hp
      · simp [hpf, hw]
      · simp [hpf, hD]
    · have hEq : SpB = ∅ := by simp [SpB, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      C0 ∪ (EwB ∪ (SpA ∪ (SwA ∪ (SwB ∪ SpB)))) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvp).1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
      · change v ∈ insert S.pB (insert S.wB (insert F.pA (insert F.wA F.charged))) at hvCh
        rcases Finset.mem_insert.mp hvCh with rfl | hv1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SpB, hvNb, hvp])))))
        · rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SwB, hvNb, hvp])))))
          · rcases Finset.mem_insert.mp hv2 with rfl | hv3
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SpA, hvNb, hvp])))
            · rcases Finset.mem_insert.mp hv3 with rfl | hvOld
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (by simp [SwA, hvNb, hvp]))))
              · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
                · have hm : v ∈ unitNbs M.X S.pB ∩ F.charged := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvOld⟩
                  rw [S.hpB_ext] at hm; cases hm
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                    simp only [EwB, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                    exact ⟨⟨hvX, hdxv⟩, hvOld⟩))
                · have hm : v ∈ unitNbs M.X S.pD ∩ F.charged := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvOld⟩
                  rw [S.hpD_ext] at hm; cases hm
    · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvPre').1
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      (C0.card : Int) + (if xw_b then (ext_wb : Int) else 0) +
      (if !k.xpA && (k.cpA || xp_b) then 1 else 0) +
      (if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0) +
      (if !xw_b && (xp_b || (aw && k.xwA)) then 1 else 0) +
      (if !xp_b && (k.xpA || xw_b || xp_D) then 1 else 0) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le C0 (EwB ∪ (SpA ∪ (SwA ∪ (SwB ∪ SpB))))
    have c2 := Finset.card_union_le EwB (SpA ∪ (SwA ∪ (SwB ∪ SpB)))
    have c3 := Finset.card_union_le SpA (SwA ∪ (SwB ∪ SpB))
    have c4 := Finset.card_union_le SwA (SwB ∪ SpB)
    have c5 := Finset.card_union_le SwB SpB
    have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
        (C0.card : Int) + (EwB.card : Int) + (SpA.card : Int) + (SwA.card : Int) + (SwB.card : Int) + (SpB.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
        C0.card + EwB.card + SpA.card + SwA.card + SwB.card + SpB.card)
    linarith
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
  have hres2 : res.2 =
      sc0 +
      W_S * ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) +
      W_N * (if xw_b then (ext_wb : Int) else 0) +
      (if !k.xpA && (k.cpA || xp_b) then W_N else 0) +
      (if !k.xwA && (k.cwA || (aw && xw_b)) then W_N else 0) +
      (if !xw_b && (xp_b || (aw && k.xwA)) then W_N else 0) +
      (if xp_D then W_S else 0) +
      (if !xp_b && (k.xpA || xw_b || xp_D) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [MidNtFrontier.penScorePre, Frontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hcard_all hWN
  rw [bool_if_mul xp_D W_S,
      bool_if_mul (!k.xpA && (k.cpA || xp_b)) W_N,
      bool_if_mul (!k.xwA && (k.cwA || (aw && xw_b))) W_N,
      bool_if_mul (!xw_b && (xp_b || (aw && k.xwA))) W_N,
      bool_if_mul (!xp_b && (k.xpA || xw_b || xp_D)) W_N]
  linarith

end Erdos1066.Lower19_72.DPCorner
