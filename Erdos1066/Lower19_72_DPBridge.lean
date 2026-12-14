module

public import Erdos1066.Lower19_72_DPM1

@[expose] public section

/-!
# `DP13 ↔ DP10` Clean-Run Initialization & Extraction Soundness (`19 / 72`)

Pure-kernel executable bridges between the 5-bit (`DP13`) junction frontier and the 10-bit
(`DP10`) open-run column frontier, with complete first-principles soundness proofs against
`MinimalCounterexample19_72` (ZERO `sorry`, ZERO `native_decide`, standard kernel axioms only):

1. **`initRunFromFrontier` & `SoundDP10.initFromFrontier`**:
   Exact mirror of `_init_run_step1_from_pool5` (handles both `s_M == r_1` merge and non-merge,
   plus `merge_here` apex sharing).
2. **`initRunFromM1` & `SoundDP10.initFromM1`**:
   Exact mirror of `_init_run_step1_v7` (`from_m1 = true`), including Branch B (`xq_b = 1` when
   `in_m1_sel = true`) and unpaid `q_{a-1}` settlement.
3. **`extractRunToFrontier` & `SoundDP13.extractRunToFrontier`**:
   Exact mirror of `_extract_run_end5` (`closed` and `keep_s` modes, across `p_{M+1}[4]` and `p_{M+2}[3, end_ext]`).
4. **`extractRunToM1In` & `SoundM1In.extractRunToM1In`**:
   Exact mirror of `_extract_run_end_v7` (`out_mode = "m1_sel"`), including Branch B (`xq_{a-1} = 1`).
-/

namespace Erdos1066.Lower19_72.DPBridge

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPM1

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

/-! ## Section 1: `initRunFromFrontier` (`_init_run_step1_from_pool5`) & Soundness -/

/-- All `3` valid `(xp_1, xq_1)` choices for step 1 of a clean run. -/
def step1Choices : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true)]

/-- Single-entry transition of `_init_run_step1_from_pool5`. -/
def initRunFromFrontierEntry (prev_q_alive merge_here has_L1 : Bool) (q_ext1 : Nat)
    (s : State13) (sc0 : Int) (ch : Bool × Bool) : Option (State10 × Int) :=
  let xp1 := ch.1
  let xq1 := ch.2
  if sc0 ≤ NEG || (s.xp && xp1) || (xp1 && xq1) then none
  else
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
    some (s10, sc3)

/-- Build step-1 `DP10` from a `DP13` junction table (exact mirror of `_init_run_step1_from_pool5`). -/
def initRunFromFrontier (prev_q_alive merge_here has_L1 : Bool) (q_ext1 : Nat) (d : DP13) : DP10 :=
  State13.all.foldl (fun acc s =>
    let sc0 := d.get s
    step1Choices.foldl (fun acc2 ch =>
      match initRunFromFrontierEntry prev_q_alive merge_here has_L1 q_ext1 s sc0 ch with
      | none => acc2
      | some (k, sc) => DP10.insertMax k sc acc2) acc) []

/-- Fold induction helper for `initRunFromFrontier`. -/
theorem SoundDP10.initFromFrontier_of_entry {M : MinimalCounterexample19_72}
    {F : Frontier M} {F' : RunFrontier M}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat} {d : DP13}
    (hd : SoundDP13 F d)
    (hentry : ∀ s ch k sc,
      F.Realizes s (d.get s) → NEG < d.get s →
      initRunFromFrontierEntry prev_q_alive merge_here has_L1 q_ext1 s (d.get s) ch = some (k, sc) →
      NEG < sc →
      F'.Realizes k sc) :
    SoundDP10 F' (initRunFromFrontier prev_q_alive merge_here has_L1 q_ext1 d) := by
  unfold initRunFromFrontier
  have hinner : ∀ (acc : DP10) (s : State13) (chs : List (Bool × Bool)),
      SoundDP10 F' acc →
      SoundDP10 F' (chs.foldl (fun a ch =>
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
        apply SoundDP10.insertMax hacc
        intro hgt'
        have hgt0 : NEG < d.get s := by
          by_contra hle; push Not at hle
          simp [initRunFromFrontierEntry, hle] at hst
        exact hentry s ch res.1 res.2 (hd s hgt0) hgt0 hst hgt'
  have houter : ∀ (ls : List State13) (acc : DP10),
      SoundDP10 F' acc →
      SoundDP10 F' (ls.foldl (fun a s =>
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
  exact houter State13.all [] (SoundDP10.nil F')

/-- Target `charged` set after step 1 from a `Frontier`. -/
noncomputable def initStep1Charged {M : MinimalCounterexample19_72} (F : Frontier M)
    (qNew : Plane) (merge_here has_L1 : Bool) : Finset Plane :=
  by classical
     let ch0 := if !has_L1 then insOpt F.sCur F.charged else F.charged
     let ch1 := if !merge_here then insOpt F.qCur ch0 else ch0
     exact insert qNew (insert F.pCur ch1)

/-- Geometric specification for initializing a clean run from a standard `Frontier F`. -/
structure RunInitStep {M : MinimalCounterexample19_72} (F : Frontier M)
    (prev_q_alive merge_here has_L1 : Bool) (q_ext1 : Nat) where
  p1 : Plane
  q1 : Plane
  qNew : Plane     -- apex `q_{a-1}` of `(F.pCur, p1)` (equals `q` when `merge_here = true, F.qCur = some q`)
  r1 : Option Plane
  hprevq : F.qCur.isSome = prev_q_alive
  hmerge_eq : merge_here = true → F.qCur = some qNew
  hr1_eq : r1.isSome = has_L1
  hr1_merge_s : has_L1 = true → ∀ u, F.sCur = some u → r1 = some u
  hp1_X : p1 ∈ M.X
  hq1_X : q1 ∈ M.X
  hqNew_X : qNew ∈ M.X
  hp1_fresh : p1 ∉ F.proc ∧ p1 ∉ F.charged ∧ p1 ≠ qNew ∧ (∀ q, F.qCur = some q → q ≠ p1) ∧ (∀ u, F.sCur = some u → u ≠ p1)
  hq1_fresh : q1 ∉ F.proc ∧ q1 ∉ F.charged ∧ q1 ≠ p1 ∧ q1 ≠ qNew ∧ (∀ q, F.qCur = some q → q ≠ q1) ∧ (∀ u, F.sCur = some u → u ≠ q1)
  hp1_only_p : ∀ x ∈ F.proc, dist x p1 = 1 → x = F.pCur
  hq1_no_proc : ∀ x ∈ F.proc, dist x q1 ≠ 1
  hp1_ext : unitNbs M.X p1 ∩ (F.charged \ insOpt r1 ∅) = ∅
  hq1_ext : (unitNbs M.X q1 ∩ (F.charged \ insOpt r1 ∅)).card ≤ q_ext1
  hqOld_not_p1q1 : merge_here = false → ∀ q, F.qCur = some q → dist p1 q ≠ 1 ∧ dist q1 q ≠ 1
  hsCur_not_p1q1 : has_L1 = false → ∀ u, F.sCur = some u → dist p1 u ≠ 1 ∧ dist q1 u ≠ 1
  hqNew_nbs : merge_here = false → ∀ x ∈ F.proc, dist x qNew = 1 → x = F.pCur
  hr1_spec : ∀ r, r1 = some r →
    r ∈ M.X ∧ r ∉ insert p1 (insert q1 F.proc) ∧
    ∀ x ∈ insert p1 (insert q1 F.proc), dist x r = 1 → x = q1 ∨ (x ∈ F.proc ∧ (F.sCur = some r ∨ r ∈ F.charged))

/-- Target `RunFrontier` produced by `RunInitStep`. -/
noncomputable def RunInitStep.nextFrontier {M : MinimalCounterexample19_72} {F : Frontier M}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat}
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1) : RunFrontier M := by
  classical
  have hch0_sub : (if !has_L1 then insOpt F.sCur F.charged else F.charged) ⊆ M.X := by
    cases has_L1
    · exact insOpt_subset F.hcharged_sub (fun u hu => (F.hs_sub u hu).1)
    · exact F.hcharged_sub
  have hch1_sub : (if !merge_here then insOpt F.qCur (if !has_L1 then insOpt F.sCur F.charged else F.charged)
      else (if !has_L1 then insOpt F.sCur F.charged else F.charged)) ⊆ M.X := by
    cases merge_here
    · exact insOpt_subset hch0_sub (fun q hq => (F.hq_sub q hq).1)
    · exact hch0_sub
  have hnot_ch : ∀ z, z ∉ F.proc → z ∉ F.charged → z ≠ S.qNew →
      (∀ q, F.qCur = some q → q ≠ z) → (∀ u, F.sCur = some u → u ≠ z) →
      z ∉ initStep1Charged F S.qNew merge_here has_L1 := by
    intro z hzp hzch hzqN hzq hzs
    unfold initStep1Charged
    rw [Finset.mem_insert, Finset.mem_insert]; push Not
    refine ⟨hzqN, fun h => hzp (h ▸ F.hp_mem), ?_⟩
    have h0 : z ∉ (if !has_L1 then insOpt F.sCur F.charged else F.charged) := by
      cases has_L1
      · exact notMem_insOpt hzch hzs
      · exact hzch
    cases merge_here
    · exact notMem_insOpt h0 hzq
    · exact h0
  exact
    { proc := insert S.p1 (insert S.q1 F.proc)
      hproc_sub := Finset.insert_subset S.hp1_X (Finset.insert_subset S.hq1_X F.hproc_sub)
      charged := initStep1Charged F S.qNew merge_here has_L1 \ insOpt S.r1 ∅
      hcharged_sub := Finset.sdiff_subset.trans
        (Finset.insert_subset S.hqNew_X (Finset.insert_subset (F.hproc_sub F.hp_mem) hch1_sub))
      pPrev := S.p1
      qPrev := S.q1
      hp_mem := Finset.mem_insert_self _ _
      hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      hp_not_ch := fun h => hnot_ch S.p1 S.hp1_fresh.1 S.hp1_fresh.2.1 S.hp1_fresh.2.2.1 S.hp1_fresh.2.2.2.1 S.hp1_fresh.2.2.2.2 (Finset.mem_sdiff.mp h).1
      hq_not_ch := fun h => hnot_ch S.q1 S.hq1_fresh.1 S.hq1_fresh.2.1 S.hq1_fresh.2.2.2.1 S.hq1_fresh.2.2.2.2.1 S.hq1_fresh.2.2.2.2.2 (Finset.mem_sdiff.mp h).1
      hpq_ne := S.hq1_fresh.2.2.1.symm
      tPrev := none
      ht_mem := fun _ h => by cases h
      sPrev := none
      rCur := S.r1
      rNext := none
      hs_sub := fun _ h => by cases h
      hr_sub := fun r hr => ⟨(S.hr1_spec r hr).1, (S.hr1_spec r hr).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hr])⟩
      hrn_sub := fun _ h => by cases h }

/-- Full geometric soundness of `initRunFromFrontier` (`_init_run_step1_from_pool5`). -/
theorem SoundDP10.initFromFrontier {M : MinimalCounterexample19_72} {F : Frontier M}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat} {d : DP13}
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1)
    (hd : SoundDP13 F d) :
    SoundDP10 S.nextFrontier (initRunFromFrontier prev_q_alive merge_here has_L1 q_ext1 d) := by
  classical
  apply SoundDP10.initFromFrontier_of_entry hd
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
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, _, hsc⟩ := hreal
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
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
    by cases s.ne <;> cases xp1 <;> cases xq1 <;> simp,
    hT'_xp, hT'_xq, fun _ h => (by cases h),
    hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), ?_⟩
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

/-! ## Section 2: `initRunFromM1` (`_init_run_step1_v7`, `from_m1 = true`) & Soundness -/

/-- The `4` choices at step 1 after `M1`: Branch A `some (xp1, xq1)` (`xq_b = false`),
or Branch B `none` (`xq_b = true`, requires `in_m1_sel = true ∧ !s.cs ∧ !s.xp`). -/
def m1Step1Choices : List (Option (Bool × Bool)) :=
  [some (false, false), some (true, false), some (false, true), none]

/-- Single-entry transition of `_init_run_step1_v7` (`from_m1 = true`). -/
def initRunFromM1Entry (in_m1_sel has_L1 st1_is_2 : Bool) (q_ext1 qb_ext : Nat)
    (s : M1State) (sc0 : Int) (ch : Option (Bool × Bool)) : Option (State10 × Int) :=
  match ch with
  | some (xp1, xq1) =>
    if sc0 ≤ NEG || (s.xp && xp1) || (xp1 && xq1) then none
    else
      let sc : Int :=
        sc0 +
        W_S * ((if xp1 then (1 : Int) else 0) + (if xq1 then 1 else 0)) +
        W_N * (if xq1 then (q_ext1 : Int) else 0) +
        (if !s.xp && (s.cp || xp1) then W_N else 0) +
        (if s.xp || s.cs || xp1 || xq1 then W_N else 0)
      let k : State10 :=
        { xp := xp1
          xq := xq1
          xt := false
          cp := s.xp || xq1
          cq := xp1
          ct := false
          cs := false
          cr := has_L1 && xq1
          crPre := false
          ne := s.ne || xp1 || xq1 }
      some (k, sc)
  | none =>
    if sc0 ≤ NEG || !in_m1_sel || s.cs || s.xp then none
    else
      let sc : Int := sc0 + W_S + (qb_ext : Int) * W_N + W_N + (if s.cq then W_N else 0)
      let k : State10 :=
        { xp := false
          xq := false
          xt := false
          cp := true
          cq := true
          ct := false
          cs := false
          cr := st1_is_2
          crPre := false
          ne := true }
      some (k, sc)

/-- Pure-kernel mirror of `_init_run_step1_v7` (`from_m1 = true`). -/
def initRunFromM1 (in_m1_sel has_L1 st1_is_2 : Bool) (q_ext1 qb_ext : Nat) (d : DP14) : DP10 :=
  M1State.all.foldl (fun acc s =>
    let sc0 := d.get s
    m1Step1Choices.foldl (fun a ch =>
      match initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s sc0 ch with
      | none => a
      | some (k, sc) => DP10.insertMax k sc a) acc) []

private theorem SoundDP10.initFromM1_of_entry {M : MinimalCounterexample19_72}
    {F : M1OutFrontier M} {F' : RunFrontier M}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat} {d : DP14}
    (hd : SoundM1Out F d)
    (hentry : ∀ s ch k sc,
      F.Realizes s (d.get s) →
      NEG < sc →
      initRunFromM1Entry in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext s (d.get s) ch = some (k, sc) →
      ch ∈ m1Step1Choices →
      F'.Realizes k sc) :
    SoundDP10 F' (initRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext d) := by
  have hinner : ∀ (s : M1State) (chs : List (Option (Bool × Bool))) (acc : DP10),
      (∀ c ∈ chs, c ∈ m1Step1Choices) →
      SoundDP10 F' acc →
      SoundDP10 F' (chs.foldl (fun a ch =>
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
        apply SoundDP10.insertMax hacc
        intro hgt
        have hgt0 : NEG < d.get s := by
          by_contra hle; push Not at hle
          cases ch with
          | none => simp [initRunFromM1Entry, hle] at heq
          | some pq => simp [initRunFromM1Entry, hle] at heq
        exact hentry s ch k sc (hd s hgt0) hgt heq (hsub ch (List.mem_cons_self ..))
  have houter : ∀ (ss : List M1State) (acc : DP10),
      SoundDP10 F' acc →
      SoundDP10 F' (ss.foldl (fun acc s =>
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

/-- Geometric step-1 configuration entering a clean run from an `M1OutFrontier` (`from_m1 = true`). -/
structure M1RunInitStep {M : MinimalCounterexample19_72} (F : M1OutFrontier M)
    (in_m1_sel has_L1 st1_is_2 : Bool) (q_ext1 qb_ext : Nat) where
  p1 : Plane
  q1 : Plane
  qB : Plane
  r1 : Option Plane
  hp1_X : p1 ∈ M.X
  hq1_X : q1 ∈ M.X
  hqB_X : qB ∈ M.X
  hr1_eq : r1.isSome = has_L1
  hp1_fresh : p1 ∉ F.proc ∧ p1 ∉ F.charged ∧ p1 ≠ qB ∧ (∀ q, F.qLeft = some q → q ≠ p1)
  hq1_fresh : q1 ∉ F.proc ∧ q1 ∉ F.charged ∧ q1 ≠ p1 ∧ q1 ≠ qB ∧ (∀ q, F.qLeft = some q → q ≠ q1)
  hqB_fresh : qB ∉ F.proc ∧ qB ∉ F.charged ∧ (∀ q, F.qLeft = some q → q ≠ qB)
  hp1_only_p : ∀ x ∈ F.proc, dist x p1 = 1 → x = F.pCur
  hp1_ext : unitNbs M.X p1 ∩ (F.charged \ insOpt r1 ∅) = ∅
  hp1_no_qL : ∀ q, F.qLeft = some q → dist p1 q ≠ 1
  hq1_no_proc : ∀ x ∈ F.proc, dist x q1 ≠ 1
  hq1_ext : (unitNbs M.X q1 ∩ (F.charged \ insOpt r1 ∅)).card ≤ q_ext1
  hq1_no_qL : ∀ q, F.qLeft = some q → dist q1 q ≠ 1
  hqB_only_proc : ∀ x ∈ F.proc, dist x qB = 1 → x = F.pCur ∨ F.qLeft = some x
  hqB_ext : in_m1_sel = true → (unitNbs M.X qB ∩ (F.charged \ insOpt r1 ∅)).card ≤ qb_ext
  hr1_spec : ∀ r, r1 = some r →
    r ∈ M.X ∧ r ∉ insert p1 (insert q1 (insert qB F.proc)) ∧
    (∀ x ∈ insert p1 (insert q1 F.proc), dist x r = 1 → x = q1 ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
    (dist qB r = 1 → st1_is_2 = true)

/-- Target `RunFrontier` produced by `M1RunInitStep`. -/
noncomputable def M1RunInitStep.nextFrontier {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat}
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext) : RunFrontier M := by
  classical
  have hch_sub : insert S.qB (insert F.pCur (insOpt F.qLeft F.charged)) ⊆ M.X :=
    Finset.insert_subset S.hqB_X (Finset.insert_subset (F.hproc_sub F.hp_mem)
      (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1)))
  exact
    { proc := insert S.p1 (insert S.q1 (insert S.qB F.proc))
      hproc_sub := Finset.insert_subset S.hp1_X (Finset.insert_subset S.hq1_X (Finset.insert_subset S.hqB_X F.hproc_sub))
      charged := insert S.qB (insert F.pCur (insOpt F.qLeft F.charged)) \ insOpt S.r1 ∅
      hcharged_sub := Finset.sdiff_subset.trans hch_sub
      pPrev := S.p1
      qPrev := S.q1
      hp_mem := Finset.mem_insert_self _ _
      hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      hp_not_ch := by
        intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
        rw [Finset.mem_insert, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact S.hp1_fresh.2.2.1 h
        · exact S.hp1_fresh.1 (h ▸ F.hp_mem)
        · exact notMem_insOpt S.hp1_fresh.2.1 S.hp1_fresh.2.2.2 h
      hq_not_ch := by
        intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
        rw [Finset.mem_insert, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact S.hq1_fresh.2.2.2.1 h
        · exact S.hq1_fresh.1 (h ▸ F.hp_mem)
        · exact notMem_insOpt S.hq1_fresh.2.1 S.hq1_fresh.2.2.2.2 h
      hpq_ne := S.hq1_fresh.2.2.1.symm
      tPrev := none
      ht_mem := fun _ h => by cases h
      sPrev := none
      rCur := S.r1
      rNext := none
      hs_sub := fun _ h => by cases h
      hr_sub := fun r hr => ⟨(S.hr1_spec r hr).1, (S.hr1_spec r hr).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hr])⟩
      hrn_sub := fun _ h => by cases h }

/-- Full geometric soundness of `initRunFromM1` (`_init_run_step1_v7`, `from_m1 = true`). -/
theorem SoundDP10.initFromM1 {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat} {d : DP14}
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext)
    (hd : SoundM1Out F d) :
    SoundDP10 S.nextFrontier (initRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext d) := by
  classical
  apply SoundDP10.initFromM1_of_entry hd
  intro s ch k sc hreal _ hstep _
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hunp, _, hsc⟩ := hreal
  let Sfl : Finset Plane := insOpt S.r1 ∅
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  cases ch with
  | some pq =>
    rcases pq with ⟨xp1, xq1⟩
    dsimp only [initRunFromM1Entry] at hstep
    have hguard : ((d.get s ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = false := by
      by_contra hg
      have ht : ((d.get s ≤ NEG || (s.xp && xp1)) || (xp1 && xq1)) = true := Bool.eq_true_of_not_eq_false hg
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
    refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
      by cases s.ne <;> cases xp1 <;> cases xq1 <;> simp,
      hT'_xp, hT'_xq, fun _ h => (by cases h),
      hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), ?_⟩
    simp only [RunFrontier.penScorePre]
    have hWN : W_N ≤ 0 := by decide
    have hm := mul_le_mul_of_nonpos_left hcard_all hWN
    rw [bool_if_mul (!s.xp && (s.cp || xp1)) W_N,
        bool_if_mul (s.xp || s.cs || xp1 || xq1) W_N]
    linarith
  | none =>
    dsimp only [initRunFromM1Entry] at hstep
    have hguard : (((d.get s ≤ NEG || !in_m1_sel) || s.cs) || s.xp) = false := by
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
    refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, fun _ => Finset.insert_nonempty _ _, fun _ => rfl,
      hT'_xp, hT'_xq,
      fun _ h => (by cases h), fun _ => Or.inl rfl, fun _ => Or.inl rfl,
      fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h), ?_⟩
    simp only [RunFrontier.penScorePre]
    have hWN : W_N ≤ 0 := by decide
    have hm := mul_le_mul_of_nonpos_left hcard_all hWN
    rw [bool_if_mul s.cq W_N]
    linarith

/-! ## Section 3: `extractRunToPb` & `extractRunToFrontier` (`_extract_run_end5`) & Soundness -/

/-- Single-source transition of `_extract_run_end5` from a 10-bit `RunFrontier` at `(p_M, q_M)`
across `p_b = p_{M+1}[4]` (leaving `q_b` open in `qCur` and optionally `s_M` open in `sCur`
when `leave_s = true`). -/
def extractRunToPbEntry (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (k : State10) (v : Int) (xp_b : Bool) : State13 × Int :=
  if v ≤ NEG || (k.xp && xp_b) || (k.xq && xp_b) then (.empty, NEG)
  else
    let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
    let r_M_op : Bool := has_L_M && !t_Mm1_ex
    let s_M_close : Bool := has_R_M && !leave_s
    let sM_cov : Bool := has_R_M && (k.xq || (!st_M_is_3 && k.xt))
    let sc_b : Int :=
      v +
      (if s_Mm1_op && k.cs then W_N else 0) +
      (if r_M_op && k.cr then W_N else 0) +
      (if s_M_close && sM_cov then W_N else 0) +
      (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
    let sc1 : Int :=
      sc_b + (if xp_b then W_S else 0) +
      (if !k.xp && (k.cp || xp_b) then W_N else 0) +
      (if !k.xq && (k.cq || xp_b) then W_N else 0)
    let cs_out : Bool := if leave_s then sM_cov else false
    let new_ne : Bool := k.ne || xp_b
    let s' : State13 :=
      if !new_ne then .empty
      else if xp_b then .on true cs_out
      else .off (k.xp || k.xq) k.xq cs_out
    (s', sc1)

/-- Pure-kernel mirror of the first phase of `_extract_run_end5` (`dp_m → dp_pb`). -/
def extractRunToPb (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) (d : DP10) : DP13 :=
  DP13.ofFn fun s' =>
    d.foldl (fun acc kv =>
      let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
      let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
      let a1 := if t0 == s' then max acc sc0 else acc
      if t1 == s' then max a1 sc1 else a1) NEG

/-- Single-source transition of `_extract_run_end5` phase 2 (`dp_pb → dp_end` across `p_{M+2}[3, end_ext]`,
preserving `s.cs` for `keep_s`!). -/
def stepPbToEndEdge (s : State13) (v : Int) (end_ext : Nat) (xp_end : Bool) : State13 × Int :=
  if v ≤ NEG || (s.xp && xp_end) then (.empty, NEG)
  else
    let sc2 : Int :=
      v + (if xp_end then W_S + (end_ext : Int) * W_N else 0) +
      (if !s.xp && (s.cp || xp_end) then W_N else 0)
    let new_ne : Bool := s.ne || xp_end
    let s' : State13 :=
      if !new_ne then .empty
      else if xp_end then .on true s.cs
      else .off s.xp s.cq s.cs
    (s', sc2)

/-- Pure-kernel mirror of `_extract_run_end5` phase 2 (`dp_pb → dp_end`, preserving `s.cs`!). -/
def stepPbToEnd (end_ext : Nat) (d : DP13) : DP13 :=
  DP13.ofFn fun s' =>
    DP13.stateBoolPairs.foldl (fun acc sb =>
      let (t, sc) := stepPbToEndEdge sb.1 (d.get sb.1) end_ext sb.2
      max acc (if t == s' then sc else NEG)) NEG

/-- Pure-kernel mirror of full `_extract_run_end5` (`dp_m → dp_pb → dp_end` at `p_{M+2}[3, end_ext]`). -/
def extractRunToFrontier (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) (d : DP10) : DP13 :=
  stepPbToEnd end_ext (extractRunToPb M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s d)

private lemma exists_of_foldl_max2 {α : Type*} (l : List α) (f0 f1 : α → Int) (acc : Int)
    (hlt : acc < l.foldl (fun a x => max (max a (f0 x)) (f1 x)) acc) :
    ∃ x ∈ l, f0 x = l.foldl (fun a x => max (max a (f0 x)) (f1 x)) acc ∨
             f1 x = l.foldl (fun a x => max (max a (f0 x)) (f1 x)) acc := by
  have hfold : ∀ (xs : List α) (a : Int),
      xs.foldl (fun a x => max (max a (f0 x)) (f1 x)) a =
      (xs.flatMap (fun x => [(x, false), (x, true)])).foldl
        (fun a xb => max a (if xb.2 then f1 xb.1 else f0 xb.1)) a := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        Bool.false_eq_true, ↓reduceIte]
      exact ih _
  rw [hfold] at hlt ⊢
  obtain ⟨⟨x, b⟩, hmem, heq⟩ := exists_eq_foldl_max_of_gt
    (l.flatMap (fun x => [(x, false), (x, true)]))
    (fun xb => if xb.2 then f1 xb.1 else f0 xb.1) acc hlt
  rw [List.mem_flatMap] at hmem
  obtain ⟨y, hy, hxy⟩ := hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, hy, Or.inl (by simpa using heq)⟩
  · exact ⟨x, hy, Or.inr (by simpa using heq)⟩

/-- Charged set produced by `extractRunToPb`: closes `p_M`, `q_M`, optional `t_{M-1}`, `s_{M-1}`,
`r_M`, and (when `!leave_s`) `s_M`. -/
noncomputable def extractPbCharged {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (sM : Option Plane) (leave_s : Bool) : Finset Plane := by
  classical
  let c0 : Finset Plane := if !leave_s then insOpt sM F.charged else F.charged
  exact insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur c0))))

/-- Geometric closing step from `RunFrontier` across `p_b = p_{M+1}[4]` with apex `q_b`
and optional right-side neighbor `s_M`. -/
structure RunExtractPbStep {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) where
  pB : Plane
  qB : Plane
  sM : Option Plane
  hpB_X : pB ∈ M.X
  hqB_X : qB ∈ M.X
  hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex)
  hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex)
  ht_eq : F.tPrev.isSome = t_Mm1_ex
  hsM_eq : sM.isSome = has_R_M
  hpB_fresh : pB ∉ F.proc ∧ pB ∉ extractPbCharged F sM leave_s
  hpB_only_pq : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pPrev ∨ x = F.qPrev
  hpB_ext : unitNbs M.X pB ∩ (F.charged \ (if leave_s then insOpt sM ∅ else ∅)) = ∅
  hpB_no_closed :
    (∀ s, F.sPrev = some s → dist pB s ≠ 1) ∧
    (∀ r, F.rCur = some r → dist pB r ≠ 1) ∧
    (∀ t, F.tPrev = some t → dist pB t ≠ 1) ∧
    (∀ sm, sM = some sm → dist pB sm ≠ 1)
  hqB_fresh : qB ∉ insert pB F.proc ∧ qB ∉ extractPbCharged F sM leave_s
  hqB_only_qMpB : ∀ x ∈ insert pB F.proc, dist x qB = 1 → x = F.qPrev ∨ x = pB
  hsM_spec : ∀ sm, sM = some sm →
    sm ∈ M.X ∧ sm ∉ insert pB F.proc ∧ sm ≠ qB ∧
    (∀ x ∈ F.proc, dist x sm = 1 → x = F.qPrev ∨ (st_M_is_3 = false ∧ F.tPrev = some x) ∨ sm ∈ F.charged)

/-- Target `Frontier` at `(p_b, some q_b, if leave_s then s_M else none)`. -/
noncomputable def RunExtractPbStep.nextFrontier {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool}
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s) : Frontier M :=
  { proc := insert S.pB F.proc
    hproc_sub := Finset.insert_subset S.hpB_X F.hproc_sub
    charged := if leave_s then extractPbCharged F S.sM true \ insOpt S.sM ∅ else extractPbCharged F S.sM false
    hcharged_sub := by
      classical
      have hsub_base : ∀ ls, (if !ls then insOpt S.sM F.charged else F.charged) ⊆ M.X := by
        intro ls; cases ls
        · exact insOpt_subset F.hcharged_sub (fun sm hsm => (S.hsM_spec sm hsm).1)
        · exact F.hcharged_sub
      have hpb_sub : ∀ ls, extractPbCharged F S.sM ls ⊆ M.X := fun ls => by
        unfold extractPbCharged
        exact Finset.insert_subset (F.hproc_sub F.hp_mem)
          (Finset.insert_subset (F.hproc_sub F.hq_mem)
            (insOpt_subset
              (insOpt_subset (insOpt_subset (hsub_base ls) (fun r hr => (F.hr_sub r hr).1)) (fun s hs => (F.hs_sub s hs).1))
              (fun t ht => F.hproc_sub (F.ht_mem t ht).1)))
      cases leave_s
      · exact hpb_sub false
      · exact Finset.sdiff_subset.trans (hpb_sub true)
    pCur := S.pB
    hp_mem := Finset.mem_insert_self _ _
    hp_not_ch := by
      by_cases hL : leave_s = true
      · simp only [hL, ↓reduceIte]; intro h; exact S.hpB_fresh.2 (by simpa [hL] using (Finset.mem_sdiff.mp h).1)
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simpa [hLf] using S.hpB_fresh.2
    qCur := some S.qB
    sCur := if leave_s then S.sM else none
    hq_sub := fun q hq => by
      cases hq
      refine ⟨S.hqB_X, S.hqB_fresh.1, ?_⟩
      by_cases hL : leave_s = true
      · simp only [hL, ↓reduceIte]; intro h; exact S.hqB_fresh.2 (by simpa [hL] using (Finset.mem_sdiff.mp h).1)
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simpa [hLf] using S.hqB_fresh.2
    hs_sub := fun u hu => by
      by_cases hL : leave_s = true
      · simp only [hL, ↓reduceIte] at hu ⊢
        have hs := S.hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu])⟩
      · simp only [hL] at hu; cases hu
    hqs_ne := fun q u hq hu => by
      cases hq
      by_cases hL : leave_s = true
      · simp only [hL] at hu; exact (S.hsM_spec u hu).2.2.1.symm
      · simp only [hL] at hu; cases hu }

/-- When `leave_s = false`, every valid state in `extractRunToPb` has `s'.cs = false`. -/
theorem extractRunToPb_cs_false {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    {d : DP10} {s' : State13}
    (hgt : NEG < (extractRunToPb M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false d).get s') :
    s'.cs = false := by
  rw [extractRunToPb, DP13.get_ofFn] at hgt
  let f0 : State10 × Int → Int := fun kv =>
    let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 false
    if p.1 == s' then p.2 else NEG
  let f1 : State10 × Int → Int := fun kv =>
    let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 true
    if p.1 == s' then p.2 else NEG
  have hfold_eq :
      d.foldl (fun acc kv =>
        let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 false
        let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 true
        let a1 := if t0 == s' then max acc sc0 else acc
        if t1 == s' then max a1 sc1 else a1) NEG =
      d.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) NEG := by
    have hstep : ∀ (a : Int) (t : State13) (sc : Int),
        (NEG ≤ a) → (if t == s' then max a sc else a) = max a (if t == s' then sc else NEG) := by
      intro a t sc ha
      cases (t == s') with
      | true => rfl
      | false => simp [max_eq_left ha]
    have hgen : ∀ (xs : List (State10 × Int)) (a : Int), NEG ≤ a →
        xs.foldl (fun acc kv =>
          let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 false
          let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 true
          let a1 := if t0 == s' then max acc sc0 else acc
          if t1 == s' then max a1 sc1 else a1) a =
        xs.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) a := by
      intro xs
      induction xs with
      | nil => intro a _; rfl
      | cons hd tl ih =>
        intro a ha
        simp only [List.foldl_cons]
        have h1 := hstep a
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false hd.1 hd.2 false).1
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false hd.1 hd.2 false).2 ha
        have h2 := hstep (max a (f0 hd))
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false hd.1 hd.2 true).1
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false hd.1 hd.2 true).2
          (le_trans ha (le_max_left _ _))
        rw [h1, h2]
        exact ih _ (le_trans ha (le_trans (le_max_left _ _) (le_max_left _ _)))
    exact hgen d NEG (le_refl _)
  rw [hfold_eq] at hgt
  obtain ⟨kv, _, hor⟩ := exists_of_foldl_max2 d f0 f1 NEG hgt
  have hcheck : ∀ xp_b : Bool,
      NEG < (let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false kv.1 kv.2 xp_b
             if p.1 == s' then p.2 else NEG) → s'.cs = false := by
    intro xp_b hlt
    dsimp only [extractRunToPbEntry] at hlt
    by_cases hg : ((kv.2 ≤ NEG || (kv.1.xp && xp_b)) || (kv.1.xq && xp_b)) = true
    · simp only [hg, ↓reduceIte] at hlt
      by_cases heq : (State13.empty == s') = true <;> simp [heq] at hlt
    · have hgf : ((kv.2 ≤ NEG || (kv.1.xp && xp_b)) || (kv.1.xq && xp_b)) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hlt
      by_cases hteq : ((if !(kv.1.ne || xp_b) then State13.empty
          else if xp_b then State13.on true false
          else State13.off (kv.1.xp || kv.1.xq) kv.1.xq false) == s') = true
      · have hs := eq_of_beq hteq
        rw [← hs]
        cases (kv.1.ne || xp_b) <;> cases xp_b <;> rfl
      · have htf : ((if !(kv.1.ne || xp_b) then State13.empty
            else if xp_b then State13.on true false
            else State13.off (kv.1.xp || kv.1.xq) kv.1.xq false) == s') = false := Bool.eq_false_iff.mpr hteq
        rw [htf] at hlt
        simp only [Bool.false_eq_true, ↓reduceIte] at hlt
        exact absurd hlt (lt_irrefl _)
  rcases hor with h0 | h1
  · rw [← h0] at hgt; exact hcheck false hgt
  · rw [← h1] at hgt; exact hcheck true hgt

/-- Full geometric soundness of `extractRunToPb` (`_extract_run_end5`, phase 1). -/
theorem SoundDP13.extractRunToPb {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {d : DP10}
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (hd : SoundDP10 F d) :
    SoundDP13 S.nextFrontier
      (extractRunToPb M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s d) := by
  classical
  intro s' hgt
  rw [DPBridge.extractRunToPb, DP13.get_ofFn] at hgt ⊢
  let f0 : State10 × Int → Int := fun kv =>
    let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
    if p.1 == s' then p.2 else NEG
  let f1 : State10 × Int → Int := fun kv =>
    let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
    if p.1 == s' then p.2 else NEG
  have hfold_eq :
      d.foldl (fun acc kv =>
        let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
        let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
        let a1 := if t0 == s' then max acc sc0 else acc
        if t1 == s' then max a1 sc1 else a1) NEG =
      d.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) NEG := by
    have hstep : ∀ (a : Int) (t : State13) (sc : Int),
        (NEG ≤ a) → (if t == s' then max a sc else a) = max a (if t == s' then sc else NEG) := by
      intro a t sc ha
      cases (t == s') with
      | true => rfl
      | false => simp [max_eq_left ha]
    have hgen : ∀ (xs : List (State10 × Int)) (a : Int), NEG ≤ a →
        xs.foldl (fun acc kv =>
          let (t0, sc0) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 false
          let (t1, sc1) := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s kv.1 kv.2 true
          let a1 := if t0 == s' then max acc sc0 else acc
          if t1 == s' then max a1 sc1 else a1) a =
        xs.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) a := by
      intro xs
      induction xs with
      | nil => intro a _; rfl
      | cons hd tl ih =>
        intro a ha
        simp only [List.foldl_cons]
        have h1 := hstep a
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 false).1
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 false).2 ha
        have h2 := hstep (max a (f0 hd))
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 true).1
          (extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s hd.1 hd.2 true).2
          (le_trans ha (le_max_left _ _))
        rw [h1, h2]
        exact ih _ (le_trans ha (le_trans (le_max_left _ _) (le_max_left _ _)))
    exact hgen d NEG (le_refl _)
  rw [hfold_eq] at hgt ⊢
  obtain ⟨⟨k, v⟩, hkv, hor⟩ := exists_of_foldl_max2 d f0 f1 NEG hgt
  have hex : ∃ xp_b : Bool,
      (let p := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b
       if p.1 == s' then p.2 else NEG) =
      d.foldl (fun acc kv => max (max acc (f0 kv)) (f1 kv)) NEG := by
    rcases hor with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  obtain ⟨xp_b, hxp_eq⟩ := hex
  rw [← hxp_eq] at hgt ⊢
  set res := extractRunToPbEntry M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s k v xp_b with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : ((v ≤ NEG || (k.xp && xp_b)) || (k.xq && xp_b)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, extractRunToPbEntry, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
  obtain ⟨⟨hv_not_le, hno_p⟩, hno_q⟩ := hguard
  have hv_gt : NEG < v := lt_of_not_ge hv_not_le
  obtain ⟨T, pre, hsub, hpre, hind, hne, hne_bits, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, _, hsc⟩ := hd (k, v) hkv hv_gt
  set s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
  set r_M_op : Bool := has_L_M && !t_Mm1_ex
  set s_M_close : Bool := has_R_M && !leave_s
  set sM_cov : Bool := has_R_M && (k.xq || (!st_M_is_3 && k.xt))
  set cs_out : Bool := if leave_s then sM_cov else false
  have hres_eq :
      res =
        (let sc_b : Int :=
          v +
          (if s_Mm1_op && k.cs then W_N else 0) +
          (if r_M_op && k.cr then W_N else 0) +
          (if s_M_close && sM_cov then W_N else 0) +
          (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
         let sc1 : Int :=
          sc_b + (if xp_b then W_S else 0) +
          (if !k.xp && (k.cp || xp_b) then W_N else 0) +
          (if !k.xq && (k.cq || xp_b) then W_N else 0)
         let t' : State13 :=
          if !(k.ne || xp_b) then .empty
          else if xp_b then .on true cs_out
          else .off (k.xp || k.xq) k.xq cs_out
         (t', sc1)) := by
    have hgf : ((decide (v ≤ NEG) || (k.xp && xp_b)) || (k.xq && xp_b)) = false := by
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hv_not_le, hno_p⟩, hno_q⟩
    simp only [hres_def, extractRunToPbEntry, hgf, Bool.false_eq_true, ↓reduceIte,
      s_Mm1_op, r_M_op, s_M_close, sM_cov, cs_out]
  let T' : Finset Plane := if xp_b then insert S.pB T else T
  let Sfl : Finset Plane := if leave_s then insOpt S.sM ∅ else ∅
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hpB_not_T : S.pB ∉ T := fun h => S.hpB_fresh.1 (hsub h)
  have hT_sub_T' : T ⊆ T' := by cases hb : xp_b <;> simp [T', hb, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro u hu; rw [Finset.mem_sdiff] at hu
    obtain ⟨huX, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp (hpre_sw_sub hu.1)
    exact Finset.mem_filter.mpr ⟨huX, hu.2, x, hT_sub_T' hxT, hdxu⟩
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    change T' ⊆ insert S.pB F.proc
    cases hb : xp_b with
    | false =>
      intro x hx; have hxT : x ∈ T := by simpa [T', hb] using hx
      exact Finset.mem_insert_of_mem (hsub hxT)
    | true =>
      intro x hx
      have hx' : x = S.pB ∨ x ∈ T := by simpa [T', hb, Finset.mem_insert] using hx
      rcases hx' with rfl | hxT
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub hxT)
  have hT'_ind : IsIndepPlane T' := by
    cases hb : xp_b with
    | false => simpa [T', hb] using hind
    | true =>
      have hkxp_f : k.xp = false := by rw [hb, Bool.and_true] at hno_p; exact hno_p
      have hkxq_f : k.xq = false := by rw [hb, Bool.and_true] at hno_q; exact hno_q
      have hp_not_T : F.pPrev ∉ T := fun h => by have := hxp.mp h; simp [hkxp_f] at this
      have hq_not_T : F.qPrev ∉ T := fun h => by have := hxq.mp h; simp [hkxq_f] at this
      intro x hx y hy hxy hd1
      simp only [T', hb, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact hxy rfl
      · rcases S.hpB_only_pq y (hsub hyT) (by rw [dist_comm]; exact hd1) with rfl | rfl
        · exact hp_not_T hyT
        · exact hq_not_T hyT
      · rcases S.hpB_only_pq x (hsub hxT) hd1 with rfl | rfl
        · exact hp_not_T hxT
        · exact hq_not_T hxT
      · exact hind hxT hyT hxy hd1
  have hs'_fields :
      (s'.ne = (k.ne || xp_b)) ∧
      (s'.xp = xp_b) ∧
      (s'.cp = if xp_b then false else if k.ne then (k.xp || k.xq) else false) ∧
      (s'.cq = if !(k.ne || xp_b) then false else if xp_b then true else k.xq) ∧
      (s'.cs = if !(k.ne || xp_b) then false else cs_out) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases hneb : k.ne <;> cases hb : xp_b <;> simp [State13.ne, State13.xp, State13.cp, State13.cq, State13.cs]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro h; rw [hs'_fields.1] at h
    cases hb : xp_b with
    | true => simp [T', hb]
    | false => rw [hb, Bool.or_false] at h; simpa [T', hb] using hne h
  have hT'_xp : S.pB ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]; cases hb : xp_b <;> simp [T', hb, hpB_not_T]
  have hT'_cp : S.pB ∈ openNbPlane M.X T' → s'.cp = true ∨ S.pB ∈ pre' := by
    intro hnb; left
    obtain ⟨_, hpB_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    have hbf : xp_b = false := by
      cases hb : xp_b with | false => rfl | true => exact absurd (by simp [T', hb]) hpB_not_T'
    have hxT : x ∈ T := by simpa [T', hbf] using hxT'
    have hne_or : (k.xp || k.xq) = true := by
      rcases S.hpB_only_pq x (hsub hxT) hd1 with rfl | rfl
      · have h1 : k.xp = true := hxp.mp hxT; simp [h1]
      · have h1 : k.xq = true := hxq.mp hxT; simp [h1]
    have hne_t : k.ne = true := hne_bits (by simp [hne_or])
    rw [hs'_fields.2.2.1, hbf, hne_t, hne_or]; rfl
  have hT'_cq : ∀ q, some S.qB = some q → q ∈ openNbPlane M.X T' → s'.cq = true ∨ q ∈ pre' := by
    intro q hq hnb; cases hq; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    cases hb : xp_b with
    | true => rw [hs'_fields.2.2.2.1, hb]; simp
    | false =>
      have hxT : x ∈ T := by simpa [T', hb] using hxT'
      rcases S.hqB_only_qMpB x (hT'_sub hxT') hd1 with rfl | hxpB
      · have hq_t : k.xq = true := hxq.mp hxT
        have hne_t : k.ne = true := hne_bits (by simp [hq_t])
        rw [hs'_fields.2.2.2.1, hb, hne_t, hq_t]; rfl
      · exact absurd (hxpB ▸ hsub hxT) S.hpB_fresh.1
  have hT'_cs : ∀ u, (if leave_s then S.sM else none) = some u → u ∈ openNbPlane M.X T' → s'.cs = true ∨ u ∈ pre' := by
    intro u hu hnb
    cases hL : leave_s with
    | false => simp [hL] at hu
    | true =>
      simp only [hL, ↓reduceIte] at hu
      have hRM : has_R_M = true := by rw [← S.hsM_eq, hu]; rfl
      obtain ⟨huX, hu_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
      have hxT : x ∈ T := by
        cases hb : xp_b with
        | false => simpa [T', hb] using hxT'
        | true =>
          simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
          rcases hxT' with rfl | hxT
          · exact absurd hd1 (S.hpB_no_closed.2.2.2 u hu)
          · exact hxT
      rcases (S.hsM_spec u hu).2.2.2 x (hsub hxT) hd1 with rfl | ⟨hst3, htx⟩ | huCh
      · left
        have hq_t : k.xq = true := hxq.mp hxT
        have hne_t : k.ne = true := hne_bits (by simp [hq_t])
        rw [hs'_fields.2.2.2.2, hne_t]; simp [cs_out, sM_cov, hL, hRM, hq_t]
      · left
        have ht_t : k.xt = true := (hxt x htx).mp hxT
        have hne_t : k.ne = true := hne_bits (by simp [ht_t])
        rw [hs'_fields.2.2.2.2, hne_t]; simp [cs_out, sM_cov, hL, hRM, hst3, ht_t]
      · right
        have hunbT : u ∈ openNbPlane M.X T :=
          Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd1⟩
        have huSfl : u ∈ Sfl := by unfold Sfl; simp [hL, insOpt, hu]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
  -- Neighborhood accounting:
  have hnb_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) := by
    have hsub_o : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ openNbPlane M.X T ∩ (ch_sw ∪ pre_sw) := by
      intro u hu
      rw [Finset.mem_inter, Finset.mem_union] at hu
      rcases hu.2 with huCh | huPre'
      · obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hu.1
        have hxT : x ∈ T := by
          cases hb : xp_b with
          | false => simpa [T', hb] using hxT'
          | true =>
            simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
            rcases hxT' with rfl | hxT
            · have hm : u ∈ unitNbs M.X S.pB ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hdxu⟩, huCh⟩
              rw [S.hpB_ext] at hm; cases hm
            · exact hxT
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩, Finset.mem_union_left _ huCh⟩
      · have huPre : u ∈ pre_sw := (Finset.mem_sdiff.mp huPre').1
        exact Finset.mem_inter.mpr ⟨hpre_sw_sub huPre, Finset.mem_union_right _ huPre⟩
    rw [DPRun.openNb_inter_preSwap_run] at hsub_o
    exact_mod_cast Finset.card_le_card hsub_o
  let SsPrev : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let SrCur : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let StPrev : Finset Plane := F.tPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let SsM : Finset Plane := if !leave_s then S.sM.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' ∧ u ∉ F.charged then {u} else ∅) else ∅
  let SpM : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
  let SqM : Finset Plane := if F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre' then {F.qPrev} else ∅
  have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
  have hxT_of_no_pB : ∀ u, dist S.pB u ≠ 1 → u ∈ openNbPlane M.X T' → u ∈ openNbPlane M.X T := by
    intro u hne' hnb
    obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb
    have hxT : x ∈ T := by
      cases hb : xp_b with
      | false => simpa [T', hb] using hxT'
      | true =>
        simp only [T', hb, ↓reduceIte, Finset.mem_insert] at hxT'
        rcases hxT' with rfl | hxT
        · exact absurd hdxu hne'
        · exact hxT
    exact Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
  have hSsPrev_le : (SsPrev.card : Int) ≤ if s_Mm1_op && k.cs then 1 else 0 := by
    cases hs : F.sPrev with
    | none => simp only [SsPrev, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    | some u =>
      have hop : s_Mm1_op = true := by dsimp only [s_Mm1_op]; rw [← S.hs_eq, hs]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : SsPrev = {u} := by simp [SsPrev, hs, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        have hunbT := hxT_of_no_pB u (S.hpB_no_closed.1 u hs) hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_filter.mp hnb.1).2.1⟩)
        have h1 : k.cs = true := (hcs u hs hunbT).resolve_right hu_not_pre
        simp [hop, h1]
      · have hEq : SsPrev = ∅ := by simp [SsPrev, hs, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSrCur_le : (SrCur.card : Int) ≤ if r_M_op && k.cr then 1 else 0 := by
    cases hr : F.rCur with
    | none => simp only [SrCur, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    | some u =>
      have hop : r_M_op = true := by dsimp only [r_M_op]; rw [← S.hr_eq, hr]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : SrCur = {u} := by simp [SrCur, hr, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        have hunbT := hxT_of_no_pB u (S.hpB_no_closed.2.1 u hr) hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_filter.mp hnb.1).2.1⟩)
        have h1 : k.cr = true := (hcr u hr hunbT).resolve_right hu_not_pre
        simp [hop, h1]
      · have hEq : SrCur = ∅ := by simp [SrCur, hr, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hStPrev_le : (StPrev.card : Int) ≤ if t_Mm1_ex && !k.xt && k.ct then 1 else 0 := by
    cases ht : F.tPrev with
    | none => simp only [StPrev, ht, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
    | some u =>
      have hop : t_Mm1_ex = true := by rw [← S.ht_eq, ht]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : StPrev = {u} := by simp [StPrev, ht, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        have hunbT := hxT_of_no_pB u (S.hpB_no_closed.2.2.1 u ht) hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_filter.mp hnb.1).2.1⟩)
        have hxt_f : k.xt = false := by
          cases h : k.xt with
          | false => rfl
          | true => exact absurd ((hxt u ht).mpr h) (Finset.mem_filter.mp hunbT).2.1
        have h1 : k.ct = true := (hct u ht hunbT).resolve_right hu_not_pre
        simp [hop, hxt_f, h1]
      · have hEq : StPrev = ∅ := by simp [StPrev, ht, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSsM_le : (SsM.card : Int) ≤ if s_M_close && sM_cov then 1 else 0 := by
    cases hL : leave_s with
    | true => simp [SsM, hL, s_M_close]
    | false =>
      cases hsm : S.sM with
      | none => simp only [SsM, hL, hsm, Option.elim_none, Bool.not_false, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
      | some u =>
        have hRM : has_R_M = true := by rw [← S.hsM_eq, hsm]; rfl
        by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre' ∧ u ∉ F.charged
        · have hEq : SsM = {u} := by simp [SsM, hL, hsm, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          have hunbT := hxT_of_no_pB u (S.hpB_no_closed.2.2.2 u hsm) hnb.1
          obtain ⟨_, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp hunbT
          rcases (S.hsM_spec u hsm).2.2.2 x (hsub hxT) hdxu with rfl | ⟨hst3, htx⟩ | huCh
          · have h1 : k.xq = true := hxq.mp hxT; simp [s_M_close, sM_cov, hL, hRM, h1]
          · have h1 : k.xt = true := (hxt x htx).mp hxT; simp [s_M_close, sM_cov, hL, hRM, hst3, h1]
          · exact absurd huCh hnb.2.2
        · have hEq : SsM = ∅ := by simp [SsM, hL, hsm, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSpM_le : (SpM.card : Int) ≤ if !k.xp && (k.cp || xp_b) then 1 else 0 := by
    by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
    · have hEq : SpM = {F.pPrev} := by simp [SpM, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hxp_f : k.xp = false := by
        cases h : k.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
      cases hb : xp_b with
      | true => simp [hxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hb] using hxT'
        have hpnbT : F.pPrev ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
        have h1 : k.cp = true := (hcp hpnbT).resolve_right hp_not_pre
        simp [hxp_f, h1]
    · have hEq : SpM = ∅ := by simp [SpM, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSqM_le : (SqM.card : Int) ≤ if !k.xq && (k.cq || xp_b) then 1 else 0 := by
    by_cases hnb : F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre'
    · have hEq : SqM = {F.qPrev} := by simp [SqM, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
      have hq_not_pre : F.qPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
      have hxq_f : k.xq = false := by
        cases h : k.xq with | false => rfl | true => exact absurd (hT_sub_T' (hxq.mpr h)) hq_not_T'
      cases hb : xp_b with
      | true => simp [hxq_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hb] using hxT'
        have hqnbT : F.qPrev ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
        have h1 : k.cq = true := (hcq hqnbT).resolve_right hq_not_pre
        simp [hxq_f, h1]
    · have hEq : SqM = ∅ := by simp [SqM, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪
        (SsPrev ∪ (SrCur ∪ (StPrev ∪ (SsM ∪ (SpM ∪ SqM))))) := by
    intro u hu
    rw [Finset.mem_inter, Finset.mem_union] at hu
    obtain ⟨huNb, huCh | huPre'⟩ := hu
    · by_cases hup : u ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hup⟩)
      · have hpair : u ∈ extractPbCharged F S.sM leave_s ∧ u ∉ Sfl := by
          by_cases hL : leave_s = true
          · have hs : u ∈ extractPbCharged F S.sM true \ insOpt S.sM ∅ := by
              simpa [RunExtractPbStep.nextFrontier, hL] using huCh
            simpa [Sfl, hL] using Finset.mem_sdiff.mp hs
          · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
            simp only [Sfl, hLf, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true]
            simpa [RunExtractPbStep.nextFrontier, hLf] using huCh
        obtain ⟨huCh1, huNotSfl⟩ := hpair
        unfold extractPbCharged at huCh1
        rcases Finset.mem_insert.mp huCh1 with rfl | hu1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SpM, huNb, hup]))))))
        · rcases Finset.mem_insert.mp hu1 with rfl | hu2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SqM, huNb, hup]))))))
          · rcases mem_insOpt.mp hu2 with ht | hu3
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (by simp [StPrev, ht, huNb, hup]))))
            · rcases mem_insOpt.mp hu3 with hs | hu4
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup]))
              · rcases mem_insOpt.mp hu4 with hr | hu5
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup])))
                · cases hL : leave_s with
                  | true =>
                    simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu5
                    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu5, huNotSfl⟩)⟩)
                  | false =>
                    simp only [hL, Bool.not_false, ↓reduceIte] at hu5
                    rcases mem_insOpt.mp hu5 with hsm | huOld
                    · by_cases huc : u ∈ F.charged
                      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huc, huNotSfl⟩)⟩)
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsM, hL, hsm, huNb, hup, huc])))))
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huOld, huNotSfl⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ huPre'⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) +
      (SsPrev.card : Int) + (SrCur.card : Int) + (StPrev.card : Int) +
      (SsM.card : Int) + (SpM.card : Int) + (SqM.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) (SsPrev ∪ (SrCur ∪ (StPrev ∪ (SsM ∪ (SpM ∪ SqM)))))
    have c2 := Finset.card_union_le SsPrev (SrCur ∪ (StPrev ∪ (SsM ∪ (SpM ∪ SqM))))
    have c3 := Finset.card_union_le SrCur (StPrev ∪ (SsM ∪ (SpM ∪ SqM)))
    have c4 := Finset.card_union_le StPrev (SsM ∪ (SpM ∪ SqM))
    have c5 := Finset.card_union_le SsM (SpM ∪ SqM)
    have c6 := Finset.card_union_le SpM SqM
    exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card + SsPrev.card + SrCur.card + StPrev.card + SsM.card + SpM.card + SqM.card)
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp_b then 1 else 0) := by
    cases hb : xp_b with
    | false => simp [T', hb]
    | true => simp [T', hb, Finset.card_insert_of_notMem hpB_not_T]
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, hT'_cs, fun _ h => (by cases h), ?_⟩
  have hres2 : res.2 =
      v +
      (if s_Mm1_op && k.cs then W_N else 0) +
      (if r_M_op && k.cr then W_N else 0) +
      (if s_M_close && sM_cov then W_N else 0) +
      (if t_Mm1_ex && !k.xt && k.ct then W_N else 0) +
      (if xp_b then W_S else 0) +
      (if !k.xp && (k.cp || xp_b) then W_N else 0) +
      (if !k.xq && (k.cq || xp_b) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_bound : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      (if s_Mm1_op && k.cs then (1 : Int) else 0) +
      (if r_M_op && k.cr then 1 else 0) +
      (if s_M_close && sM_cov then 1 else 0) +
      (if t_Mm1_ex && !k.xt && k.ct then 1 else 0) +
      (if !k.xp && (k.cp || xp_b) then 1 else 0) +
      (if !k.xq && (k.cq || xp_b) then 1 else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_bound hWN
  rw [bool_if_mul (s_Mm1_op && k.cs) W_N,
      bool_if_mul (r_M_op && k.cr) W_N,
      bool_if_mul (s_M_close && sM_cov) W_N,
      bool_if_mul (t_Mm1_ex && !k.xt && k.ct) W_N,
      bool_if_mul xp_b W_S,
      bool_if_mul (!k.xp && (k.cp || xp_b)) W_N,
      bool_if_mul (!k.xq && (k.cq || xp_b)) W_N]
  linarith

/-- Geometric soundness of `stepPbToEnd` with `preSet` swap (`Sw ⊆ F.charged` moved into `preSet`). -/
theorem SoundDP13.stepPbToEnd_preSet {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (pEnd qB : Plane) (Sw : Finset Plane) (hSw_sub : Sw ⊆ F.charged) (end_ext : Nat)
    (hqCur : F.qCur = some qB)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ F.proc) (hpE_not_ch : pEnd ∉ F.charged)
    (hpE_ne_qB : pEnd ≠ qB)
    (hpE_ne_sM : ∀ u, F.sCur = some u → u ≠ pEnd)
    (hpE_only_pB : ∀ x ∈ F.proc, dist x pEnd = 1 → x = F.pCur)
    (hpE_ext : (unitNbs M.X pEnd ∩ (F.charged \ Sw)).card ≤ end_ext)
    (hpE_no_sM : ∀ u, F.sCur = some u → dist pEnd u ≠ 1)
    (hd : SoundDP13 F d) :
    SoundDP13
      { proc := insert pEnd F.proc
        hproc_sub := Finset.insert_subset hpE_X F.hproc_sub
        charged := insert F.pCur (F.charged \ Sw)
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.sdiff_subset.trans F.hcharged_sub)
        pCur := pEnd
        hp_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ F.hp_mem), fun h => hpE_not_ch (Finset.mem_sdiff.mp h).1⟩
        qCur := some qB
        sCur := F.sCur
        hq_sub := fun q hq => by
          cases hq
          have hqb := F.hq_sub qB hqCur
          refine ⟨hqb.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, hqb.2.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hqb.2.1 (h ▸ F.hp_mem), fun h => hqb.2.2 (Finset.mem_sdiff.mp h).1⟩
        hs_sub := fun u hu => by
          have hs := F.hs_sub u hu
          refine ⟨hs.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hs.2.1 (h ▸ F.hp_mem), fun h => hs.2.2 (Finset.mem_sdiff.mp h).1⟩
        hqs_ne := fun q u hq hu => by cases hq; exact F.hqs_ne qB u hqCur hu
        preSet := Sw }
      (DPBridge.stepPbToEnd end_ext d) := by
  classical
  intro s' hgt
  rw [DPBridge.stepPbToEnd, DP13.get_ofFn] at hgt ⊢
  set evalSB : State13 × Bool → Int := fun sb =>
    let (t, sc) := stepPbToEndEdge sb.1 (d.get sb.1) end_ext sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp_end⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt ⊢
  dsimp only [evalSB] at hgt ⊢
  set res := stepPbToEndEdge s (d.get s) end_ext xp_end with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : (d.get s ≤ NEG || (s.xp && xp_end)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, stepPbToEndEdge, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
  have hv_gt : NEG < d.get s := lt_of_not_ge hguard.1
  have hno_adj : (s.xp && xp_end) = false := hguard.2
  obtain ⟨T, preRaw, hsub, hpreRaw, hind, hneT, hxp, hcpRaw, hcqRaw, hcsRaw, _, hscRaw⟩ := hd s hv_gt
  let ch0 : Finset Plane := F.charged \ Sw
  let pre : Finset Plane := preRaw ∪ (openNbPlane M.X T ∩ Sw)
  have hpre : pre ⊆ openNbPlane M.X T := Finset.union_subset hpreRaw Finset.inter_subset_left
  have hcp : F.pCur ∈ openNbPlane M.X T → s.cp = true ∨ F.pCur ∈ pre :=
    fun h => (hcpRaw h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hcq : ∀ q, F.qCur = some q → q ∈ openNbPlane M.X T → s.cq = true ∨ q ∈ pre :=
    fun q hq h => (hcqRaw q hq h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hcs : ∀ u, F.sCur = some u → u ∈ openNbPlane M.X T → s.cs = true ∨ u ∈ pre :=
    fun u hu h => (hcsRaw u hu h).imp id (fun hp => Finset.mem_union_left _ hp)
  have hsc_eq_nb : openNbPlane M.X T ∩ (ch0 ∪ pre) = openNbPlane M.X T ∩ (F.charged ∪ preRaw) := by
    ext v; simp only [ch0, pre, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, (⟨hc, _⟩ | hp | ⟨_, hw⟩)⟩
      · exact ⟨hv, Or.inl hc⟩
      · exact ⟨hv, Or.inr hp⟩
      · exact ⟨hv, Or.inl (hSw_sub hw)⟩
    · rintro ⟨hv, hc | hp⟩
      · by_cases hw : v ∈ Sw
        · exact ⟨hv, Or.inr (Or.inr ⟨hv, hw⟩)⟩
        · exact ⟨hv, Or.inl ⟨hc, hw⟩⟩
      · exact ⟨hv, Or.inr (Or.inl hp)⟩
  have hsc : d.get s ≤ W_S * (T.card : Int) + W_N * ((openNbPlane M.X T ∩ (ch0 ∪ pre)).card : Int) := by
    rw [hsc_eq_nb]; exact hscRaw
  have hpE_not_T : pEnd ∉ T := fun h => hpE_not_proc (hsub h)
  have hres_eq :
      res =
        (let sc2 : Int := d.get s + (if xp_end then W_S + (end_ext : Int) * W_N else 0) +
           (if !s.xp && (s.cp || xp_end) then W_N else 0)
         let t' : State13 := if !(s.ne || xp_end) then .empty else if xp_end then .on true s.cs else .off s.xp s.cq s.cs
         (t', sc2)) := by
    have hgf : (decide (d.get s ≤ NEG) || (s.xp && xp_end)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact hguard
    simp only [hres_def, stepPbToEndEdge, hgf, Bool.false_eq_true, ↓reduceIte]
  let T' : Finset Plane := if xp_end then insert pEnd T else T
  let pre' : Finset Plane := pre \ T'
  have hT_sub_T' : T ⊆ T' := by cases hx : xp_end <;> simp [T', hx, Finset.subset_insert]
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro u hu; rw [Finset.mem_sdiff] at hu
    obtain ⟨huX, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp (hpre hu.1)
    exact Finset.mem_filter.mpr ⟨huX, hu.2, x, hT_sub_T' hxT, hdxu⟩
  have hT'_sub : T' ⊆ insert pEnd F.proc := by
    cases xp_end with
    | false => exact hsub.trans (Finset.subset_insert _ _)
    | true => exact Finset.insert_subset_insert pEnd hsub
  have hT'_ind : IsIndepPlane T' := by
    cases hx : xp_end with
    | false => simpa [T', hx] using hind
    | true =>
      have hsxp_f : s.xp = false := by rw [hx, Bool.and_true] at hno_adj; exact hno_adj
      have hp_not_T : F.pCur ∉ T := fun h => by have := hxp.mp h; simp [hsxp_f] at this
      intro x hx1 y hy1 hxy hd1
      simp only [T', hx, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hx1 hy1
      rcases hx1 with rfl | hxT <;> rcases hy1 with rfl | hyT
      · exact hxy rfl
      · exact hp_not_T ((hpE_only_pB y (hsub hyT) (by rw [dist_comm]; exact hd1)) ▸ hyT)
      · exact hp_not_T ((hpE_only_pB x (hsub hxT) hd1) ▸ hxT)
      · exact hind hxT hyT hxy hd1
  have hs'_fields :
      (s'.ne = (s.ne || xp_end)) ∧
      (s'.xp = xp_end) ∧
      (s'.cp = if xp_end then false else if s.ne then s.xp else false) ∧
      (s'.cq = if !(s.ne || xp_end) then false else if xp_end then true else s.cq) ∧
      (s'.cs = if !(s.ne || xp_end) then false else s.cs) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases hne_b : s.ne <;> cases hx : xp_end <;> simp [State13.ne, State13.xp, State13.cp, State13.cq, State13.cs]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro h; rw [hs'_fields.1] at h
    cases hx : xp_end with
    | true => simp [T', hx]
    | false => rw [hx, Bool.or_false] at h; simpa [T', hx] using hneT h
  have hT'_xp : pEnd ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1]; cases hx : xp_end <;> simp [T', hx, hpE_not_T]
  have hT'_cp : pEnd ∈ openNbPlane M.X T' → s'.cp = true ∨ pEnd ∈ pre' := by
    intro hnb; left
    obtain ⟨_, hpE_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    have hxf : xp_end = false := by
      cases hx : xp_end with | false => rfl | true => exact absurd (by simp [T', hx]) hpE_not_T'
    have hxT : x ∈ T := by simpa [T', hxf] using hxT'
    have hsxp_t : s.xp = true := hxp.mp ((hpE_only_pB x (hsub hxT) hd1) ▸ hxT)
    have hsne_t : s.ne = true := by cases s <;> simp_all [State13.xp, State13.ne]
    rw [hs'_fields.2.2.1, hxf, hsne_t, hsxp_t]; rfl
  have hT'_cq : ∀ q, some qB = some q → q ∈ openNbPlane M.X T' → s'.cq = true ∨ q ∈ pre' := by
    intro q hq hnb; cases hq
    cases hx : xp_end with
    | true => left; rw [hs'_fields.2.2.2.1, hx]; simp
    | false =>
      have hnbT : qB ∈ openNbPlane M.X T := by simpa [T', hx] using hnb
      rcases hcq qB hqCur hnbT with hscqt | hqpre
      · left
        have hsne_t : s.ne = true := by cases s <;> simp_all [State13.cq, State13.ne]
        rw [hs'_fields.2.2.2.1, hx, hsne_t, hscqt]; rfl
      · right; exact Finset.mem_sdiff.mpr ⟨hqpre, (Finset.mem_filter.mp hnb).2.1⟩
  have hT'_cs : ∀ u, F.sCur = some u → u ∈ openNbPlane M.X T' → s'.cs = true ∨ u ∈ pre' := by
    intro u hu hnb
    obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb
    have hxT : x ∈ T := by
      cases hx : xp_end with
      | false => simpa [T', hx] using hxT'
      | true =>
        simp only [T', hx, ↓reduceIte, Finset.mem_insert] at hxT'
        rcases hxT' with rfl | hxT
        · exact absurd hdxu (hpE_no_sM u hu)
        · exact hxT
    have hunbT : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
    rcases hcs u hu hunbT with hscst | hupre
    · left
      have hsne_t : s.ne = true := by cases s <;> simp_all [State13.cs, State13.ne]
      rw [hs'_fields.2.2.2.2, hsne_t, hscst]; rfl
    · right; exact Finset.mem_sdiff.mpr ⟨hupre, hu_not_T'⟩
  let C0 : Finset Plane := openNbPlane M.X T ∩ (ch0 ∪ pre)
  let EpE : Finset Plane := if xp_end then unitNbs M.X pEnd ∩ ch0 else ∅
  let Sp : Finset Plane := if F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre' then {F.pCur} else ∅
  have hsub_ch : openNbPlane M.X T' ∩ (insert F.pCur ch0 ∪ pre') ⊆ C0 ∪ (EpE ∪ Sp) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvp).1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
      · rcases Finset.mem_insert.mp hvCh with rfl | hvOld
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Sp, hvNb, hvp]))
        · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
          cases hx : xp_end with
          | false =>
            have hxT : x ∈ T := by simpa [T', hx] using hxT'
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
          | true =>
            simp only [T', hx, ↓reduceIte, Finset.mem_insert] at hxT'
            rcases hxT' with rfl | hxT
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                simp only [EpE, hx, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                exact ⟨⟨hvX, hdxv⟩, hvOld⟩))
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
    · have hvPre : v ∈ pre := (Finset.mem_sdiff.mp hvPre').1
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvPre, Finset.mem_union_right _ hvPre⟩)
  have hSp_le : (Sp.card : Int) ≤ if !s.xp && (s.cp || xp_end) then 1 else 0 := by
    by_cases hpnb : F.pCur ∈ openNbPlane M.X T' ∧ F.pCur ∉ pre'
    · have hSp_eq : Sp = {F.pCur} := by simp [Sp, hpnb]
      rw [hSp_eq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hpnb.1
      have hp_not_pre : F.pCur ∉ pre := fun h => hpnb.2 (Finset.mem_sdiff.mpr ⟨h, hp_not_T'⟩)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
      cases hx : xp_end with
      | true => simp [hsxp_f]
      | false =>
        have hxT : x ∈ T := by simpa [T', hx] using hxT'
        have hpnbT : F.pCur ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
        simp [hsxp_f, (hcp hpnbT).resolve_right hp_not_pre]
    · simp only [Sp, hpnb, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
      cases (!s.xp && (s.cp || xp_end)) <;> decide
  have hEpE_le : (EpE.card : Int) ≤ if xp_end then (end_ext : Int) else 0 := by
    cases hx : xp_end <;> simp [EpE, hx]; exact_mod_cast hpE_ext
  have hcard_tot : ((openNbPlane M.X T' ∩ (insert F.pCur ch0 ∪ pre')).card : Int) ≤
      (C0.card : Int) + (if xp_end then (end_ext : Int) else 0) + (if !s.xp && (s.cp || xp_end) then 1 else 0) := by
    have c1 := Finset.card_le_card hsub_ch
    have c2 := Finset.card_union_le C0 (EpE ∪ Sp)
    have c3 := Finset.card_union_le EpE Sp
    have hci : ((openNbPlane M.X T' ∩ (insert F.pCur ch0 ∪ pre')).card : Int) ≤
        (C0.card : Int) + (EpE.card : Int) + (Sp.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (insert F.pCur ch0 ∪ pre')).card ≤
        C0.card + EpE.card + Sp.card)
    linarith
  have hT'_card : (T'.card : Int) = (T.card : Int) + (if xp_end then 1 else 0) := by
    cases hx : xp_end with
    | false => simp [T', hx]
    | true => simp [T', hx, Finset.card_insert_of_notMem hpE_not_T]
  have hT'_erase : T'.erase pEnd = T := by
    cases hx : xp_end with
    | false => simpa [T', hx] using Finset.erase_eq_of_notMem hpE_not_T
    | true => simp [T', hx, Finset.erase_insert hpE_not_T]
  have hpreSet' : ∀ w ∈ Sw, w ∈ openNbPlane M.X (T'.erase pEnd) → w ∈ pre' := by
    intro w hw hwnb
    rw [hT'_erase] at hwnb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwnb, hw⟩), ?_⟩
    have hw_not_T : w ∉ T := (Finset.mem_filter.mp hwnb).2.1
    cases hx : xp_end with
    | false => simpa [T', hx] using hw_not_T
    | true =>
      simp only [T', hx, ↓reduceIte, Finset.mem_insert, not_or]
      exact ⟨fun h => hpE_not_ch (h ▸ hSw_sub hw), hw_not_T⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq, hT'_cs, hpreSet', ?_⟩
  have hres2 : res.2 =
      d.get s + (if xp_end then W_S + (end_ext : Int) * W_N else 0) +
      (if !s.xp && (s.cp || xp_end) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [Frontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hcard_tot hWN
  have h1 : (if xp_end then W_S + (end_ext : Int) * W_N else 0) =
      W_S * (if xp_end then (1 : Int) else 0) + W_N * (if xp_end then (end_ext : Int) else 0) := by
    cases xp_end <;> simp [mul_comm]
  rw [h1, bool_if_mul (!s.xp && (s.cp || xp_end)) W_N]
  linarith

/-- Geometric soundness of `stepPbToEnd`: steps across `pEnd = p_{M+2}[3, end_ext]` preserving
`qCur` (merged apex) AND `sCur` (for `keep_s`!). (`Sw = ∅` special case of `stepPbToEnd_preSet`). -/
theorem SoundDP13.stepPbToEnd {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (pEnd qB : Plane) (end_ext : Nat)
    (hqCur : F.qCur = some qB)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ F.proc) (hpE_not_ch : pEnd ∉ F.charged)
    (hpE_ne_qB : pEnd ≠ qB)
    (hpE_ne_sM : ∀ u, F.sCur = some u → u ≠ pEnd)
    (hpE_only_pB : ∀ x ∈ F.proc, dist x pEnd = 1 → x = F.pCur)
    (hpE_ext : (unitNbs M.X pEnd ∩ F.charged).card ≤ end_ext)
    (hpE_no_sM : ∀ u, F.sCur = some u → dist pEnd u ≠ 1)
    (hd : SoundDP13 F d) :
    SoundDP13
      { proc := insert pEnd F.proc
        hproc_sub := Finset.insert_subset hpE_X F.hproc_sub
        charged := insert F.pCur F.charged
        hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) F.hcharged_sub
        pCur := pEnd
        hp_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ F.hp_mem), hpE_not_ch⟩
        qCur := some qB
        sCur := F.sCur
        hq_sub := fun q hq => by
          cases hq
          have hqb := F.hq_sub qB hqCur
          refine ⟨hqb.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, hqb.2.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hqb.2.1 (h ▸ F.hp_mem), hqb.2.2⟩
        hs_sub := fun u hu => by
          have hs := F.hs_sub u hu
          refine ⟨hs.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hs.2.1 (h ▸ F.hp_mem), hs.2.2⟩
        hqs_ne := fun q u hq hu => by cases hq; exact F.hqs_ne qB u hqCur hu }
      (DPBridge.stepPbToEnd end_ext d) := by
  have h := SoundDP13.stepPbToEnd_preSet pEnd qB ∅ (Finset.empty_subset _) end_ext hqCur hpE_X
    hpE_not_proc hpE_not_ch hpE_ne_qB hpE_ne_sM hpE_only_pB (by simpa using hpE_ext) hpE_no_sM hd
  simpa only [Finset.sdiff_empty] using h

/-- Full geometric soundness of `extractRunToFrontier` with `preSet` swap (`Sw ⊆ S.nextFrontier.charged`). -/
theorem SoundDP13.extractRunToFrontier_preSet {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat} {d : DP10}
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (pEnd : Plane) (Sw : Finset Plane) (hSw_sub : Sw ⊆ S.nextFrontier.charged)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ S.nextFrontier.proc)
    (hpE_not_ch : pEnd ∉ S.nextFrontier.charged)
    (hpE_ne_qB : pEnd ≠ S.qB)
    (hpE_ne_sM : ∀ u, S.nextFrontier.sCur = some u → u ≠ pEnd)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpE_ext : (unitNbs M.X pEnd ∩ (S.nextFrontier.charged \ Sw)).card ≤ end_ext)
    (hpE_no_sM : ∀ u, S.nextFrontier.sCur = some u → dist pEnd u ≠ 1)
    (hd : SoundDP10 F d) :
    SoundDP13
      { proc := insert pEnd S.nextFrontier.proc
        hproc_sub := Finset.insert_subset hpE_X S.nextFrontier.hproc_sub
        charged := insert S.pB (S.nextFrontier.charged \ Sw)
        hcharged_sub := Finset.insert_subset (S.nextFrontier.hproc_sub S.nextFrontier.hp_mem) (Finset.sdiff_subset.trans S.nextFrontier.hcharged_sub)
        pCur := pEnd
        hp_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), fun h => hpE_not_ch (Finset.mem_sdiff.mp h).1⟩
        qCur := some S.qB
        sCur := S.nextFrontier.sCur
        hq_sub := fun q hq => by
          cases hq
          refine ⟨S.hqB_X, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, S.hqB_fresh.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), fun h => (S.nextFrontier.hq_sub S.qB rfl).2.2 (Finset.mem_sdiff.mp h).1⟩
        hs_sub := fun u hu => by
          have hs := S.nextFrontier.hs_sub u hu
          refine ⟨hs.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hs.2.1 (h ▸ S.nextFrontier.hp_mem), fun h => hs.2.2 (Finset.mem_sdiff.mp h).1⟩
        hqs_ne := fun q u hq hu => S.nextFrontier.hqs_ne q u hq hu
        preSet := Sw }
      (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d) := by
  exact SoundDP13.stepPbToEnd_preSet pEnd S.qB Sw hSw_sub end_ext rfl hpE_X hpE_not_proc hpE_not_ch hpE_ne_qB
    hpE_ne_sM hpE_only_pB hpE_ext hpE_no_sM (SoundDP13.extractRunToPb S hd)

/-- Full geometric soundness of `extractRunToFrontier` (`_extract_run_end5`, phases 1 + 2):
composes `SoundDP13.extractRunToPb` with `SoundDP13.stepPbToEnd` at `pEnd = p_{M+2}[3, end_ext]`! -/
theorem SoundDP13.extractRunToFrontier {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat} {d : DP10}
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (pEnd : Plane)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ S.nextFrontier.proc)
    (hpE_not_ch : pEnd ∉ S.nextFrontier.charged)
    (hpE_ne_qB : pEnd ≠ S.qB)
    (hpE_ne_sM : ∀ u, S.nextFrontier.sCur = some u → u ≠ pEnd)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpE_ext : (unitNbs M.X pEnd ∩ S.nextFrontier.charged).card ≤ end_ext)
    (hpE_no_sM : ∀ u, S.nextFrontier.sCur = some u → dist pEnd u ≠ 1)
    (hd : SoundDP10 F d) :
    SoundDP13
      { proc := insert pEnd S.nextFrontier.proc
        hproc_sub := Finset.insert_subset hpE_X S.nextFrontier.hproc_sub
        charged := insert S.pB S.nextFrontier.charged
        hcharged_sub := Finset.insert_subset (S.nextFrontier.hproc_sub S.nextFrontier.hp_mem) S.nextFrontier.hcharged_sub
        pCur := pEnd
        hp_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
        qCur := some S.qB
        sCur := S.nextFrontier.sCur
        hq_sub := fun q hq => by
          cases hq
          refine ⟨S.hqB_X, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, S.hqB_fresh.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), (S.nextFrontier.hq_sub S.qB rfl).2.2⟩
        hs_sub := fun u hu => by
          have hs := S.nextFrontier.hs_sub u hu
          refine ⟨hs.1, ?_, ?_⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hs.2.1 (h ▸ S.nextFrontier.hp_mem), hs.2.2⟩
        hqs_ne := fun q u hq hu => S.nextFrontier.hqs_ne q u hq hu }
      (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d) := by
  exact SoundDP13.stepPbToEnd pEnd S.qB end_ext rfl hpE_X hpE_not_proc hpE_not_ch hpE_ne_qB
    hpE_ne_sM hpE_only_pB hpE_ext hpE_no_sM (SoundDP13.extractRunToPb S hd)

/-! ## Section 4: `extractRunToM1In` (`_extract_run_end_v7`, `out_mode = "m1_sel"`) & Soundness -/

/-- Branch B (`xq_{a-1} = true`) score of `_extract_run_end_v7` (`out_mode = "m1_sel"`):
selecting `q_{a-1} = q_b` forces `xp_b = xp_end = 0`, requires `!st_M_is_3 && !k.xq`,
and charges `4 * W_N` (`2 * W_N` for `s_M + ext(q_{a-1})`, `+ W_N` for `q_M`, `+ W_N` for `p_b`). -/
def extractRunM1BranchBScore (M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 : Bool) (d : DP10) : Int :=
  if st_M_is_3 then NEG
  else
    d.foldl (fun acc kv =>
      let k := kv.1; let v := kv.2
      if v ≤ NEG || k.xq then acc
      else
        let s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
        let r_M_op : Bool := has_L_M && !t_Mm1_ex
        let sc_b : Int :=
          v +
          (if s_Mm1_op && k.cs then W_N else 0) +
          (if r_M_op && k.cr then W_N else 0) +
          (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
        let sc_q : Int := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
        max acc sc_q) NEG

/-- Pure-kernel mirror of `_extract_run_end_v7` (`out_mode = "m1_sel"`, `end_ext = 0`). -/
def extractRunToM1In (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool) (d : DP10) : DP13 :=
  let dA := extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d
  let scB := extractRunM1BranchBScore M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 d
  DP13.ofFn fun s' =>
    if s' == .off true true true then max (dA.get s') scB else dA.get s'

private lemma stepPbToEnd_cs_false {d : DP13} {end_ext : Nat} {s' : State13}
    (hcs : ∀ s, NEG < d.get s → s.cs = false)
    (hgt : NEG < (stepPbToEnd end_ext d).get s') :
    s'.cs = false := by
  rw [stepPbToEnd, DP13.get_ofFn] at hgt
  set evalSB : State13 × Bool → Int := fun sb =>
    let (t, sc) := stepPbToEndEdge sb.1 (d.get sb.1) end_ext sb.2
    if t == s' then sc else NEG
  obtain ⟨⟨s, xp_n⟩, _, hsb_eq⟩ := exists_eq_foldl_max_of_gt DP13.stateBoolPairs evalSB NEG hgt
  rw [← hsb_eq] at hgt
  dsimp only [evalSB] at hgt
  set res := stepPbToEndEdge s (d.get s) end_ext xp_n with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt
  have hv_gt : NEG < d.get s := by
    by_contra hle; push Not at hle
    have : res.2 = NEG := by simp [hres_def, stepPbToEndEdge, hle]
    rw [this] at hgt; exact absurd hgt (lt_irrefl _)
  have hguard : (d.get s ≤ NEG || (s.xp && xp_n)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have : res.2 = NEG := by simp [hres_def, stepPbToEndEdge, ht]
    rw [this] at hgt; exact absurd hgt (lt_irrefl _)
  have hscf : s.cs = false := hcs s hv_gt
  have hres1 : res.1 =
      if !(s.ne || xp_n) then .empty
      else if xp_n then .on true s.cs
      else .off s.xp s.cq s.cs := by
    simp [hres_def, stepPbToEndEdge, hguard]
  rw [← hs'_eq, hres1, hscf]
  cases (s.ne || xp_n) <;> cases xp_n <;> rfl

/-- Full geometric soundness of `extractRunToM1In` (`_extract_run_end_v7`, `out_mode = "m1_sel"`). -/
theorem SoundM1In.extractRunToM1In {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool} {d : DP10}
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false)
    (pEnd : Plane)
    (hpE_X : pEnd ∈ M.X) (hpE_not_proc : pEnd ∉ S.nextFrontier.proc)
    (hpE_not_ch : pEnd ∉ S.nextFrontier.charged)
    (hpE_ne_qB : pEnd ≠ S.qB)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x pEnd = 1 → x = S.pB)
    (hpE_ext : unitNbs M.X pEnd ∩ S.nextFrontier.charged = ∅)
    -- Branch B (`xq_{a-1} = true`) geometric conditions on `S.qB = q_{a-1}`:
    (hqB_only_qM : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (_hqB_dist_pE : dist S.qB pEnd = 1)
    (hqB_no_closed :
      (∀ s, F.sPrev = some s → dist S.qB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist S.qB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist S.qB t ≠ 1))
    (hqB_sM_adj : st_M_is_3 = false → ∀ sm, S.sM = some sm → dist S.qB sm = 1)
    (hqB_ext_sM : st_M_is_3 = false → (unitNbs M.X S.qB ∩ insOpt S.sM F.charged).card ≤ 2)
    (hd : SoundDP10 F d) :
    SoundM1In
      { proc := insert S.qB (insert pEnd S.nextFrontier.proc)
        hproc_sub := Finset.insert_subset S.hqB_X (Finset.insert_subset hpE_X S.nextFrontier.hproc_sub)
        charged := insert S.pB S.nextFrontier.charged
        hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
        pCur := pEnd
        qSel := S.qB
        hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        hq_mem := Finset.mem_insert_self _ _
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
        hq_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
        hqp_ne := hpE_ne_qB.symm }
      (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 d) := by
  classical
  have hA := SoundDP13.extractRunToFrontier S pEnd hpE_X hpE_not_proc hpE_not_ch hpE_ne_qB
    (fun _ h => by cases h)
    hpE_only_pB (show (unitNbs M.X pEnd ∩ S.nextFrontier.charged).card ≤ 0 by rw [hpE_ext]; simp)
    (fun _ h => by cases h) hd
  set dA := extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false 0 d
  set scB := extractRunM1BranchBScore M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 d
  have hA_to_M1 : ∀ s', NEG < dA.get s' →
      ({ proc := insert S.qB (insert pEnd S.nextFrontier.proc)
         hproc_sub := Finset.insert_subset S.hqB_X (Finset.insert_subset hpE_X S.nextFrontier.hproc_sub)
         charged := insert S.pB S.nextFrontier.charged
         hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
         pCur := pEnd
         qSel := S.qB
         hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
         hq_mem := Finset.mem_insert_self _ _
         hp_not_ch := by
           rw [Finset.mem_insert]; push Not
           exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
         hq_not_ch := by
           rw [Finset.mem_insert]; push Not
           exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
         hqp_ne := hpE_ne_qB.symm } : M1InFrontier M).Realizes s' (dA.get s') := by
    intro s' hgtA
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, _, _, hsc⟩ := hA s' hgtA
    have hcs_f : s'.cs = false := stepPbToEnd_cs_false (fun s hs => extractRunToPb_cs_false hs) hgtA
    have hqB_not_T : S.qB ∉ T := by
      intro hmem
      rcases Finset.mem_insert.mp (hsub hmem) with heq | hmem2
      · exact hpE_ne_qB heq.symm
      · exact S.hqB_fresh.1 hmem2
    refine ⟨T, pre, hsub.trans (Finset.subset_insert _ _), hpre, hind, hne, hxp, hcp,
      by simp [hqB_not_T, hcs_f], hcq S.qB rfl, hsc⟩
  intro s' hgt
  rw [DPBridge.extractRunToM1In, DP13.get_ofFn] at hgt ⊢
  change NEG < (if s' == .off true true true then max (dA.get s') scB else dA.get s') at hgt
  by_cases hst : (s' == .off true true true) = true
  · simp only [hst, ↓reduceIte] at hgt ⊢
    rcases le_total (dA.get s') scB with hle | hle
    · rw [max_eq_right hle] at hgt ⊢
      have hs'_eq : s' = .off true true true := eq_of_beq hst
      subst hs'_eq
      -- Branch B witness `T' = insert S.qB T`!
      dsimp only [scB, extractRunM1BranchBScore] at hgt ⊢
      by_cases h3t : st_M_is_3 = true
      · simp [h3t] at hgt
      · have h3 : st_M_is_3 = false := Bool.eq_false_iff.mpr h3t
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
        set s_Mm1_op : Bool := M_ge_2 && has_R_Mm1 && !t_Mm1_ex
        set r_M_op : Bool := has_L_M && !t_Mm1_ex
        let evalKV : State10 × Int → Int := fun kv =>
          let k := kv.1; let v := kv.2
          if v ≤ NEG || k.xq then NEG
          else
            v + (if s_Mm1_op && k.cs then W_N else 0) +
            (if r_M_op && k.cr then W_N else 0) +
            (if t_Mm1_ex && !k.xt && k.ct then W_N else 0) +
            W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
        have hfold_b :
            d.foldl (fun acc kv =>
              let k := kv.1; let v := kv.2
              if v ≤ NEG || k.xq then acc
              else
                let sc_b := v + (if s_Mm1_op && k.cs then W_N else 0) +
                  (if r_M_op && k.cr then W_N else 0) +
                  (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
                let sc_q := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
                max acc sc_q) NEG =
            d.foldl (fun acc kv => max acc (evalKV kv)) NEG := by
          have hgen : ∀ (xs : List (State10 × Int)) (a : Int), NEG ≤ a →
              xs.foldl (fun acc kv =>
                let k := kv.1; let v := kv.2
                if v ≤ NEG || k.xq then acc
                else
                  let sc_b := v + (if s_Mm1_op && k.cs then W_N else 0) +
                    (if r_M_op && k.cr then W_N else 0) +
                    (if t_Mm1_ex && !k.xt && k.ct then W_N else 0)
                  let sc_q := sc_b + W_S + 4 * W_N + (if !k.xp && k.cp then W_N else 0)
                  max acc sc_q) a =
              xs.foldl (fun acc kv => max acc (evalKV kv)) a := by
            intro xs; induction xs with
            | nil => intro a _; rfl
            | cons hd tl ih =>
              intro a ha; simp only [List.foldl_cons]
              by_cases hg : (hd.2 ≤ NEG || hd.1.xq) = true
              · have h1 : evalKV hd = NEG := by dsimp only [evalKV]; rw [hg]; rfl
                simp only [hg, ↓reduceIte, h1, max_eq_left ha]
                exact ih a ha
              · have hgf : (hd.2 ≤ NEG || hd.1.xq) = false := Bool.eq_false_iff.mpr hg
                simp only [hgf, Bool.false_eq_true, ↓reduceIte, evalKV]
                exact ih _ (le_trans ha (le_max_left _ _))
          exact hgen d NEG (le_refl _)
        rw [hfold_b] at hgt ⊢
        obtain ⟨⟨k, v⟩, hkv, hkv_eq⟩ := exists_eq_foldl_max_of_gt d evalKV NEG hgt
        rw [← hkv_eq] at hgt ⊢
        dsimp only [evalKV] at hgt ⊢
        have hguard : (v ≤ NEG || k.xq) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hgt
        simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
        obtain ⟨hv_not_le, hxq_f⟩ := hguard
        have hv_gt : NEG < v := lt_of_not_ge hv_not_le
        obtain ⟨T, pre, hsub, hpre, hind, _, _, hxp, hxq, hxt, hcp, _, hct, hcs, hcr, _, hsc⟩ := hd (k, v) hkv hv_gt
        let T' : Finset Plane := insert S.qB T
        let pre' : Finset Plane := pre \ T'
        have hqB_not_Fproc : S.qB ∉ F.proc := fun h => S.hqB_fresh.1 (Finset.mem_insert_of_mem h)
        have hqB_not_T : S.qB ∉ T := fun h => hqB_not_Fproc (hsub h)
        have hT_sub_T' : T ⊆ T' := Finset.subset_insert _ _
        have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
          intro u hu; rw [Finset.mem_sdiff] at hu
          obtain ⟨huX, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp (hpre hu.1)
          exact Finset.mem_filter.mpr ⟨huX, hu.2, x, hT_sub_T' hxT, hdxu⟩
        have hT'_sub : T' ⊆ insert S.qB (insert pEnd S.nextFrontier.proc) :=
          Finset.insert_subset_insert S.qB (hsub.trans (fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          simp only [T', Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
          · exact hxy rfl
          · have hyq := hqB_only_qM y (hsub hyT) (by rw [dist_comm]; exact hd1)
            have := hxq.mp (hyq ▸ hyT); simp [hxq_f] at this
          · have hxq' := hqB_only_qM x (hsub hxT) hd1
            have := hxq.mp (hxq' ▸ hxT); simp [hxq_f] at this
          · exact hind hxT hyT hxy hd1
        have hpE_not_T' : pEnd ∉ T' := by
          rw [Finset.mem_insert]; push Not
          exact ⟨hpE_ne_qB, fun h => hpE_not_proc (Finset.mem_insert_of_mem (hsub h))⟩
        have hxT_of_no_qB : ∀ u, dist S.qB u ≠ 1 → u ∈ openNbPlane M.X T' → u ∈ openNbPlane M.X T := by
          intro u hne' hnb
          obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb
          rcases Finset.mem_insert.mp hxT' with rfl | hxT
          · exact absurd hdxu hne'
          · exact Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let EqB : Finset Plane := unitNbs M.X S.qB ∩ insOpt S.sM F.charged
        let SsPrev : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let SrCur : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let StPrev : Finset Plane := F.tPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let SpM : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hSsPrev_le : (SsPrev.card : Int) ≤ if s_Mm1_op && k.cs then 1 else 0 := by
          cases hs : F.sPrev with
          | none => simp only [SsPrev, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : s_Mm1_op = true := by dsimp only [s_Mm1_op]; rw [← S.hs_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SsPrev = {u} := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hunbT := hxT_of_no_qB u (hqB_no_closed.1 u hs) hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
              have h1 : k.cs = true := (hcs u hs hunbT).resolve_right hu_not_pre
              simp [hop, h1]
            · have hEq : SsPrev = ∅ := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSrCur_le : (SrCur.card : Int) ≤ if r_M_op && k.cr then 1 else 0 := by
          cases hr : F.rCur with
          | none => simp only [SrCur, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : r_M_op = true := by dsimp only [r_M_op]; rw [← S.hr_eq, hr]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SrCur = {u} := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hunbT := hxT_of_no_qB u (hqB_no_closed.2.1 u hr) hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
              have h1 : k.cr = true := (hcr u hr hunbT).resolve_right hu_not_pre
              simp [hop, h1]
            · have hEq : SrCur = ∅ := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hStPrev_le : (StPrev.card : Int) ≤ if t_Mm1_ex && !k.xt && k.ct then 1 else 0 := by
          cases ht : F.tPrev with
          | none => simp only [StPrev, ht, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : t_Mm1_ex = true := by rw [← S.ht_eq, ht]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : StPrev = {u} := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hunbT := hxT_of_no_qB u (hqB_no_closed.2.2 u ht) hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
              have hxt_f : k.xt = false := by
                cases h : k.xt with
                | false => rfl
                | true => exact absurd ((hxt u ht).mpr h) (Finset.mem_filter.mp hunbT).2.1
              have h1 : k.ct = true := (hct u ht hunbT).resolve_right hu_not_pre
              simp [hop, hxt_f, h1]
            · have hEq : StPrev = ∅ := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSpM_le : (SpM.card : Int) ≤ if !k.xp && k.cp then 1 else 0 := by
          by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
          · have hEq : SpM = {F.pPrev} := by simp [SpM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            have hp_not_qB : dist S.qB F.pPrev ≠ 1 := fun hd1 =>
              F.hpq_ne (hqB_only_qM F.pPrev F.hp_mem (by rw [dist_comm]; exact hd1))
            have hpnbT := hxT_of_no_qB F.pPrev hp_not_qB hnb.1
            have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_filter.mp hnb.1).2.1⟩)
            have hxp_f : k.xp = false := by
              cases h : k.xp with | false => rfl | true => exact absurd (hxp.mpr h) (Finset.mem_filter.mp hpnbT).2.1
            have h1 : k.cp = true := (hcp hpnbT).resolve_right hp_not_pre
            simp [hxp_f, h1]
          · have hEq : SpM = ∅ := by simp [SpM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hsub_all : openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (EqB ∪ ({S.pB} ∪ ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM)))))) := by
          intro u hu
          rw [Finset.mem_inter, Finset.mem_union] at hu
          obtain ⟨huNb, huCh | huPre'⟩ := hu
          · by_cases hup : u ∈ pre'
            · have huPre : u ∈ pre := (Finset.mem_sdiff.mp hup).1
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre huPre, Finset.mem_union_right _ huPre⟩)
            · rcases Finset.mem_insert.mp huCh with rfl | huCh1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
              · change u ∈ extractPbCharged F S.sM false at huCh1
                unfold extractPbCharged at huCh1
                rcases Finset.mem_insert.mp huCh1 with rfl | hu1
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (by simp [SpM, huNb, hup])))))))
                · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
                  · rcases mem_insOpt.mp hu2 with ht | hu3
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_left _ (by simp [StPrev, ht, huNb, hup])))))))
                    · rcases mem_insOpt.mp hu3 with hs | hu4
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup])))))
                      · rcases mem_insOpt.mp hu4 with hr | hu5
                        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_right _ (Finset.mem_union_right _
                              (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup]))))))
                        · simp only [Bool.not_false, ↓reduceIte] at hu5
                          obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp huNb
                          rcases mem_insOpt.mp hu5 with hsm | huOld
                          · exact Finset.mem_union_right _ (Finset.mem_union_left _
                              (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hqB_sM_adj h3 u hsm⟩, hu5⟩))
                          · rcases Finset.mem_insert.mp hxT' with rfl | hxT
                            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                                (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hdxu⟩, hu5⟩))
                            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                                ⟨Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩,
                                 Finset.mem_union_left _ huOld⟩)
          · have huPre : u ∈ pre := (Finset.mem_sdiff.mp huPre').1
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre huPre, Finset.mem_union_right _ huPre⟩)
        have hEqB_le : (EqB.card : Int) ≤ 2 := by exact_mod_cast hqB_ext_sM h3
        have hcard_all : ((openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre')).card : Int) ≤
            ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + 4 +
            (if s_Mm1_op && k.cs then (1 : Int) else 0) +
            (if r_M_op && k.cr then 1 else 0) +
            (if t_Mm1_ex && !k.xt && k.ct then 1 else 0) +
            (if !k.xp && k.cp then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (EqB ∪ ({S.pB} ∪ ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM))))))
          have c2 := Finset.card_union_le EqB ({S.pB} ∪ ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM)))))
          have c3 := Finset.card_union_le ({S.pB} : Finset Plane) ({F.qPrev} ∪ (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM))))
          have c4 := Finset.card_union_le ({F.qPrev} : Finset Plane) (SsPrev ∪ (SrCur ∪ (StPrev ∪ SpM)))
          have c5 := Finset.card_union_le SsPrev (SrCur ∪ (StPrev ∪ SpM))
          have c6 := Finset.card_union_le SrCur (StPrev ∪ SpM)
          have c7 := Finset.card_union_le StPrev SpM
          have hp1 : ({S.pB} : Finset Plane).card = 1 := Finset.card_singleton _
          have hq1 : ({F.qPrev} : Finset Plane).card = 1 := Finset.card_singleton _
          have hci : ((openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (EqB.card : Int) + 1 + 1 +
              (SsPrev.card : Int) + (SrCur.card : Int) + (StPrev.card : Int) + (SpM.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (insert S.pB S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + EqB.card + 1 + 1 + SsPrev.card + SrCur.card + StPrev.card + SpM.card)
          linarith
        have hT'_card : (T'.card : Int) = (T.card : Int) + 1 := by
          simp [T', Finset.card_insert_of_notMem hqB_not_T]
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, fun _ => Finset.insert_nonempty _ _,
          by simp [hpE_not_T', State13.xp], fun _ => Or.inl rfl,
          by simp [T', State13.cs], fun _ => Or.inl rfl, ?_⟩
        simp only [RunFrontier.penScorePre] at hsc
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        rw [bool_if_mul (s_Mm1_op && k.cs) W_N,
            bool_if_mul (r_M_op && k.cr) W_N,
            bool_if_mul (t_Mm1_ex && !k.xt && k.ct) W_N,
            bool_if_mul (!k.xp && k.cp) W_N]
        linarith
    · rw [max_eq_left hle] at hgt ⊢
      exact hA_to_M1 s' hgt
  · have hstf : (s' == .off true true true) = false := Bool.eq_false_iff.mpr hst
    simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
    exact hA_to_M1 s' hgt

end Erdos1066.Lower19_72.DPBridge
