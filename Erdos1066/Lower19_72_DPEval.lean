module

public import Erdos1066.Lower19_72_DPPeriodicity
public import Erdos1066.Lower19_72_Cert0Def

@[expose] public section

/-!
# Witness-Guided Pool Domination & Universal Shift-Potential Run Automaton (`19 / 72`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel evaluation layer enabling
fast `by rfl` verification of both finite-length rules AND arbitrary-length (`M ∈ ℕ`) `S3_hi_4quad`
rules with ZERO length cutoff:

1. **Pool Lower-Envelope Domination (`poolLeBool`, `soundPool_of_poolLeBool`):**
   For any DP type `α` (`DP13`, `DP14`, `DP10`, `DP6`, `DPMidNt`), if every element of `P_exact`
   is dominated from below by some element of a compact witness pool `P_cert`, then
   `SoundPool F P_exact → SoundPool F P_cert`.
2. **Universal Shift-Potential `DP10` Automaton (`SoundDP10.mono_shift`, `shiftPotRun_sound`):**
   For ANY finite normalized `DP10` transition graph with integer potential `pot : Nat → Int`
   satisfying `pot v ≤ pot u + c` and `DP10.leShiftBool c (dp v) (stepCol ... (dp u)) = true`
   on every legal step, EVERY run of ANY length `L : ℕ` reaching state `u` satisfies
   `SoundDP10 F_L (DP10.shift (pot u) (dp u))` — simultaneously covering ALL `L ∈ ℕ` (`L = 1..∞`)
   with ZERO finite length cutoff!
3. **Complete Pool-Lifted Transition Lemmas:**
   Lifts all `13` primitive DP transitions (`closeS`, `chargeXp`, `stepPlain`, `stepM1`,
   `closeM1NonTri`, `stepA5FromM1`, `initRunFromFrontier`, `initRunFromM1`, `stepCol`,
   `extractRunToFrontier`, `extractRunToM1In`, `extractRunToOpen6`, `frontierToOpen6L0`,
   `m1OutToOpen6L0`, `bridgeMid5ToRun`, `bridgeMidNtStepA`, `bridgeMidNtToRun`, `bridgeMidNtToR0`)
   to `SoundPool*` in 1 line each via `soundPool_paretoMap`.
-/

namespace Erdos1066.Lower19_72.DPEval

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (State10 DP10 RunFrontier SoundDP10 RunColStep)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck
open Erdos1066.Lower19_72.DPPeriodicity

/-! ## Section 1: Universal Pool Lower-Envelope Domination -/

/-- Decidable lower-envelope domination between pools: `P_cert ≤ P_exact` iff every `d ∈ P_exact`
has some witness `w ∈ P_cert` with `leB w d = true`. -/
def poolLeBool {α : Type} (leB : α → α → Bool) (P_cert P_exact : List α) : Bool :=
  P_exact.all (fun d => P_cert.any (fun w => leB w d))

theorem soundPool_of_poolLeBool {α : Type} {leB : α → α → Bool} {S : α → Prop}
    (hmono : ∀ x y, leB x y = true → S y → S x)
    {P_cert P_exact : List α}
    (hle : poolLeBool leB P_cert P_exact = true)
    (h : ∃ d ∈ P_exact, S d) :
    ∃ w ∈ P_cert, S w := by
  obtain ⟨d, hd_mem, hd_S⟩ := h
  have hany := List.all_eq_true.mp hle d hd_mem
  obtain ⟨w, hw_mem, hw_le⟩ := List.any_eq_true.mp hany
  exact ⟨w, hw_mem, hmono w d hw_le hd_S⟩

theorem SoundPool13.of_poolLeBool {M : MinimalCounterexample19_72} {F : Frontier M}
    {P_cert P_exact : List DP13}
    (hle : poolLeBool DP13.leBool P_cert P_exact = true)
    (h : SoundPool13 F P_exact) : SoundPool13 F P_cert :=
  soundPool_of_poolLeBool (fun _ _ hle' hs => SoundDP13.mono_leBool hle' hs) hle h

/-- Pool soundness for `M1InFrontier` (`DP13` pool in `em = 2` / `m1_sel` mode). -/
def SoundPoolM1In {M : MinimalCounterexample19_72} (F : M1InFrontier M) (P : List DP13) : Prop :=
  ∃ d ∈ P, SoundM1In F d

theorem SoundM1In.mono_leBool {M : MinimalCounterexample19_72} {F : M1InFrontier M}
    {d₁ d₂ : DP13} (hle : DP13.leBool d₁ d₂ = true) (h2 : SoundM1In F d₂) : SoundM1In F d₁ := by
  have hpw := DP13.le_of_leBool hle
  intro s hgt
  obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, hsc⟩ := h2 s (lt_of_lt_of_le hgt (hpw s))
  exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, le_trans (hpw s) hsc⟩

theorem SoundPoolM1In.of_poolLeBool {M : MinimalCounterexample19_72} {F : M1InFrontier M}
    {P_cert P_exact : List DP13}
    (hle : poolLeBool DP13.leBool P_cert P_exact = true)
    (h : SoundPoolM1In F P_exact) : SoundPoolM1In F P_cert :=
  soundPool_of_poolLeBool (fun _ _ hle' hs => SoundM1In.mono_leBool hle' hs) hle h

theorem SoundPoolM1Out.of_poolLeBool {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {P_cert P_exact : List DP14}
    (hle : poolLeBool DP14.leBool P_cert P_exact = true)
    (h : SoundPoolM1Out F P_exact) : SoundPoolM1Out F P_cert :=
  soundPool_of_poolLeBool (fun _ _ hle' hs => hs.mono (DP14.le_of_leBool hle')) hle h

theorem SoundPool10.of_poolLeBool {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {P_cert P_exact : List DP10}
    (hle : poolLeBool DP10.leBool P_cert P_exact = true)
    (h : SoundPool10 F P_exact) : SoundPool10 F P_cert :=
  soundPool_of_poolLeBool (fun _ _ hle' hs => SoundDP10.mono_leBool hle' hs) hle h

theorem SoundPool6.of_poolLeBool {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {P_cert P_exact : List DP6}
    (hle : poolLeBool DP6.leBool P_cert P_exact = true)
    (h : SoundPool6 F P_exact) : SoundPool6 F P_cert :=
  soundPool_of_poolLeBool (fun _ _ hle' hs => SoundDP6.mono_leBool hle' hs) hle h

theorem SoundPoolMidNt.of_poolLeBool {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {P_cert P_exact : List DPMidNt}
    (hle : poolLeBool DPMidNt.leBool P_cert P_exact = true)
    (h : SoundPoolMidNt F P_exact) : SoundPoolMidNt F P_cert :=
  soundPool_of_poolLeBool (fun _ _ hle' hs => SoundDPMidNt.mono_leBool hle' hs) hle h

/-! ## Section 2: Shift Monotonicity & Universal Shift-Potential `DP10` Run Automaton -/

/-- Monotonicity of `SoundDP10` under lowering the uniform shift constant `c₁ ≤ c₂`. -/
theorem SoundDP10.mono_shift {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {c₁ c₂ : Int} {dp : DP10} (hle : c₁ ≤ c₂)
    (h : SoundDP10 F (DP10.shift c₂ dp)) :
    SoundDP10 F (DP10.shift c₁ dp) := by
  intro p hp hgt
  rw [DP10.shift, List.mem_map] at hp
  obtain ⟨kv, hkv_mem, rfl⟩ := hp
  have hmem2 : (kv.1, kv.2 + c₂) ∈ DP10.shift c₂ dp :=
    List.mem_map.mpr ⟨kv, hkv_mem, rfl⟩
  have hgt2 : NEG < kv.2 + c₂ := by omega
  exact RunFrontier.Realizes.mono (by omega) (h (kv.1, kv.2 + c₂) hmem2 hgt2)

/-- If `SoundDP10 F dp` and `DP10.leShiftBool g dp' dp = true`, then
`SoundDP10 F (DP10.shift g dp')` (entry-level initialization into a normalized automaton). -/
theorem SoundDP10.of_leShiftBool {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {g : Int} {dp' dp : DP10}
    (hle : DP10.leShiftBool g dp' dp = true)
    (h : SoundDP10 F dp) :
    SoundDP10 F (DP10.shift g dp') := by
  intro p hp hgt
  rw [DP10.shift, List.mem_map] at hp
  obtain ⟨kv, hkv_mem, rfl⟩ := hp
  have hany := List.all_eq_true.mp hle kv hkv_mem
  obtain ⟨kv2, hkv2_mem, hcond⟩ := List.any_eq_true.mp hany
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨hkeq, hgt2⟩, hle2⟩ := hcond
  have hgt_neg : NEG < kv2.2 := by unfold NEG at hgt2 ⊢; omega
  have hR := h kv2 hkv2_mem hgt_neg
  rw [hkeq] at hR
  exact RunFrontier.Realizes.mono hle2 hR

/-- **Universal Arbitrary-Length Shift-Potential Automaton Induction (`shiftPotRun_sound`):**
Given a chain of `L : ℕ` geometric `RunColStep` transitions `F 0 → F 1 → ... → F L` matched by a
path `u 0 → u 1 → ... → u L` in a normalized `DP10` graph `(dp, pot)` where:
- initially `SoundDP10 (F 0) (DP10.shift c0 (dp (u 0)))` with `pot (u 0) ≤ c0`,
- every state `u t` has `-100000 ≤ pot (u t)` (guarding against `NEG` underflow),
- every step `t < L` satisfies `pot (u (t + 1)) ≤ pot (u t) + g t` and
  `DP10.leShiftBool (g t) (dp (u (t + 1))) (DP10.stepCol ... (dp (u t))) = true`,
then for EVERY `t ≤ L`, **`SoundDP10 (F t) (DP10.shift (pot (u t)) (dp (u t)))`** holds!
This proves soundness of `DP10.shift (pot u) (dp u)` across ALL run lengths `L ∈ ℕ` simultaneously! -/
theorem shiftPotRun_sound {M : MinimalCounterexample19_72}
    (dp : Nat → DP10) (pot : Nat → Int)
    (L : Nat)
    (F : Nat → RunFrontier M)
    (u : Nat → Nat)
    (g : Nat → Int)
    (u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Nat → Bool)
    (t_ext q_ext_k : Nat → Nat)
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
        (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t),
        S.nextFrontier = F (t + 1))
    (hdom : ∀ t < L,
      DP10.leShiftBool (g t) (dp (u (t + 1)))
        (DP10.stepCol (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
          (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t) (dp (u t))) = true)
    (hpot_step : ∀ t < L, pot (u (t + 1)) ≤ pot (u t) + g t)
    (hpot_lo : ∀ t ≤ L, -100000 ≤ pot (u t))
    (hinit : SoundDP10 (F 0) (DP10.shift (pot (u 0)) (dp (u 0)))) :
    ∀ t ≤ L, SoundDP10 (F t) (DP10.shift (pot (u t)) (dp (u t))) := by
  intro t
  induction t with
  | zero => intro _; exact hinit
  | succ t' ih =>
    intro hle
    have ht_lt : t' < L := by omega
    have hprev := ih (by omega)
    obtain ⟨S, hSF⟩ := hstep t' ht_lt
    have hnext_c := SoundDP10.stepCol_of_leShift S (hpot_lo t' (by omega)) hprev (hdom t' ht_lt)
    rw [hSF] at hnext_c
    exact SoundDP10.mono_shift (hpot_step t' ht_lt) hnext_c

/-! ## Section 3: Pool-Lifted Primitive DP Transitions (`1`-Line `soundPool_paretoMap` Wrappers) -/

/-- Unified junction frontier between consecutive boundary intervals. -/
inductive JuncFrontier (M : MinimalCounterexample19_72) where
  | std (F : Frontier M) : JuncFrontier M
  | m1 (F : M1OutFrontier M) : JuncFrontier M
  | m1In (F : M1InFrontier M) : JuncFrontier M

/-- Unified junction DP pool (`DP13` for standard / `m1_sel` intervals, `DP14` after `merged1`). -/
inductive JuncPool where
  | std (P : List DP13) : JuncPool
  | m1 (P : List DP14) : JuncPool
  deriving Repr

/-- Unified soundness predicate matching `JuncFrontier` and `JuncPool`. -/
def SoundJuncPool {M : MinimalCounterexample19_72} : JuncFrontier M → JuncPool → Prop
  | .std F, .std P => SoundPool13 F P
  | .m1 F, .m1 P => SoundPoolM1Out F P
  | .m1In F, .std P => SoundPoolM1In F P
  | _, _ => False

def poolCloseS13 (P : List DP13) : List DP13 :=
  paretoMap DP13.leBool DP13.closeS P

def poolChargeXp13 (ext_j : Nat) (P : List DP13) : List DP13 :=
  paretoMap DP13.leBool (fun d => d.chargeXp ext_j) P

def poolStepPlain13 (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool) (P : List DP13) : List DP13 :=
  paretoMap DP13.leBool (fun d => d.stepPlain ext_next edge_is_tri prev_q_alive merge_q) P

def poolStepM1 (prev_q_alive in_m1_sel : Bool) (P : List DP13) : List DP14 :=
  paretoMap DP14.leBool (fun d => stepM1 d prev_q_alive in_m1_sel) P

def poolCloseM1NonTri (P : List DP14) : List DP13 :=
  paretoMap DP13.leBool closeM1NonTri P

def poolStepA5FromM1 (P : List DP14) : List DP13 :=
  paretoMap DP13.leBool stepA5FromM1 P

def poolInitRunFromFrontier (prev_q_alive merge_here has_L1 : Bool) (q_ext1 : Nat) (P : List DP13) : List DP10 :=
  paretoMap DP10.leBool (initRunFromFrontier prev_q_alive merge_here has_L1 q_ext1) P

def poolInitRunFromM1 (in_m1_sel has_L1 st1_is_2 : Bool) (q_ext1 qb_ext : Nat) (P : List DP14) : List DP10 :=
  paretoMap DP10.leBool (initRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext) P

def poolStepCol10 (u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (t_ext q_ext_k : Nat) (P : List DP10) : List DP10 :=
  paretoMap DP10.leBool
    (DP10.stepCol u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now t_ext q_ext_k) P

def poolExtractRunToFrontier (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (end_ext : Nat) (P : List DP10) : List DP13 :=
  paretoMap DP13.leBool (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext) P

def poolExtractRunToM1In (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool)
    (P : List DP10) : List DP13 :=
  paretoMap DP13.leBool (extractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3) P

def poolExtractRunToOpen6 (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool) (P : List DP10) : List DP6 :=
  paretoMap DP6.leBool (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex) P

def poolFrontierToOpen6L0 (qa_in : Bool) (P : List DP13) : List DP6 :=
  paretoMap DP6.leBool (frontierToOpen6L0 qa_in) P

def poolM1OutToOpen6L0 (P : List DP14) : List DP6 :=
  paretoMap DP6.leBool m1OutToOpen6L0 P

def poolBridgeMid5ToRun (has_sL has_rR adj_L adj_R s_adj r_adj : Bool)
    (ext_u5 qR1_ext : Nat) (P : List DP6) : List DP10 :=
  paretoMap DP10.leBool (bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext) P

def poolBridgeMidNtStepA (L4_is_zero has_sL aqL sa : Bool) (ext_wa : Nat) (P : List DP6) : List DPMidNt :=
  paretoMap DPMidNt.leBool (bridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa) P

def poolBridgeMidNtToRun (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat) (P : List DPMidNt) : List DP10 :=
  paretoMap DP10.leBool (bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext) P

def poolBridgeMidNtToR0 (aw aqR : Bool) (ext_wb : Nat) (P : List DPMidNt) : List DP13 :=
  paretoMap DP13.leBool (bridgeMidNtToR0 aw aqR ext_wb) P

/-! ### Pool-Soundness Lift Theorems -/

theorem SoundPool13.paretoMap_from13 {M : MinimalCounterexample19_72} {F₁ F₂ : Frontier M}
    {f : DP13 → DP13} (hf : ∀ d, SoundDP13 F₁ d → SoundDP13 F₂ (f d))
    {P : List DP13} (hP : SoundPool13 F₁ P) :
    SoundPool13 F₂ (paretoMap DP13.leBool f P) :=
  soundPool_paretoMap (leB := DP13.leBool) (f := f) (fun _ _ hle hs => SoundDP13.mono_leBool hle hs) hf hP

theorem SoundPoolM1Out.paretoMap_from13 {M : MinimalCounterexample19_72} {F₁ : Frontier M}
    {F₂ : M1OutFrontier M} {f : DP13 → DP14} (hf : ∀ d, SoundDP13 F₁ d → SoundM1Out F₂ (f d))
    {P : List DP13} (hP : SoundPool13 F₁ P) :
    SoundPoolM1Out F₂ (paretoMap DP14.leBool f P) :=
  soundPool_paretoMap (leB := DP14.leBool) (f := f) (fun _ _ hle hs => hs.mono (DP14.le_of_leBool hle)) hf hP

theorem SoundPoolM1Out.paretoMap_fromM1In {M : MinimalCounterexample19_72} {F₁ : M1InFrontier M}
    {F₂ : M1OutFrontier M} {f : DP13 → DP14} (hf : ∀ d, SoundM1In F₁ d → SoundM1Out F₂ (f d))
    {P : List DP13} (hP : ∃ d ∈ P, SoundM1In F₁ d) :
    SoundPoolM1Out F₂ (paretoMap DP14.leBool f P) :=
  soundPool_paretoMap (leB := DP14.leBool) (f := f) (fun _ _ hle hs => hs.mono (DP14.le_of_leBool hle)) hf hP

theorem SoundPool13.paretoMap_from14 {M : MinimalCounterexample19_72} {F₁ : M1OutFrontier M}
    {F₂ : Frontier M} {f : DP14 → DP13} (hf : ∀ d, SoundM1Out F₁ d → SoundDP13 F₂ (f d))
    {P : List DP14} (hP : SoundPoolM1Out F₁ P) :
    SoundPool13 F₂ (paretoMap DP13.leBool f P) :=
  soundPool_paretoMap (leB := DP13.leBool) (f := f) (fun _ _ hle hs => SoundDP13.mono_leBool hle hs) hf hP

theorem SoundPool10.paretoMap_from13 {M : MinimalCounterexample19_72} {F₁ : Frontier M}
    {F₂ : RunFrontier M} {f : DP13 → DP10} (hf : ∀ d, SoundDP13 F₁ d → SoundDP10 F₂ (f d))
    {P : List DP13} (hP : SoundPool13 F₁ P) :
    SoundPool10 F₂ (paretoMap DP10.leBool f P) :=
  soundPool_paretoMap (leB := DP10.leBool) (f := f) (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) hf hP

theorem SoundPool10.paretoMap_from14 {M : MinimalCounterexample19_72} {F₁ : M1OutFrontier M}
    {F₂ : RunFrontier M} {f : DP14 → DP10} (hf : ∀ d, SoundM1Out F₁ d → SoundDP10 F₂ (f d))
    {P : List DP14} (hP : SoundPoolM1Out F₁ P) :
    SoundPool10 F₂ (paretoMap DP10.leBool f P) :=
  soundPool_paretoMap (leB := DP10.leBool) (f := f) (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) hf hP

theorem SoundPool10.paretoMap_from10 {M : MinimalCounterexample19_72} {F₁ F₂ : RunFrontier M}
    {f : DP10 → DP10} (hf : ∀ d, SoundDP10 F₁ d → SoundDP10 F₂ (f d))
    {P : List DP10} (hP : SoundPool10 F₁ P) :
    SoundPool10 F₂ (paretoMap DP10.leBool f P) :=
  soundPool_paretoMap (leB := DP10.leBool) (f := f) (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) hf hP

theorem SoundPool13.paretoMap_from10 {M : MinimalCounterexample19_72} {F₁ : RunFrontier M}
    {F₂ : Frontier M} {f : DP10 → DP13} (hf : ∀ d, SoundDP10 F₁ d → SoundDP13 F₂ (f d))
    {P : List DP10} (hP : SoundPool10 F₁ P) :
    SoundPool13 F₂ (paretoMap DP13.leBool f P) :=
  soundPool_paretoMap (leB := DP13.leBool) (f := f) (fun _ _ hle hs => SoundDP13.mono_leBool hle hs) hf hP

theorem SoundPool6.paretoMap_from10 {M : MinimalCounterexample19_72} {F₁ : RunFrontier M}
    {L4_is_zero : Bool} {F₂ : Open6Frontier M L4_is_zero}
    {f : DP10 → DP6} (hf : ∀ d, SoundDP10 F₁ d → SoundDP6 F₂ (f d))
    {P : List DP10} (hP : SoundPool10 F₁ P) :
    SoundPool6 F₂ (paretoMap DP6.leBool f P) :=
  soundPool_paretoMap (leB := DP6.leBool) (f := f) (fun _ _ hle hs => SoundDP6.mono_leBool hle hs) hf hP

theorem SoundPool6.paretoMap_from13 {M : MinimalCounterexample19_72} {F₁ : Frontier M}
    {L4_is_zero : Bool} {F₂ : Open6Frontier M L4_is_zero}
    {f : DP13 → DP6} (hf : ∀ d, SoundDP13 F₁ d → SoundDP6 F₂ (f d))
    {P : List DP13} (hP : SoundPool13 F₁ P) :
    SoundPool6 F₂ (paretoMap DP6.leBool f P) :=
  soundPool_paretoMap (leB := DP6.leBool) (f := f) (fun _ _ hle hs => SoundDP6.mono_leBool hle hs) hf hP

theorem SoundPool6.paretoMap_from14 {M : MinimalCounterexample19_72} {F₁ : M1OutFrontier M}
    {L4_is_zero : Bool} {F₂ : Open6Frontier M L4_is_zero}
    {f : DP14 → DP6} (hf : ∀ d, SoundM1Out F₁ d → SoundDP6 F₂ (f d))
    {P : List DP14} (hP : SoundPoolM1Out F₁ P) :
    SoundPool6 F₂ (paretoMap DP6.leBool f P) :=
  soundPool_paretoMap (leB := DP6.leBool) (f := f) (fun _ _ hle hs => SoundDP6.mono_leBool hle hs) hf hP

theorem SoundPool10.paretoMap_from6 {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F₁ : Open6Frontier M L4_is_zero} {F₂ : RunFrontier M}
    {f : DP6 → DP10} (hf : ∀ d, SoundDP6 F₁ d → SoundDP10 F₂ (f d))
    {P : List DP6} (hP : SoundPool6 F₁ P) :
    SoundPool10 F₂ (paretoMap DP10.leBool f P) :=
  soundPool_paretoMap (leB := DP10.leBool) (f := f) (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) hf hP

theorem SoundPoolMidNt.paretoMap_from6 {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F₁ : Open6Frontier M L4_is_zero} {F₂ : MidNtFrontier M}
    {f : DP6 → DPMidNt} (hf : ∀ d, SoundDP6 F₁ d → SoundDPMidNt F₂ (f d))
    {P : List DP6} (hP : SoundPool6 F₁ P) :
    SoundPoolMidNt F₂ (paretoMap DPMidNt.leBool f P) :=
  soundPool_paretoMap (leB := DPMidNt.leBool) (f := f) (fun _ _ hle hs => SoundDPMidNt.mono_leBool hle hs) hf hP

theorem SoundPool10.paretoMap_fromMidNt {M : MinimalCounterexample19_72} {F₁ : MidNtFrontier M}
    {F₂ : RunFrontier M} {f : DPMidNt → DP10} (hf : ∀ d, SoundDPMidNt F₁ d → SoundDP10 F₂ (f d))
    {P : List DPMidNt} (hP : SoundPoolMidNt F₁ P) :
    SoundPool10 F₂ (paretoMap DP10.leBool f P) :=
  soundPool_paretoMap (leB := DP10.leBool) (f := f) (fun _ _ hle hs => SoundDP10.mono_leBool hle hs) hf hP

theorem SoundPool13.paretoMap_fromMidNt {M : MinimalCounterexample19_72} {F₁ : MidNtFrontier M}
    {F₂ : Frontier M} {f : DPMidNt → DP13} (hf : ∀ d, SoundDPMidNt F₁ d → SoundDP13 F₂ (f d))
    {P : List DPMidNt} (hP : SoundPoolMidNt F₁ P) :
    SoundPool13 F₂ (paretoMap DP13.leBool f P) :=
  soundPool_paretoMap (leB := DP13.leBool) (f := f) (fun _ _ hle hs => SoundDP13.mono_leBool hle hs) hf hP

end Erdos1066.Lower19_72.DPEval
