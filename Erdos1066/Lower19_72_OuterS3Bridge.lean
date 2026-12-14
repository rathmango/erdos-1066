module

public import Erdos1066.Lower19_72_OuterCertRunner

@[expose] public section

/-!
# Universal Arbitrary-Length (`L ∈ ℕ`) Shift-Potential Run Automaton Bridge (`19 / 72`)

Zero-`sorry`, zero-`native_decide` bridge lifting `DPEval.shiftPotRun_sound` onto `OuterBoundary M.X`
so that EVERY arbitrary-length clean run (`clean_h3`, left/right sides of `mid5+1def`, `midnt+1def`,
and `ch2B+1def` inside `S3_hi_4quad`, as well as arbitrary-length clean-run families) is proved
sound for **ALL lengths `L ∈ ℕ` simultaneously** with **ZERO finite length cutoff**:

1. **`shiftPot_run_cov_sound`:**
   Along ANY `L : ℕ` consecutive outer-boundary clean-run steps `F 0 → ... → F L` matched by a
   path `u 0 → ... → u L` in a finite normalized `DP10` shift-potential automaton `(dp, pot)` with
   `pot (u (t + 1)) ≤ pot (u t) + g t`, `-100000 ≤ pot (u t)`, and
   `DP10.leShiftBool (g t) (dp (u (t + 1))) (stepCol ... (dp (u t))) = true`:
   for EVERY `t ≤ L`, **`RunFrontierCov C (F t) (shiftVert C i0 t)`** AND
   **`SoundDP10 (F t) (DP10.shift (pot (u t)) (dp (u t)))`** hold!
2. **`shiftPot_extractFrontier_of_poolLeBool` & `shiftPot_extractOpen6_of_poolLeBool`:**
   If a finite exit pool `P_exit` dominates `extract(DP10.shift (pot u) (dp u))` for EVERY
   accepting state `u` of the finite automaton (checked by `by rfl` via `poolLeBool`!), then
   **`SoundPool13 F_end P_exit`** (resp. **`SoundPool6 F_open P_exit`**) holds for **ALL `L ∈ ℕ`**!
-/

namespace Erdos1066.Lower19_72.OuterS3Bridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge

/-! ## Section 1: Arbitrary-Length Shift-Potential Induction with `RunFrontierCov` -/

/-- **Arbitrary-Length (`L ∈ ℕ`) Shift-Potential Induction with Coverage (`shiftPot_run_cov_sound`):**
Combines `DPEval.shiftPotRun_sound` with `RunFrontierCov` preservation across ANY `L : ℕ` clean
columns starting at boundary vertex `i0`! -/
theorem shiftPot_run_cov_sound {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (dp : Nat → DP10) (pot : Nat → Int) (L : Nat)
    (F : Nat → RunFrontier M) (u : Nat → Nat) (g : Nat → Int)
    (u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Nat → Bool)
    (t_ext q_ext_k : Nat → Nat)
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
        (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t),
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hdom : ∀ t < L,
      DP10.leShiftBool (g t) (dp (u (t + 1)))
        (DP10.stepCol (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
          (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t) (dp (u t))) = true)
    (hpot_step : ∀ t < L, pot (u (t + 1)) ≤ pot (u t) + g t)
    (hpot_lo : ∀ t ≤ L, -100000 ≤ pot (u t))
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hinit : SoundDP10 (F 0) (DP10.shift (pot (u 0)) (dp (u 0)))) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧
    SoundDP10 (F L) (DP10.shift (pot (u L)) (dp (u L))) := by
  have hcovL : ∀ t ≤ L, RunFrontierCov C (F t) (shiftVert C i0 t) := by
    intro t
    induction t with
    | zero => intro _; exact hcov0
    | succ t' ih =>
      intro hle
      obtain ⟨_, _, hpres⟩ := hstep t' (by omega)
      exact hpres (ih (by omega))
  have hsnd := shiftPotRun_sound dp pot L F u g
    u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now t_ext q_ext_k
    (fun t ht => let ⟨S, hSF, _⟩ := hstep t ht; ⟨S, hSF⟩)
    hdom hpot_step hpot_lo hinit
  exact ⟨hcovL L le_rfl, hsnd L le_rfl⟩

/-! ## Section 2: Pool-Entry Initialization into a Shift-Potential Automaton -/

/-- Initialize a normalized shift-potential automaton from ANY `SoundPool10 F0 P0`:
if every `d ∈ P0` has some initial automaton state `u ∈ initStates` with
`DP10.leShiftBool (pot u) (dp u) d = true`, then there EXISTS `u0 ∈ initStates` with
`SoundDP10 F0 (DP10.shift (pot u0) (dp u0))`! -/
theorem shiftPot_init_of_pool {M : MinimalCounterexample19_72} {F0 : RunFrontier M}
    {P0 : List DP10} {dp : Nat → DP10} {pot : Nat → Int} {initStates : List Nat}
    (hP0 : SoundPool10 F0 P0)
    (hcheck : P0.all (fun d => initStates.any (fun u => DP10.leShiftBool (pot u) (dp u) d)) = true) :
    ∃ u0 ∈ initStates, SoundDP10 F0 (DP10.shift (pot u0) (dp u0)) := by
  obtain ⟨d, hd_mem, hd_snd⟩ := hP0
  have hany := List.all_eq_true.mp hcheck d hd_mem
  obtain ⟨u0, hu0_mem, hle⟩ := List.any_eq_true.mp hany
  exact ⟨u0, hu0_mem, SoundDP10.of_leShiftBool hle hd_snd⟩

/-! ## Section 3: Length-Independent Exit Domination (`DP13` & `DP6`) -/

/-- **Length-Independent Exit to `DP13` (`shiftPot_extractFrontier_of_poolLeBool`):**
If `SoundDP10 F (DP10.shift (pot u) (dp u))` holds at the end of an arbitrary-length run,
and `P_exit : List DP13` contains some `w ∈ P_exit` with
`DP13.leBool w (extractRunToFrontier ... (DP10.shift (pot u) (dp u))) = true`,
then **`SoundPool13 F_end P_exit`** holds with ZERO dependence on run length `L`! -/
theorem shiftPot_extractFrontier_of_poolLeBool {M : MinimalCounterexample19_72}
    {F : RunFrontier M} {F_end : Frontier M} {u : Nat}
    {dp : Nat → DP10} {pot : Nat → Int}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    {P_exit : List DP13}
    (hsnd : SoundDP10 F (DP10.shift (pot u) (dp u)))
    (hextract : ∀ d, SoundDP10 F d →
      SoundDP13 F_end (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d))
    (hdom : P_exit.any (fun w =>
      DP13.leBool w (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
        (DP10.shift (pot u) (dp u)))) = true) :
    SoundPool13 F_end P_exit := by
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp hdom
  exact ⟨w, hw_mem, SoundDP13.mono_leBool hle (hextract _ hsnd)⟩

/-- **Length-Independent Exit to `DP6` (`shiftPot_extractOpen6_of_poolLeBool`):**
Same length-independent domination exiting into an `Open6Frontier M false` (for left sides of
`mid5+1def` and `midnt+1def` inside `S3_hi_4quad`)! -/
theorem shiftPot_extractOpen6_of_poolLeBool {M : MinimalCounterexample19_72}
    {F : RunFrontier M} {F_open : Open6Frontier M false} {u : Nat}
    {dp : Nat → DP10} {pot : Nat → Int}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    {P_exit : List DP6}
    (hsnd : SoundDP10 F (DP10.shift (pot u) (dp u)))
    (hextract : ∀ d, SoundDP10 F d →
      SoundDP6 F_open (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d))
    (hdom : P_exit.any (fun w =>
      DP6.leBool w (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex
        (DP10.shift (pot u) (dp u)))) = true) :
    SoundPool6 F_open P_exit := by
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp hdom
  exact ⟨w, hw_mem, SoundDP6.mono_leBool hle (hextract _ hsnd)⟩

end Erdos1066.Lower19_72.OuterS3Bridge
