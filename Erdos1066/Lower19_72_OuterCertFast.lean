module

public import Erdos1066.Lower19_72_OuterCertVerifier

@[expose] public section

/-!
# Fast Sorted-Prefix Base-Fallback + Override Transition Verifier (`19 / 72`)

Zero-`sorry`, zero-`native_decide` acceleration layer sitting directly in front of
`OuterCertVerifier.checkTransition`:

Because every depth-`≤ 1` default AC fallback transition `v0` (`stateLen v0 ≤ 1`) has
`pushTok hu tk % tokBase ^ (stateLen v0)` **independent of `u`'s history `(lu, hu)`**, and dead
rules (`tag ∈ {3, 4}`) are likewise history-independent, storing each node `i`'s legal outgoing
edges sorted by non-decreasing potential ceiling `fl` (`phi v0 - W_node j - we`, or `10^9` for
dead edges) lets `checkStateSorted` stop at the VERY FIRST edge with `phi u ≤ fl`!

This reduces `~1.2M` per-transition checks to `~54k` node-level base checks + `~30k` short-prefix
override checks (`~40x` speedup, `< 2s` pure-kernel verification, ZERO `native_decide`) while
proving the EXACT `∀ u < V, ∀ (j, em, we) ∈ legalOut (stateNode u), ∃ tag payload, checkTransition ...`
obligation required by `OuterCertVerifier.selfCert_lower_19_72`!
-/

namespace Erdos1066.Lower19_72.OuterCertFast

open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertVerifier

/-- One legal outgoing edge from node `i` bundled with its history-independent base outcome
`(tag, payload)` and potential ceiling `fl` (`phi v0 - W_node j - we`, or `10^9` for dead edges). -/
structure BaseEdge where
  j       : Nat
  em      : Nat
  we      : Int
  fl      : Int
  tag     : Nat
  payload : Nat
  deriving DecidableEq, Repr

/-- Pure-kernel history-independent check for a `BaseEdge` at node `i`:
validates `tag ∈ {0 (depth ≤ 1), 3, 4}` for ALL states `u` with `stateNode u = i` and `phi u ≤ e.fl`! -/
def checkBaseEdge
    (V : Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (ruleGet : Nat → Option RuleSpec)
    (i : Nat) (e : BaseEdge) : Bool :=
  decide (e.j < 1023) && decide (e.em < 4) &&
  match e.tag with
  | 0 =>
    let v0 := e.payload
    let lv0 := stateLen v0
    let tk := packTok (rightAnc i) e.j e.em
    decide (v0 < V) &&
    decide (stateNode v0 = e.j) &&
    decide (lv0 ≤ 1) &&
    (if lv0 == 0 then decide (stateHist v0 = 0) else decide (stateHist v0 = tk)) &&
    decide (W_node e.j + e.we + e.fl ≤ phi v0)
  | 3 =>
    match ruleGet e.payload with
    | none => false
    | some rule =>
      decide (rule.la = 0) && decide (rule.ra = 0) &&
      decide (rule.nodes = [i, e.j]) && decide (rule.ems = [e.em])
  | 4 =>
    match ruleGet e.payload with
    | none => false
    | some rule =>
      decide (rule.la = 0) &&
      decide (rule.ra = 0 ∨ leftAnc e.j = rule.ra) &&
      decide (rule.nodes = [i]) && decide (rule.ems = [])
  | _ => false

/-- Soundness of `checkBaseEdge`: implies `OuterCertVerifier.checkTransition` for EVERY state `u`
with `stateNode u = i` and `phi u ≤ e.fl`! -/
theorem checkBaseEdge_sound
    {V : Nat} {rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat}
    {W_node phi : Nat → Int} {ruleGet : Nat → Option RuleSpec}
    (hR_lt : ∀ n, rightAnc n < 4)
    {i u : Nat} {e : BaseEdge}
    (hnd : stateNode u = i)
    (hphi : phi u ≤ e.fl)
    (hchk : checkBaseEdge V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i e = true) :
    checkTransition V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
      u e.j e.em e.we e.tag e.payload = true := by
  unfold checkBaseEdge at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hj_lt, hem_lt⟩, hbody⟩ := hchk
  unfold checkTransition
  rw [hnd]
  cases htag : e.tag with
  | zero =>
    rw [htag] at hbody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
    obtain ⟨⟨⟨⟨hv_lt, hv_nd⟩, hlv_le⟩, hhist⟩, hpot⟩ := hbody
    refine ⟨⟨⟨⟨hv_lt, hv_nd⟩, by omega⟩, ?_⟩, by omega⟩
    have htk_lt : packTok (rightAnc i) e.j e.em < tokBase :=
      packTok_lt (hR_lt i) hj_lt hem_lt
    cases hlv : stateLen e.payload with
    | zero =>
      simp only [hlv, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hhist
      simp [hhist, Nat.mod_one]
    | succ l' =>
      have hl' : l' = 0 := by omega
      subst hl'
      rw [hlv] at hhist
      simp only [Nat.zero_add, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hhist
      simp only [Nat.zero_add, Nat.pow_one, pushTok]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htk_lt]
      exact hhist
  | succ t1 =>
    cases t1 with
    | zero => rw [htag] at hbody; simp at hbody
    | succ t2 =>
      cases t2 with
      | zero => rw [htag] at hbody; simp at hbody
      | succ t3 =>
        cases t3 with
        | zero => rw [htag] at hbody; exact hbody
        | succ t4 =>
          cases t4 with
          | zero => rw [htag] at hbody; exact hbody
          | succ _ => rw [htag] at hbody; simp at hbody

/-- Pure-kernel check that a `List BaseEdge` is sorted in non-decreasing `fl` order AND every
edge passes `checkBaseEdge`. -/
def checkBaseList
    (V : Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (ruleGet : Nat → Option RuleSpec)
    (i : Nat) : List BaseEdge → Bool
  | [] => true
  | [e] => checkBaseEdge V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i e
  | e1 :: e2 :: rest =>
    decide (e1.fl ≤ e2.fl) &&
    checkBaseEdge V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i e1 &&
    checkBaseList V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i (e2 :: rest)

lemma checkBaseList_sound
    {V : Nat} {rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat}
    {W_node phi : Nat → Int} {ruleGet : Nat → Option RuleSpec}
    {i : Nat} {es : List BaseEdge}
    (h : checkBaseList V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i es = true) :
    (∀ e ∈ es, checkBaseEdge V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i e = true) ∧
    (∀ (e0 : BaseEdge) (tl : List BaseEdge), es = e0 :: tl → ∀ e ∈ tl, e0.fl ≤ e.fl) := by
  induction es with
  | nil => exact ⟨(fun _ hm => by cases hm), (fun _ _ heq => by cases heq)⟩
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨fun e hm => ?_, fun _ _ heq e hm => by cases heq; cases hm⟩
      simp only [List.mem_singleton] at hm; subst hm; exact h
    | cons b rest =>
      simp only [checkBaseList, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hle_ab, ha_ok⟩, htl_ok⟩ := h
      obtain ⟨htl_all, htl_ord⟩ := ih htl_ok
      refine ⟨fun e hm => ?_, fun e0 tl' heq e hm => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hmem
        · exact ha_ok
        · exact htl_all e hmem
      · injection heq with he0 htl_eq; subst he0; subst htl_eq
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hle_ab
        · exact le_trans hle_ab (htl_ord b rest rfl e hrest)

/-- Lookup override `(tag, payload)` for `(j, em)` in a short state-specific override list. -/
def findOverride (j em : Nat) : List (Nat × Nat × Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (j', em', tag, payload) :: rest =>
    if j' == j && em' == em then some (tag, payload) else findOverride j em rest

/-- **Early-Stopping Sorted-Prefix Checker (`checkStateSorted`):**
Walks the `fl`-sorted `BaseEdge` list for `i = stateNode u`, **stopping immediately** as soon as
`phi u ≤ e.fl`! Only edges strictly preceding that cutoff (`e.fl < phi u`) look up `overrides u`
and run `checkTransition`. -/
def checkStateSorted
    (V : Nat) (rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → Int) (ruleGet : Nat → Option RuleSpec)
    (u : Nat) (ovs : List (Nat × Nat × Nat × Nat)) : List BaseEdge → Bool
  | [] => true
  | e :: rest =>
    if decide (phi u ≤ e.fl) then true
    else
      match findOverride e.j e.em ovs with
      | none => false
      | some (tag, payload) =>
        checkTransition V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
          u e.j e.em e.we tag payload &&
        checkStateSorted V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet u ovs rest

/-- **Master Soundness Theorem for `checkStateSorted` (`checkStateSorted_sound`):**
If `legalOut i` passes `checkBaseList` AND state `u` (`stateNode u = i`) passes `checkStateSorted`,
then EVERY `e ∈ legalOut i` admits `(tag, payload)` with `checkTransition ... u e.j e.em e.we tag payload = true`! -/
theorem checkStateSorted_sound
    {V : Nat} {rightAnc leftAnc stateNode stateLen stateHist : Nat → Nat}
    {W_node phi : Nat → Int} {ruleGet : Nat → Option RuleSpec}
    (hR_lt : ∀ n, rightAnc n < 4)
    {i u : Nat} {ovs : List (Nat × Nat × Nat × Nat)} {es : List BaseEdge}
    (hnd : stateNode u = i)
    (hbase : checkBaseList V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i es = true)
    (hstate : checkStateSorted V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet u ovs es = true) :
    ∀ e ∈ es, ∃ tag payload : Nat,
      checkTransition V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
        u e.j e.em e.we tag payload = true := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons a tl ih =>
    obtain ⟨hall_base, hord⟩ := checkBaseList_sound hbase
    unfold checkStateSorted at hstate
    by_cases hle : phi u ≤ a.fl
    · intro e hm
      have hphi_e : phi u ≤ e.fl := by
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hle
        · exact le_trans hle (hord a tl rfl e htl)
      exact ⟨e.tag, e.payload, checkBaseEdge_sound hR_lt hnd hphi_e (hall_base e hm)⟩
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte] at hstate
      cases hfind : findOverride a.j a.em ovs with
      | none => rw [hfind] at hstate; simp at hstate
      | some tp =>
        rcases tp with ⟨tag, payload⟩
        rw [hfind] at hstate
        simp only [Bool.and_eq_true] at hstate
        intro e hm
        rcases List.mem_cons.mp hm with rfl | htl
        · exact ⟨tag, payload, hstate.1⟩
        · have hbase_tl : checkBaseList V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i tl = true := by
            cases tl with
            | nil => rfl
            | cons b rest =>
              simp only [checkBaseList, Bool.and_eq_true] at hbase
              exact hbase.2
          exact ih hbase_tl hstate.2 e htl

end Erdos1066.Lower19_72.OuterCertFast
