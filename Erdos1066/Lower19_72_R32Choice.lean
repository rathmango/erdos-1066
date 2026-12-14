module

public import Erdos1066.Lower19_72_R32Exit

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
set_option autoImplicit false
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
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Corner
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
variable {off N k a : ℕ}


abbrev Row := Bool × ℕ × Bool × Bool × Bool × ℕ × Bool × ℤ × Bool × Fin 3

def rows (s : FrozenState) (c : V10ColState) (j inc : ℕ) (ag : ℤ) (fl : Bool) : List Row :=
  if s.prev = .st2 ∧ c = .st2 then
    let b := (true, 2, false, false, false, inc, false, ag, fl, (0 : Fin 3))
    if inc = 0 then [b, (false, 0, false, false, false, 1, false, 0, fl || decide (j < 4), 0)]
    else [b]
  else if s.prev = .st1R ∧ c = .st2 then
    if s.prevPrev = .st2 then
      let b := (true, 2, true, false, false, inc, false, ag, fl, (0 : Fin 3))
      if inc = 0 then [b, (true, 3, false, false, false, 1, false, -1, fl || decide (j < 5), 1)]
      else [b]
    else [(true, 3, false, false, false, inc, false, ag, fl, 0)]
  else if s.prev = .st2 ∧ c = .st1L then
    [(true, 2, false, true, true, inc, false, ag, fl, 0),
      (true, 3, false, false, false, inc, false, ag, fl, if s.atR.val = 1 then 2 else 0)]
  else if s.prev = .st1R ∧ c = .st1L then
    [(true, 3, false, false, false, inc, false, ag, fl, 0)]
  else [(false, 0, false, false, false, inc, false, ag, fl, 0)]

def ageOut (b : FrozenBranch) (ag : ℤ) := if b.addTele = 0 then ag else b.age

theorem choice {s : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hc : c ≠ .st3) (hp : s.prev ≠ .st3) (h0 : c ≠ .st0)
    (hb : b ∈ frozenBranches s (k+2) c) (h60 : b.set60 = false)
    (ag ag' : ℤ) (fl side : Bool)
    (ha : let e := frozenEntry s (k+2) c
          ag' = if e.add = 0 then ag else e.age)
    (hf : side = false → fl = (frozenEntry s (k+2) c).busy) :
    b.closeNow = false ∧ ∃ f : Bool, (side = false → f = b.busy) ∧
    (b.budget.exists,b.budget.value,b.uS,b.uR,b.reqNext,b.addTele,false,ageOut b ag,f,b.atR) ∈
      rows s c (min 4 k + 2) (frozenEntry s (k+2) c).add ag' fl := by
  have h4 : (min 4 k + 2 < 4) = (k + 2 < 4) := propext (by omega)
  have h5 : (min 4 k + 2 < 5) = (k + 2 < 5) := propext (by omega)
  simp only [frozenBranches,h0,hc,hp,↓reduceIte] at hb
  dsimp only at ha
  subst ag'
  generalize frozenEntry s (k+2) c = e at hb hf ⊢
  simp only [rows, h4, h5]
  split_ifs at hb ⊢ <;> simp only [List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hb ⊢ <;>
    (repeat' first | subst b | cases_type Or) <;>
    try contradiction
  all_goals
    simp only [ageOut, FrozenBudget.exists, FrozenBudget.value, *, ↓reduceIte,
      Prod.mk.injEq, true_and,and_true, Bool.true_eq_false, Bool.false_eq_true,
      and_false, Nat.zero_add, Nat.one_ne_zero, false_and, false_or,or_false, exists_eq_right]
    intro h
    simp [hf h]
def clip (side : Bool) (q : Fin 3) : Fin 3 :=
  if side then if q.val > 0 then 2 else 0 else q

def project (side : Bool) (a k : ℕ) (s : FrozenState) : FrozenState :=
  { s with rClosed := a + s.total, rTele := 0, has60 := false
           leftBusy := if side then false else s.leftBusy
           inOneX := clip side s.inOneX
           age := if a = 0 then min 2 s.age else min 2 k }

def tick (s : FrozenState) : ℤ := if s.total > 0 then min 2 (s.age + 1) else 0

theorem projected_total (s : FrozenState) (side : Bool) :
    (project side a k s).total = a + s.total := by simp [project,FrozenState.total,runDefect]

theorem nextX (s : FrozenState) (side : Bool) (k : ℕ) (c : V10ColState) (hp : s.prev ≠ .st3) :
    clip side (frozenNextOneX s (k+2) c) =
    clip side (if c = .st1X ∧ s.prev = .st2 then
      (if min 4 k + 2 - 1 ≤ 2 then 1 else 2) else
      if c = .st1X ∧ (clip side s.inOneX).val > 0 then clip side s.inOneX else 0) := by
  have hk : (min 4 k + 2 - 1 ≤ 2) = (k + 2 - 1 ≤ 2) := propext (by omega)
  simp only [frozenNextOneX, frozenMulti, hp, or_false,decide_eq_true_eq,hk]
  by_cases h : c = .st1X
  · by_cases h' : s.prev = .st2
    · simp [h,h']
    · simp only [h,h',and_false,true_and,↓reduceIte]
      generalize s.inOneX = x
      fin_cases x <;> cases side <;> rfl
  · simp [h]

def entry (s : FrozenState) (j : ℕ) (c : V10ColState) : ℕ × ℤ × Bool :=
  if s.inOneX.val > 0 ∧ c = .st2 then (1, 0, s.leftBusy || decide (s.inOneX.val = 1))
  else if s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧ c = .st2 ∧ s.atR.val ≠ 2 then
    (1, -1, s.leftBusy || decide (j < 5))
  else (0, tick s, s.leftBusy)

theorem entry_eq (s : FrozenState) (side : Bool) (k a : ℕ) (c : V10ColState)
    (hc : c ≠ .st3) :
    let e := frozenEntry s (k+2) c
    let w := project side a k s
    let v := entry w (min 4 k+2) c
    v.1 = e.add ∧ v.2.1 = (if e.add = 0 then tick w else e.age) ∧
      (side = false → v.2.2 = e.busy) := by
  have h5 : (min 4 k + 2 < 5) = (k + 2 < 5) := propext (by omega)
  have ho : ((project side a k s).inOneX.val > 0) = (s.inOneX.val > 0) := by
    change ((clip side s.inOneX).val > 0) = _
    generalize s.inOneX = x
    cases side <;> fin_cases x <;> decide
  simp only [entry,ho,frozenEntry,hc, frozenMulti,or_false,decide_eq_true_eq,↓reduceIte,h5]
  simp only [project]
  by_cases ho1 : s.inOneX.val > 0 ∧ c = .st2
  · cases side <;> simp [ho1.1,ho1.2,clip]
  simp only [ho1,↓reduceIte]
  by_cases h2 : s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧ c = .st2 ∧ s.atR.val ≠ 2
  · cases side <;> simp [h2]
  simp only [h2,↓reduceIte]; cases side <;> simp

theorem age_rule {s : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hc : c ≠ .st3) (hp : s.prev ≠ .st3) (hb : b ∈ frozenBranches s (k+2) c)
    (h60 : b.set60 = false) (hz : b.addTele = 0) : b.age = s.ageStep := by
  have he : (frozenEntry s (k+2) c).add = 0 → (frozenEntry s (k+2) c).age = s.ageStep := by
    simp only [frozenEntry,hc,↓reduceIte]
    split_ifs <;> simp
  simp only [frozenBranches,hc,hp,↓reduceIte] at hb
  generalize frozenEntry s (k+2) c = e at hb he
  split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
    (repeat' first | subst b | cases_type Or) <;>
    first | exact he hz | contradiction

theorem after_total {s : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s (k+2) c) (h60 : b.set60 = false) (hs : s.has60 = false) :
    (frozenAdvance s (k+2) c b).total = s.total + b.addTele := by
  by_cases h0 : c = .st0
  · subst c
    simp [frozenBranches] at hb
    subst b
    simp [frozenAdvance_zero_total,frozenEntry,frozenMulti]
  · simp [frozenAdvance,FrozenState.total,runDefect,h0,h60,hs,add_assoc]

theorem after_age {side : Bool} {s : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hc : c ≠ .st3) (hp : s.prev ≠ .st3) (hb : b ∈ frozenBranches s (k+2) c)
    (h60 : b.set60 = false)
    (ht : a + s.total + b.addTele ≤ 1) :
    (if a + s.total + b.addTele = 1 then ageOut b (tick (project side a k s)) else 0) =
    (if a = 0 then min 2 b.age else min 2 ((k+1 : ℕ) : ℤ)) := by
  by_cases hz : b.addTele = 0
  · rw [ageOut,ite_eq_left hz,age_rule hc hp hb h60 hz,tick,projected_total]
    simp only [project, FrozenState.ageStep]
    split_ifs <;> omega
  have hn : b.age < 1 := by
    by_contra! h
    have := (frozenBranch_age_pos_spec hb h).2.1
    omega
  rw [ageOut,ite_eq_right hz]
  split_ifs <;> omega
