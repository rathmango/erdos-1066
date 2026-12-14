module

public import Erdos1066.Lower19_72_R32Choice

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


theorem tick_zero (w : FrozenState) (h : w.total ≤ 1) :
    (if w.total = 1 then tick w else 0) = tick w := by
  unfold tick
  split_ifs <;> omega

theorem simulate {s : FrozenState} {c : V10ColState} {b : FrozenBranch} (side : Bool)
    (hc : c ≠ .st3) (hp : s.prev ≠ .st3) (hb : b ∈ frozenBranches s (k+2) c)
    (h60 : b.set60 = false) (hs : s.has60 = false)
    (ht : a + (frozenAdvance s (k+2) c b).total ≤ 1)
    (hl : c = .st1L → s.prev = .st2 ∨ s.prev = .st1R)
    (hr : s.prev = .st1R → c = .st2 ∨ c = .st1L)
    (hn : s.reqNext = true → c = .st2) :
    ∃ ag, (project side a (k+1) (frozenAdvance s (k+2) c b),
      b.params s c,b.budget.exists,b.budget.value,b.addTele,false,ag) ∈
      s3_frozenNo3 1 side (project side a k s) (min 4 k+2) c := by
  rw [after_total hb h60 hs, ← add_assoc] at ht
  let w := project side a k s
  let j := min 4 k+2
  have hl' : ¬ (c == .st1L && !(w.prev == .st2 || w.prev == .st1R)) = true := by
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
    rintro ⟨he,h⟩
    change (s.prev == .st2 || s.prev == .st1R) = false at h
    rcases hl he with e|e <;> simp [e] at h
  have hr' : ¬ (w.prev == .st1R && !(c == .st2 || c == .st1L)) = true := by
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
    rintro ⟨he,h⟩
    rcases hr he with e|e <;> simp [e] at h
  have hn' : ¬ (w.reqNext && c != .st2) = true := by
    rw [Bool.and_eq_true]
    exact fun ⟨h,e⟩ => by simp [hn h] at e
  have hAge := after_age (side := side) hc hp hb h60 ht
  unfold s3_frozenNo3
  rw [ite_eq_right (mt beq_iff_eq.mp hc),ite_eq_right hl',ite_eq_right hr',ite_eq_right hn']
  by_cases h0 : c = .st0
  · subst c
    simp only [frozenBranches,↓reduceIte,List.mem_singleton] at hb
    subst b
    have he : frozenEntry s (k+2) .st0 = ⟨0,s.ageStep,s.leftBusy⟩ := by
      simp [frozenEntry,frozenMulti]
    rw [he] at ht hAge ⊢
    change a + s.total + 0 ≤ 1 at ht
    rw [Nat.add_zero] at ht
    simp only [ageOut,↓reduceIte,add_zero] at hAge
    refine ⟨(if a + s.total = 1 then tick w else 0),?_⟩
    simp only [beq_self_eq_true,↓reduceIte,projected_total,not_lt.mpr ht,beq_iff_eq,
      List.mem_singleton]
    unfold tick at hAge
    simp only [projected_total] at hAge
    simp only [w,tick,projected_total,hAge]
    simp only [project,frozenAdvance_zero_total]
    cases side <;> rfl
  rw [ite_eq_right (mt beq_iff_eq.mp h0)]
  have hev := entry_eq s side k a c hc
  obtain ⟨d,age,fl,he⟩ : ∃ d age fl, entry w j c = (d,age,fl) := by
    generalize entry w j c = y
    obtain ⟨d,age,fl⟩ := y
    exact ⟨_,_,_,rfl⟩
  change (entry w j c).1 = _ ∧ (entry w j c).2.1 = _ ∧ (side = false → (entry w j c).2.2 = _) at hev
  rw [he] at hev
  obtain ⟨hd,ha,hf⟩ := hev
  dsimp only at hd; subst d
  obtain ⟨hclose,f,hf',hrow⟩ := choice hc hp h0 hb h60 (tick w) age fl side ha hf
  have hrow' : (b.budget.exists,b.budget.value,b.uS,b.uR,b.reqNext,b.addTele,false,ageOut b (tick w),f,b.atR) ∈
      rows w c j (frozenEntry s (k+2) c).add age fl := hrow
  refine ⟨ageOut b (tick w),?_⟩
  have hbe : ∀ i : ℕ, (i == 1) = decide (i = 1) := fun i => Bool.eq_iff_iff.mpr (by simp)
  simp only [entry,tick,w,j] at he
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    and_assoc,hbe, show ¬ (1 ≥ 2 : Prop) by decide, ↓reduceIte]
  simp only [he]
  refine List.mem_filterMap.mpr ⟨_,hrow',?_⟩
  have hcnt : (if a+s.total+b.addTele = 1 then (1,0,false) else (a+s.total,b.addTele,false)) =
      (a+s.total+b.addTele,0,false) := by split <;> simp only [Prod.mk.injEq,and_true] <;> omega
  have hbusy : (if side then false else f) = (if side then false else b.busy) := by
    cases side
    · exact hf' rfl
    · rfl
  have hx := nextX s side k c hp
  have hq := qext hc
  simp only [beq_iff_eq] at hq
  simp only [project] at hAge
  simp only [w,project,Bool.false_or,Bool.false_and,Bool.false_eq_true,false_and,↓reduceIte,Nat.zero_add,Nat.max_zero,
    not_lt.mpr ht,hcnt,hbusy,hq,hclose,hAge,FrozenBranch.params,after_total hb h60 hs,
    ← add_assoc]
  simp only [frozenAdvance,hx,h0,↓reduceIte]
  rfl
variable (x : SubStripCtx C r off N)

def state (side hex : Bool) (j : ℕ) :=
  if side then subEffRawState x hex j else
  { x.subRawState j with prev := subEffCol x false hex j, inOneX := if subEffCol x false hex j = .st1R ∧ x.subColState j = .st1X then 0 else (x.subRawState j).inOneX }

def col (side hex : Bool) (j : ℕ) := if side then x.subColState j else subEffCol x false hex j

theorem total_eq (side hex : Bool) (j : ℕ) :
    (state x side hex j).total = (x.subRawState j).total ∧
    (state x side hex j).age = (x.subRawState j).age ∧
    (state x side hex j).has60 = (x.subRawState j).has60 ∧
    (state x side hex j).leftBusy = (x.subRawState j).leftBusy ∧
    (state x side hex j).reqNext = (x.subRawState j).reqNext := by
  cases side <;> rcases j with _|_|j <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem lprev (hex : Bool) (hk : k+1 < N) : state x false hex k = x.subRawState k := by
  simp [state,subEffCol,show k+1 ≠ N by omega,← x.subRawState_prev]
  rw [ite_eq_right (show ¬ ((x.subRawState k).prev = .st1R ∧ (x.subRawState k).prev = .st1X) by rintro ⟨h1,h2⟩; cases h1.symm.trans h2)] 

theorem rprev (hex : Bool) (j : ℕ) : (state x true hex j).prev = subEffCol x hex false j := by
  rcases j with _|_|j
  · rfl
  · change (x.subRawState 1).prev = _
    simp [x.subRawState_prev,subEffCol]
  · change (x.subRawState (j+2)).prev = _
    simp [x.subRawState_prev,subEffCol]

theorem p2 (side hex : Bool) (j : ℕ) :
    (state x side hex j).prev = .st2 ↔ x.subColState j = .st2 := by
  cases side
  · change subEffCol x false hex j = _ ↔ _
    simp only [subEffCol]; split_ifs <;> simp_all
  · rw [rprev]; simp only [subEffCol]; split_ifs with h <;> first | simp [h.2.2] | simp_all

theorem updatePP (s : FrozenState) (c q : V10ColState) (n : ℕ)
    (he : q = .st2 ↔ s.prevPrev = .st2) :
    frozenBranches {s with prevPrev := q} n c = frozenBranches s n c := by
  have he' : frozenEntry {s with prevPrev := q} n c = frozenEntry s n c := by
    simp only [frozenEntry, he, FrozenState.ageStep,FrozenState.total]
    split_ifs <;> rfl
  simp only [frozenBranches,he',he]


theorem mapped (side hex : Bool) (hk : k+1 < N) :
    frozenBranches (state x side hex k) (k+2) (col x side hex (k+1)) =
      frozenBranches (x.subRawState k) (k+2) (x.subColState (k+1)) ∧
    frozenAdvance (state x side hex k) (k+2) (col x side hex (k+1)) (x.subRawBranch k) =
      state x side hex (k+1) := by
  cases side
  · rw [lprev x hex hk]
    change frozenBranches _ _ (subEffCol x false hex (k+1)) = _ ∧
      frozenAdvance _ _ (subEffCol x false hex (k+1)) _ = _
    by_cases h : k+1+1 = N ∧ hex = true ∧ x.subColState (k+1) = .st1X
    · have he : subEffCol x false hex (k+1) = .st1R := by simp [subEffCol,h]
      rw [he,h.2.2]
      constructor
      · simp [frozenBranches,frozenEntry,frozenMulti,V10ColState.hasL]
      · simp only [state, Bool.false_eq_true,↓reduceIte,he,h.2.2,
          SubStripCtx.subRawState, frozenAdvance, frozenNextOneX, SubStripCtx.subRawBranch]
        simp
    · have he : subEffCol x false hex (k+1) = x.subColState (k+1) := by
        simp only [subEffCol,Bool.false_eq_true,false_and,and_false,h,↓reduceIte]
      rw [he]
      refine ⟨rfl,?_⟩
      simp only [state, Bool.false_eq_true,↓reduceIte,he]
      simp only [← x.subRawState_prev]
      have hn : ¬ ((x.subRawState (k+1)).prev = .st1R ∧ (x.subRawState (k+1)).prev = .st1X) := by rintro ⟨h1,h2⟩; cases h1.symm.trans h2
      rw [ite_eq_right hn]
      rfl
  · change frozenBranches (subEffRawState x hex k) _ _ = _ ∧ frozenAdvance (subEffRawState x hex k) _ _ _ = _
    rcases k with _|_|k
    · by_cases h : hex = true ∧ x.subColState 0 = .st1X
      · have he : subEffCol x hex false 0 = .st1L := by simp [subEffCol,h.1,h.2]
        constructor
        · simp [subEffRawState,he,SubStripCtx.subRawState,frozenInit,frozenEntry,frozenBranches,h.2,col,FrozenState.ageStep,FrozenState.total,V10ColState.hasR]
        · simp [state,col,subEffRawState,he,SubStripCtx.subRawState,SubStripCtx.subRawBranch,
            frozenAdvance,frozenNextOneX,frozenMulti,frozenInit,h.2,FrozenState.total]
      · have he : subEffCol x hex false 0 = x.subColState 0 := by simp [subEffCol,h]
        simp only [state,col,subEffRawState,↓reduceIte,he,← x.subRawState_prev]
        exact ⟨trivial,rfl⟩
    · have h2 : (subEffCol x hex false 0 = .st2) = (x.subColState 0 = .st2) := by
        rw [← rprev]; exact propext (p2 x true hex 0)
      constructor
      · change frozenBranches {x.subRawState 1 with prevPrev := subEffCol x hex false 0}
          _ (x.subColState (0+1+1)) = _
        apply updatePP
        rw [x.subRawState_prevPrev 0,h2]
      · rfl
    · exact ⟨rfl,rfl⟩
theorem col2 (side hex : Bool) (j : ℕ) :
    col x side hex j = .st2 ↔ x.subColState j = .st2 := by
  cases side
  · exact p2 x false hex j
  · rfl

theorem actual (side hex : Bool) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hk : k+1 < N) (ht : a + (x.subRawState (N-1)).total ≤ 1) :
    let b := x.subRawBranch k
    let s := state x side hex k
    let c := col x side hex (k+1)
    ∃ ag, (project side a (k+1) (state x side hex (k+1)), b.params s c,
      b.budget.exists,b.budget.value,b.addTele,false,ag) ∈
        s3_frozenNo3 1 side (project side a k s) (min 4 k+2) c := by
  obtain ⟨hbr,had⟩ := mapped x side hex hk
  obtain ⟨hb,_,h60⟩ := x.subRawBranch_spec hsm hk
  rw [← hbr] at hb
  obtain ⟨hme,hr,hl⟩ := x.sub_merged_iff_states hsm hk
  have hleft : col x side hex (k+1) = .st1L ↔ x.subColState (k+1) = .st1L := by
    cases side
    · simp only [col,subEffCol]; split_ifs <;> simp_all
    · rfl
  have hright : (state x side hex k).prev = .st1R ↔ x.subColState k = .st1R := by
    cases side
    · rw [lprev x hex hk,x.subRawState_prev]
    · rw [rprev]; simp only [subEffCol]; split_ifs with h <;> first | simp [h.2.2] | simp_all
  dsimp only
  rw [← had]
  apply simulate side _ _ hb h60
  · rw [(total_eq x side hex k).2.2.1]
    exact x.subRawState_has60_false hsm (by omega)
  · rw [had,(total_eq x side hex (k+1)).1]
    have := x.subRawState_total_mono hsm (n₁ := k+1) (n₂ := N-1) (by omega) (by omega)
    omega
  · rw [hleft,hright,p2]; exact fun h => (hme (hl h)).1
  · rw [hright,hleft,col2]; exact fun h => (hme (hr h)).2
  · rw [(total_eq x side hex k).2.2.2.2,col2]
    exact fun h => (x.subRawState_reqNext hsm (by omega) h).2
  · cases side
    · exact subEffCol_ne_st3 x hsm false hex (k+1)
    · exact x.sub_colState_ne_st3 hsm _
  · cases side
    · rw [lprev x hex hk,x.subRawState_prev]
      exact x.sub_colState_ne_st3 hsm _
    · rw [rprev]; exact subEffCol_ne_st3 x hsm hex false _
variable (x : SubStripCtx C r off N)

def pipe (p c : V10ColState) (b : FrozenBranch) :=
  p == .st2 && c == .st2 && !b.budget.exists

def nextNC (p c : V10ColState) (b : FrozenBranch) (nc : ℕ) :=
  if c == .st0 || (b.addTele > 0 && !pipe p c b) then 0 else if pipe p c b && nc == 1 then 1 else nc

def nextL (k : ℕ) (p c : V10ColState) (b : FrozenBranch) (l : ℕ) :=
  let j := min 4 k + 2
  let pl := p == .st2 && c == .st2 && b.budget.exists && b.budget.value == 2 && b.addTele == 0
  if l == 3 then 3 else if j == 2 && l == 1 && pl then 2 else if j == 3 && l == 2 && pipe p c b then 3 else 0

def nc (a : ℕ) : ℕ → ℕ
  | 0 => if a == 0 then 1 else 0
  | j+1 => nextNC (x.subColState j) (x.subColState (j+1)) (x.subRawBranch j) (nc a j)

def l1 : ℕ → ℕ
  | 0 => if x.subColState 0 == .st2 then 1 else 0
  | j+1 => nextL j (x.subColState j) (x.subColState (j+1)) (x.subRawBranch j) (l1 j)

theorem nc_le (a j : ℕ) : nc x a j ≤ 1 := by
  induction j with
  | zero => rw [nc]; split <;> decide
  | succ j ih => rw [nc,nextNC]; split_ifs <;> omega

theorem l1_le (j : ℕ) : l1 x j ≤ 3 := by
  induction j with
  | zero => rw [l1]; split <;> decide
  | succ j ih => rw [l1,nextL]; split_ifs <;> omega

def ctrl (side hex : Bool) (a k : ℕ) := project side a k (state x side hex k)

theorem bound (side hex : Bool) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hk : k < N) (ht : a + (x.subRawState (N-1)).total ≤ 1) :
    s3_fsBound (ctrl x side hex a k) = true := by
  have hm := x.subRawState_total_mono hsm (n₁ := k) (n₂ := N-1) (by omega) (by omega)
  have ha := x.subRawState_age_lower hsm hk
  obtain ⟨he,he',_⟩ := total_eq x side hex k
  simp only [ctrl,project,s3_fsBound, Bool.and_eq_true,decide_eq_true_eq,he,he']
  split <;> omega

def gl (hex : Bool) (k : ℕ) :=
  s3L_gidOf (min 4 k) (ctrl x false hex 0 k) (l1 x k) (nc x 0 k)
def gr (hex : Bool) (a cls k : ℕ) :=
  s3R_gidOf cls (min 4 k) (ctrl x true hex a k) (nc x a k)

theorem bits (side hex : Bool) (j : ℕ) :
    ((ctrl x side hex a j).prev == .st2) = (x.subColState j == .st2) ∧
    (col x side hex (j+1) == .st2) = (x.subColState (j+1) == .st2) ∧
    (col x side hex (j+1) == .st0) = (x.subColState (j+1) == .st0) := by
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  · simp only [beq_iff_eq]; exact p2 x side hex _
  · simp only [beq_iff_eq]; exact col2 x side hex _
  · cases side
    · simp only [beq_iff_eq,col,subEffCol]; split_ifs <;> simp_all
    · rfl

theorem lmem (hex : Bool) (hsm : x.subConc 0 (N+1) < 600*ddeg) (hk : k+1 < N) :
    (gl x hex (k+1), (x.subRawBranch k).params (x.subRawState k) (subEffCol x false hex (k+1))) ∈
      s3L_step (min 4 k) (ctrl x false hex 0 k) (l1 x k) (nc x 0 k) (subEffCol x false hex (k+1)) := by
  have ht := x.sub_raw_total_le_one hsm (n := N-1) (by omega)
  obtain ⟨ag,hm⟩ := actual x false hex hsm hk (a := 0) (by omega)
  rw [s3L_step]
  refine List.mem_map.mpr ⟨_,hm,?_⟩
  obtain ⟨hp,hc,hz⟩ := bits x (a := 0) false hex k
  change (subEffCol x false hex (k+1) == .st2) = _ at hc
  change (subEffCol x false hex (k+1) == .st0) = _ at hz
  simp only [gl,hp,hc,hz,show min 4 (min 4 k + 1) = min 4 (k+1) by omega,
    l1,nc,nextNC,nextL,pipe]
  simp only [lprev x hex hk]
  rfl

theorem rmem (hex : Bool) (cls : ℕ) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (ht : a + (x.subRawState (N-1)).total ≤ 1) (hk : k+1 < N) :
    (gr x hex a cls (k+1), (x.subRawBranch k).params (subEffRawState x hex k) (x.subColState (k+1))) ∈
      s3R_step cls (min 4 k) (ctrl x true hex a k) (nc x a k) (x.subColState (k+1)) := by
  obtain ⟨ag,hm⟩ := actual x true hex hsm hk ht
  rw [s3R_step]
  refine List.mem_map.mpr ⟨_,hm,?_⟩
  obtain ⟨hp,hc,hz⟩ := bits x (a := a) true hex k
  simp only [gr,hp,show min 4 (min 4 k + 1) = min 4 (k+1) by omega,
    nc,nextNC,pipe]
  rfl
