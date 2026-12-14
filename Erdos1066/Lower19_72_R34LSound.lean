module

public import Erdos1066.Lower19_72_R34LDecode
public import Erdos1066.Lower19_72_R34LPartA
public import Erdos1066.Lower19_72_R34LPartB
public import Erdos1066.Lower19_72_R34LPartC
public import Erdos1066.Lower19_72_R34LPartD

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
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Clean34
open R33

attribute [local irreducible] s3B_gidOf s3A_gidOf s3_gFS s3_gMeta s3_gKc table links
noncomputable section
theorem closure {g : ℕ} (hg : g < s3_OFFL) : check g = true := by
  change g < 3745 at hg
  by_cases h : g < 900
  · exact allA (Nat.zero_le g) h
  by_cases h' : g < 1788
  · exact allB (by omega) h'
  by_cases h'' : g < 2988
  · exact allC (by omega) h''
  exact allD (by omega) hg

theorem agreement {k g : ℕ} {s : FrozenState} (h : Good k g s) :
    if g < s3_NA then (da g).idx = (left (da g)).idx s
    else (db g).idx = (right (db g)).idx s := by
  have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (closure h.1) _ h.2.2)).1
  split <;> rename_i he <;> simpa only [he,↓reduceIte,decide_eq_true_eq] using hh

theorem advanceGood {k g : ℕ} {s y : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (h : Good k g s) (hc : g < s3_NA → c ≠ .st3)
    (ht : (b,y) ∈ frozenTransitions 3 s (min 4 k + 2) c) :
    let mv := hop g c (par s b c false)
    advanceMark (min 4 k) s c b y (mark g) = mv.map mark ∧
      ∀ j, mv = some j → Good (k+1) j y := by
  have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (closure h.1) _ h.2.2)).2
  have hu := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hh _ (allCols c))
  have hw := hu.resolve_left (by simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]; exact fun e => hc e.1 e.2)
  rw [h.2.1] at hw
  have he := List.all_eq_true.mp hw (b,y) ht
  simp only [arcOK,h.2.1,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨he.1,?_⟩
  intro j hj
  have hj' := he.2
  rw [hj] at hj'
  simp only [Option.all_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.any_eq_true] at hj'
  obtain ⟨⟨hj1,hj2⟩,u,hu,rfl⟩ := hj'
  exact ⟨hj1,hj2.trans (by omega),hu⟩

def scan (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (B : Bool) : ℕ → Option (Left ⊕ Right)
 | 0 => some (firstMark B (beginCol C r))
 | k+1 => (scan C r B k).bind
     (advanceMark (min 4 k) (st C r k) (nextCol C r k) (br C r k) (st C r (k+1)))

def accept (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (B : Bool) (n : ℕ) : Prop :=
  let N := intLen C r - 3
  let y := st C r N
  if B then ∃ x : Right, scan C r true N = some (.inr x) ∧ x.ph ≠ 0 ∧ s3CidIdx n = x.idx y
  else ∃ x : Left, scan C r false N = some (.inl x) ∧ x.total = 3 ∧ s3CidIdx n = x.idx y

def Band (B : Bool) (g : ℕ) := if B then s3_OFFB ≤ g else g < s3_NA

def Walk (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (B : Bool) (k : ℕ) (z : ℕ → ℕ) :=
  z 0 = initG B (beginCol C r) ∧
  (∀ i ≤ k, Good i (z i) (st C r i) ∧ Band B (z i)) ∧
  (∀ i < k, (z (i+1),corrected C r i) ∈ links (z i) (nextCol C r i))

variable {B : Bool}
structure Setup (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (B : Bool) : Prop where
  hs : CleanStrip C r
  hd : 4 ≤ intLen C r
  hh : hReal C r ≤ 3
  ha : B = false → NoTriple C r

theorem Setup.base (u : Setup C r B) :
    let g := initG B (beginCol C r)
    Good 0 g (st C r 0) ∧ mark g = firstMark B (beginCol C r) ∧ Band B g := by
  rw [initialState u.hs u.hd u.hh]
  exact initialGood B _ (r30_effectiveFirst_ne_st1L _)
    (fun he => r30_effectiveFirst_ne_st3 (u.ha he 0 (by have := u.hd; omega)))

theorem Setup.one (u : Setup C r B) {k g : ℕ} (hk : k < intLen C r - 3)
    (hg : Good k g (st C r k)) (hb : Band B g) (he : scan C r B k = some (mark g)) :
    let mv := hop g (nextCol C r k) (corrected C r k)
    scan C r B (k+1) = mv.map mark ∧
      ∀ j, mv = some j → Good (k+1) j (st C r (k+1)) ∧ Band B j := by
  have hc : g < s3_NA → nextCol C r k ≠ .st3 := by
    intro h
    cases B
    · exact nextNo (u.ha rfl) hk
    · exact (not_lt.mpr (show s3_OFFB ≤ g from hb) h).elim
  have hh := advanceGood hg hc (transition u.hs u.hh hk)
  rw [correctParam hk] at hh
  rw [scan,he,Option.bind_some]
  refine ⟨hh.1,fun j hj => ⟨hh.2 j hj,?_⟩⟩
  have hm := (hopIff hg.1).mp hj
  cases B
  · have hv : g < s3_NA := hb
    rw [links,ite_eq_left hv] at hm
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (va hv).2
    exact (s3A_step_mem 0 h1 h2 h3 h4 h5 h6 (show (da g).g < s3_NA by rw [(va hv).1]; exact hv) (hc hv) hm).1
  · have hv : s3_OFFB ≤ g := hb
    rw [links,ite_eq_right (not_lt.mpr hv)] at hm
    obtain ⟨he',h1,h2,h3,h4,h5,h6,h7,h8⟩ := vb hv hg.1
    exact (s3B_step_mem 0 (phB := (db g).ph) h1 h2 h3 h4 h5 h6 h7 h8
      (show (db g).g < s3_OFFL by rw [he']; exact hg.1) hm).1

theorem walkIff (u : Setup C r B) {k : ℕ} (hk : k ≤ intLen C r - 3) (v : Left ⊕ Right) :
    scan C r B k = some v ↔ ∃ z, Walk C r B k z ∧ mark (z k) = v := by
  induction k generalizing v with
  | zero =>
    rw [scan,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨fun _ => initG B (beginCol C r),⟨rfl,fun i hi => by
        rw [show i = 0 by omega]; exact ⟨u.base.1,u.base.2.2⟩,fun i hi => by omega⟩,u.base.2.1⟩
    · rintro ⟨z,hz,rfl⟩
      rw [hz.1,u.base.2.1]
  | succ k ih =>
    constructor
    · intro he
      have hs : ∃ w, scan C r B k = some w := by
        cases hw : scan C r B k with
        | none => rw [scan,hw] at he; cases he
        | some w => exact ⟨_,rfl⟩
      obtain ⟨w,hw⟩ := hs
      obtain ⟨z,hz,rfl⟩ := (ih (by omega) w).mp hw
      obtain ⟨hg,hb⟩ := hz.2.1 k le_rfl
      obtain ⟨hm,ht⟩ := u.one hk hg hb hw
      rw [hm] at he
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp he
      let y := fun i => if i ≤ k then z i else j
      have hy (i) (hi : i ≤ k) : y i = z i := ite_eq_left hi
      have hl : y (k+1) = j := ite_eq_right (by omega)
      refine ⟨y,⟨(hy 0 (Nat.zero_le _)).trans hz.1,?_,?_⟩,by rw [hl]⟩
      · intro i hi
        by_cases hi' : i ≤ k
        · rw [hy i hi']; exact hz.2.1 i hi'
        rw [show i = k+1 by omega,hl]; exact ht j hj
      · intro i hi
        by_cases hi' : i < k
        · rw [hy i (by omega),hy _ hi']; exact hz.2.2 i hi'
        rw [show i = k by omega,hl,hy k le_rfl]
        exact (hopIff hg.1).mp hj
    · rintro ⟨z,hz,rfl⟩
      have hw := (ih (by omega) (mark (z k))).mpr
        ⟨z,⟨hz.1,fun i hi => hz.2.1 i (by omega),fun i hi => hz.2.2 i (by omega)⟩,rfl⟩
      obtain ⟨hg,hb⟩ := hz.2.1 k (by omega)
      rw [(u.one hk hg hb hw).1,(hopIff hg.1).mpr (hz.2.2 k (by omega))]
      rfl
