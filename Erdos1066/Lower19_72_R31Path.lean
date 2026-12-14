module

public import Erdos1066.Lower19_72_R30B
public import Erdos1066.Lower19_72_CertRule_S3

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
-- DirectClean lines 11–15
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- DirectClean lines 28–104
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
-- DirectClean lines 158–235
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

theorem assocRefl {K : Type} [DecidableEq K] (P : List (List (K × ℤ))) :
    poolLeBool AssocDP.leBool P P = true := by
  refine List.all_eq_true.mpr fun d hd => List.any_eq_true.mpr ⟨d, hd, ?_⟩
  refine List.all_eq_true.mpr fun p hp => ?_
  rw [Bool.or_eq_true]; right
  exact List.any_eq_true.mpr ⟨p, hp, by simp⟩

def advance (p : RunColParams) (d : DP10) : DP10 :=
  (stepColP p d).filter fun q => decide (NEG / 2 < q.2)

theorem advance_ok (p : RunColParams) (d : DP10) :
    DP10.leShiftBool 0 (advance p d) (stepColP p d) = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨h,h'⟩ := List.mem_filter.mp hq
  exact List.any_eq_true.mpr ⟨q, h, by simp [h']⟩

structure Path where
  start : List DP10
  param : ℕ → RunColParams
  len : ℕ

def Path.run (p : Path) : ℕ → List DP10
  | 0 => p.start
  | k+1 => (p.run k).map (advance (p.param k))

def Path.edges (p : Path) (off : ℕ) :=
  (List.range p.len).map (fun k => (off+k,off+(k+1),p.param k))

def Path.pools (p : Path) := List.ofFn (fun i : Fin (p.len+1) => p.run i.val)

def Path.table (p : Path) : FixPoolTable := ⟨p.pools, p.edges 0⟩

def Path.both (p q : Path) : FixPoolTable :=
  ⟨p.pools ++ q.pools, p.edges 0 ++ q.edges (p.len+1)⟩

theorem Path.mem (p : Path) (off k : ℕ) (h : k < p.len) :
    (off+k,off+(k+1),p.param k) ∈ p.edges off :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩

theorem Path.edge (p : Path) (k : ℕ) (h : k < p.len) :
    (k,k+1,p.param k) ∈ p.table.edges := by
  simpa only [table, Nat.zero_add] using p.mem 0 k h

theorem Path.check (p : Path) (off : ℕ) (T : FixPoolTable)
    (hp : ∀ k ≤ p.len, T.poolAt (off+k) = p.run k) :
    ∀ e ∈ p.edges off, checkFixEdge T.poolAt e.1 e.2.1 e.2.2 = true := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have hl := List.mem_range.mp hk
  simp only [checkFixEdge, hp k (by omega), hp (k+1) (by omega), Path.run]
  refine List.all_eq_true.mpr fun d hd => List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨d,hd,rfl⟩,?_⟩
  exact advance_ok _ _

theorem Path.atRun (p : Path) (k : ℕ) (hk : k ≤ p.len) :
    p.table.poolAt k = p.run k := by
  simp only [table, FixPoolTable.poolAt, pools, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.lt_succ_of_le hk, ↓reduceDIte, Option.getD_some]

theorem Path.closed (p : Path) : p.table.closedOK = true :=
  List.all_eq_true.mpr (p.check 0 p.table (by simpa only [Nat.zero_add] using p.atRun))

theorem Path.left (p q : Path) (k : ℕ) (hk : k ≤ p.len) :
    (p.both q).poolAt k = p.run k := by
  have h : k < p.pools.length := by simp [pools, Nat.lt_succ_of_le hk]
  unfold both FixPoolTable.poolAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  simpa only [table, FixPoolTable.poolAt, List.getD_eq_getElem?_getD] using p.atRun k hk

theorem Path.right (p q : Path) (k : ℕ) (hk : k ≤ q.len) :
    (p.both q).poolAt (p.len+1+k) = q.run k := by
  have h : p.pools.length = p.len+1 := by simp [pools]
  unfold both FixPoolTable.poolAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show p.pools.length ≤ p.len+1+k by omega),
    h, Nat.add_sub_cancel_left]
  simpa only [table, FixPoolTable.poolAt, List.getD_eq_getElem?_getD] using q.atRun k hk

theorem Path.closedBoth (p q : Path) : (p.both q).closedOK = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  rcases List.mem_append.mp he with h|h
  · exact p.check 0 (p.both q) (by simpa only [Nat.zero_add] using p.left q) e h
  · exact q.check _ (p.both q) (p.right q) e h

theorem isS {n : ℕ} (h : n ∈ S) : isS3Cid n = true := by
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem nz {n : ℕ} (h : n ∈ S) : n ≠ 0 := fun he => by subst n; revert h; decide

def metaL (m : V10NodeMeta) : Bool :=
  !([352,354,357].contains m.canonId) || m.flL == .none
def metaR (m : V10NodeMeta) : Bool :=
  !([352,353,359].contains m.canonId) || m.flR == .none
theorem rowsL : v10ExpectedRows.all metaL = true := by decide
theorem rowsR : v10ExpectedRows.all metaR = true := by decide

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
theorem in1 (hs : cid ∈ S) (h : em_in = 1) :
    (cid = 359 ∨ cid = 361) ∨ (cid = 353 ∨ cid = 355) := by
  have hmg := (X.em1_in h).2.2.2.2.2.2.2.2
  by_contra hn
  have hcon : [352,354,357].contains (V10ExpectedMeta (rule.nodes[t]'X.ht)).canonId = true := by
    change [352,354,357].contains cid = true
    simp only [List.contains_iff_mem, S, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    tauto
  have hrow := meta_all_of_rows rowsL X.node_lt
  unfold metaL at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  generalize (V10ExpectedMeta _).flR.tag = v at hmg
  cases v <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

theorem out1 (hs : cid ∈ S) (h : em_out = 1) :
    (cid = 357 ∨ cid = 361) ∨ (cid = 354 ∨ cid = 355) := by
  have hmg := (X.em1_out h).2.2.2.2.2.2.2
  by_contra hn
  have hcon : [352,353,359].contains (V10ExpectedMeta (rule.nodes[t]'X.ht)).canonId = true := by
    change [352,353,359].contains cid = true
    simp only [List.contains_iff_mem, S, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    tauto
  have hrow := meta_all_of_rows rowsR X.node_lt
  unfold metaR at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  generalize (V10ExpectedMeta _).flL.tag = v at hmg
  cases v <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg
