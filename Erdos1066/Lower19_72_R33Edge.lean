module

public import Erdos1066.Lower19_72_R32Upgrade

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
variable {off N k a : ℕ}

namespace Repair

namespace Edge
def ids : ℕ → List ℕ
  | 353 => [4,7,8,9,13,14,15,16,17]
  | 354 => [0,1,3]
  | _ => []
def output (i b o : ℕ) : Bool :=
  (i == 0 && b == 1 && o == 2359) || ((i == 1 || i == 3) && b == 0 && o == 327)
def check (e : ℕ) := match edgeSpec e with
  | some (_,n,_,b,_,o) =>
    if n == 353 || n == 354 then
      let i := s3_edgeIid.get e
      (ids n).contains i && (n != 354 || output i b o)
    else true
  | none => true
private theorem part0 : checkRangeFast check 0 141 = true := by decide +kernel
private theorem part141 : checkRangeFast check 141 142 = true := by decide +kernel
private theorem part283 : checkRangeFast check 283 141 = true := by decide +kernel
private theorem part424 : checkRangeFast check 424 142 = true := by decide +kernel
private theorem part566 : checkRangeFast check 566 141 = true := by decide +kernel
private theorem part707 : checkRangeFast check 707 142 = true := by decide +kernel
private theorem part849 : checkRangeFast check 849 142 = true := by decide +kernel
private theorem part991 : checkRangeFast check 991 142 = true := by decide +kernel
private theorem part1133 : checkRangeFast check 1133 141 = true := by decide +kernel
private theorem part1274 : checkRangeFast check 1274 142 = true := by decide +kernel
private theorem part1416 : checkRangeFast check 1416 142 = true := by decide +kernel
private theorem part1558 : checkRangeFast check 1558 142 = true := by decide +kernel
private theorem part1700 : checkRangeFast check 1700 141 = true := by decide +kernel
private theorem part1841 : checkRangeFast check 1841 142 = true := by decide +kernel
private theorem part1983 : checkRangeFast check 1983 142 = true := by decide +kernel
private theorem part2125 : checkRangeFast check 2125 142 = true := by decide +kernel
private theorem part2267 : checkRangeFast check 2267 141 = true := by decide +kernel
private theorem part2408 : checkRangeFast check 2408 142 = true := by decide +kernel
private theorem part2550 : checkRangeFast check 2550 141 = true := by decide +kernel
private theorem part2691 : checkRangeFast check 2691 142 = true := by decide +kernel
private theorem part2833 : checkRangeFast check 2833 141 = true := by decide +kernel
private theorem part2974 : checkRangeFast check 2974 142 = true := by decide +kernel
private theorem part3116 : checkRangeFast check 3116 142 = true := by decide +kernel
private theorem part3258 : checkRangeFast check 3258 142 = true := by decide +kernel
private theorem part3400 : checkRangeFast check 3400 141 = true := by decide +kernel
private theorem part3541 : checkRangeFast check 3541 142 = true := by decide +kernel
private theorem part3683 : checkRangeFast check 3683 142 = true := by decide +kernel
private theorem part3825 : checkRangeFast check 3825 142 = true := by decide +kernel
private theorem part3967 : checkRangeFast check 3967 141 = true := by decide +kernel
private theorem part4108 : checkRangeFast check 4108 142 = true := by decide +kernel
private theorem part4250 : checkRangeFast check 4250 142 = true := by decide +kernel
private theorem part4392 : checkRangeFast check 4392 142 = true := by decide +kernel

theorem checked (e : ℕ) (he : e < s3_Nedges) : check e = true :=
  (if h : e < 2267 then (if h : e < 1133 then (if h : e < 566 then (if h : e < 283 then (if h : e < 141 then checkRangeFast_sound part0 (by omega) (by omega) else checkRangeFast_sound part141 (by omega) (by omega)) else (if h : e < 424 then checkRangeFast_sound part283 (by omega) (by omega) else checkRangeFast_sound part424 (by omega) (by omega))) else (if h : e < 849 then (if h : e < 707 then checkRangeFast_sound part566 (by omega) (by omega) else checkRangeFast_sound part707 (by omega) (by omega)) else (if h : e < 991 then checkRangeFast_sound part849 (by omega) (by omega) else checkRangeFast_sound part991 (by omega) (by omega)))) else (if h : e < 1700 then (if h : e < 1416 then (if h : e < 1274 then checkRangeFast_sound part1133 (by omega) (by omega) else checkRangeFast_sound part1274 (by omega) (by omega)) else (if h : e < 1558 then checkRangeFast_sound part1416 (by omega) (by omega) else checkRangeFast_sound part1558 (by omega) (by omega))) else (if h : e < 1983 then (if h : e < 1841 then checkRangeFast_sound part1700 (by omega) (by omega) else checkRangeFast_sound part1841 (by omega) (by omega)) else (if h : e < 2125 then checkRangeFast_sound part1983 (by omega) (by omega) else checkRangeFast_sound part2125 (by omega) (by omega))))) else (if h : e < 3400 then (if h : e < 2833 then (if h : e < 2550 then (if h : e < 2408 then checkRangeFast_sound part2267 (by omega) (by omega) else checkRangeFast_sound part2408 (by omega) (by omega)) else (if h : e < 2691 then checkRangeFast_sound part2550 (by omega) (by omega) else checkRangeFast_sound part2691 (by omega) (by omega))) else (if h : e < 3116 then (if h : e < 2974 then checkRangeFast_sound part2833 (by omega) (by omega) else checkRangeFast_sound part2974 (by omega) (by omega)) else (if h : e < 3258 then checkRangeFast_sound part3116 (by omega) (by omega) else checkRangeFast_sound part3258 (by omega) (by omega)))) else (if h : e < 3967 then (if h : e < 3683 then (if h : e < 3541 then checkRangeFast_sound part3400 (by omega) (by omega) else checkRangeFast_sound part3541 (by omega) (by omega)) else (if h : e < 3825 then checkRangeFast_sound part3683 (by omega) (by omega) else checkRangeFast_sound part3825 (by omega) (by omega))) else (if h : e < 4250 then (if h : e < 4108 then checkRangeFast_sound part3967 (by omega) (by omega) else checkRangeFast_sound part4108 (by omega) (by omega)) else (if h : e < 4392 then checkRangeFast_sound part4250 (by omega) (by omega) else checkRangeFast_sound part4392 (by omega) (by omega))))))
theorem restrict {e p n a b o : ℕ} {f : Bool} (he : e < s3_Nedges)
    (hz : edgeSpec e = some (p,n,a,b,f,o)) (hn : n = 353 ∨ n = 354) :
    s3_edgeIid.get e ∈ ids n ∧ (n = 354 → output (s3_edgeIid.get e) b o = true) := by
  have h := checked e he
  rw [check,hz] at h
  rcases hn with rfl|rfl <;> simpa [ids] using h
def has (n i : ℕ) : Prop :=
  ∃ (e p a b o : ℕ) (f : Bool), e < s3_Nedges ∧ edgeSpec e = some (p,n,a,b,f,o) ∧ s3_edgeIid.get e = i
theorem image {n i : ℕ} (hn : n = 353 ∨ n = 354) : has n i ↔ i ∈ ids n := by
  constructor
  · rintro ⟨e,p,a,b,o,f,h,z,rfl⟩
    exact (restrict h z hn).1
  intro hi
  rcases hn with rfl|rfl
  · simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨977,14,1,0,582,false,by decide +kernel⟩
    · exact ⟨1285,46,1,0,561,false,by decide +kernel⟩
    · exact ⟨1348,50,1,0,326,false,by decide +kernel⟩
    · exact ⟨1572,98,1,0,326,false,by decide +kernel⟩
    · exact ⟨2611,980,1,0,1085,false,by decide +kernel⟩
    · exact ⟨2786,1114,1,0,1085,false,by decide +kernel⟩
    · exact ⟨3929,1970,1,0,2004,false,by decide +kernel⟩
    · exact ⟨4167,2144,1,0,2004,false,by decide +kernel⟩
    · exact ⟨4325,2249,1,0,2004,false,by decide +kernel⟩
  · simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨233,0,0,1,2359,true,by decide +kernel⟩
    · exact ⟨312,1,0,0,327,false,by decide +kernel⟩
    · exact ⟨696,7,0,0,327,false,by decide +kernel⟩
