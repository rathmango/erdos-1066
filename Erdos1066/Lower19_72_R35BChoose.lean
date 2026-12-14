module

public import Erdos1066.Lower19_72_R35AElist
public import Erdos1066.Lower19_72_R35BD352
public import Erdos1066.Lower19_72_R35BD353
public import Erdos1066.Lower19_72_R35BD354
public import Erdos1066.Lower19_72_R35BD355
public import Erdos1066.Lower19_72_R35BD357
public import Erdos1066.Lower19_72_R35BD359
public import Erdos1066.Lower19_72_R35BD361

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
namespace B35
open A35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat

def Available (n p a b : ℕ) (f : Bool) (o : ℕ) :=
  ∃ B : Book, B.n = n ∧ Complete B ∧ Certified B p a b f o

theorem selectedEdge {i p n a b o : ℕ} {f : Bool} (hi : i < s3_Nedges)
    (he : edgeSpec i = some (p,n,a,b,f,o)) (hs : n ∈ S) : Available n p a b f o := by
  have hh := memChoices hi he hs
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [fields233,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 0 = p ∧ 354 = n ∧ 0 = a ∧ 1 = b ∧ true = f ∧ 2359 = o)
    exact ⟨book354,rfl,full354,cert233⟩
  · rw [fields234,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 0 = p ∧ 355 = n ∧ 0 = a ∧ 1 = b ∧ true = f ∧ 2359 = o)
    exact ⟨book355,rfl,full355,cert234⟩
  · rw [fields235,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 0 = p ∧ 357 = n ∧ 0 = a ∧ 1 = b ∧ true = f ∧ 2266 = o)
    exact ⟨book357,rfl,full357,cert235⟩
  · rw [fields236,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 0 = p ∧ 361 = n ∧ 0 = a ∧ 1 = b ∧ true = f ∧ 2360 = o)
    exact ⟨book361,rfl,full361,cert236⟩
  · rw [fields311,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 1 = p ∧ 352 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 20 = o)
    exact ⟨book352,rfl,full352,cert311⟩
  · rw [fields312,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 1 = p ∧ 354 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 327 = o)
    exact ⟨book354,rfl,full354,cert312⟩
  · rw [fields524,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 4 = p ∧ 352 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 13 = o)
    exact ⟨book352,rfl,full352,cert524⟩
  · rw [fields695,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 7 = p ∧ 352 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 20 = o)
    exact ⟨book352,rfl,full352,cert695⟩
  · rw [fields696,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 7 = p ∧ 354 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 327 = o)
    exact ⟨book354,rfl,full354,cert696⟩
  · rw [fields977,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 14 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 582 = o)
    exact ⟨book353,rfl,full353,cert977⟩
  · rw [fields978,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 14 = p ∧ 355 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 583 = o)
    exact ⟨book355,rfl,full355,cert978⟩
  · rw [fields979,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 14 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 584 = o)
    exact ⟨book359,rfl,full359,cert979⟩
  · rw [fields1008,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 15 = p ∧ 352 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 472 = o)
    exact ⟨book352,rfl,full352,cert1008⟩
  · rw [fields1062,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 21 = p ∧ 352 = n ∧ 0 = a ∧ 0 = b ∧ false = f ∧ 472 = o)
    exact ⟨book352,rfl,full352,cert1062⟩
  · rw [fields1285,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 46 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 561 = o)
    exact ⟨book353,rfl,full353,cert1285⟩
  · rw [fields1286,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 46 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 476 = o)
    exact ⟨book359,rfl,full359,cert1286⟩
  · rw [fields1348,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 50 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 326 = o)
    exact ⟨book353,rfl,full353,cert1348⟩
  · rw [fields1349,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 50 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 51 = o)
    exact ⟨book359,rfl,full359,cert1349⟩
  · rw [fields1572,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 98 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 326 = o)
    exact ⟨book353,rfl,full353,cert1572⟩
  · rw [fields1573,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 98 = p ∧ 355 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 328 = o)
    exact ⟨book355,rfl,full355,cert1573⟩
  · rw [fields1574,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 98 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 51 = o)
    exact ⟨book359,rfl,full359,cert1574⟩
  · rw [fields1951,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 463 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 476 = o)
    exact ⟨book359,rfl,full359,cert1951⟩
  · rw [fields1981,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 495 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 476 = o)
    exact ⟨book359,rfl,full359,cert1981⟩
  · rw [fields2012,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 509 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 476 = o)
    exact ⟨book359,rfl,full359,cert2012⟩
  · rw [fields2611,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 980 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 1085 = o)
    exact ⟨book353,rfl,full353,cert2611⟩
  · rw [fields2612,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 980 = p ∧ 355 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 1086 = o)
    exact ⟨book355,rfl,full355,cert2612⟩
  · rw [fields2613,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 980 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 1087 = o)
    exact ⟨book359,rfl,full359,cert2613⟩
  · rw [fields2786,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 1114 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 1085 = o)
    exact ⟨book353,rfl,full353,cert2786⟩
  · rw [fields2787,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 1114 = p ∧ 355 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 1086 = o)
    exact ⟨book355,rfl,full355,cert2787⟩
  · rw [fields2788,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 1114 = p ∧ 359 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 1087 = o)
    exact ⟨book359,rfl,full359,cert2788⟩
  · rw [fields3929,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 1970 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 2004 = o)
    exact ⟨book353,rfl,full353,cert3929⟩
  · rw [fields4167,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 2144 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 2004 = o)
    exact ⟨book353,rfl,full353,cert4167⟩
  · rw [fields4325,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : 2249 = p ∧ 353 = n ∧ 1 = a ∧ 0 = b ∧ false = f ∧ 2004 = o)
    exact ⟨book353,rfl,full353,cert4325⟩
