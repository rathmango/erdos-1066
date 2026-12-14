module

public import Erdos1066.Lower19_72_R35BG361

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
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat

noncomputable section
private def vv236T1 : T16 (Vec) := (.n (.n (.l .e) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st321v 4134 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4134 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4134 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st321v 4146 (.c st545v 4108 .e))))) (.l (.c st0v 4096 (.c st337v 4168 (.c st675v 4111 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st325v 4154 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4116 (.c st321v 4135 (.c st545v 4119 .e)))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st65v 4111 (.c st325v 4161 (.c st545v 4108 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4108 (.c st321v 4123 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4161 (.c st545v 4108 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st321v 4134 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4146 (.c st545v 4130 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st321v 4127 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st545v 4111 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st73v 4108 (.c st321v 4146 (.c st545v 4119 .e)))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 .e))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4108 (.c st321v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4101 (.c st545v 4123 (.c st673v 4138 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4123 (.c st321v 4134 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st321v 4153 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4134 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4134 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st545v 4119 .e)))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4116 (.c st321v 4134 (.c st545v 4112 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st321v 4153 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4116 (.c st545v 4116 (.c st673v 4134 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4127 (.c st321v 4127 (.c st545v 4112 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4108 (.c st321v 4146 (.c st545v 4112 .e)))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st321v 4134 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4153 .e)))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4145 (.c st673v 4111 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4097 (.c st321v 4127 (.c st545v 4112 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st321v 4142 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st337v 4154 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st321v 4146 (.c st545v 4113 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st73v 4108 (.c st321v 4146 (.c st545v 4112 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st325v 4145 (.c st545v 4111 .e))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4153 .e)))) (.l (.c st0v 4096 (.c st65v 4111 (.c st325v 4145 (.c st545v 4111 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4116 (.c st321v 4123 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st545v 4130 .e))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4116 (.c st337v 4147 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4142 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4108 (.c st321v 4142 (.c st545v 4120 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4145 (.c st545v 4111 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4134 (.c st545v 4100 .e))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st675v 4111 .e)))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4123 (.c st321v 4142 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st97v 4130 (.c st325v 4146 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st337v 4172 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st337v 4168 (.c st675v 4112 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4116 (.c st321v 4142 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4145 (.c st673v 4111 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st545v 4123 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4097 (.c st545v 4119 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4146 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st545v 4123 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4134 (.c st337v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4097 (.c st337v 4153 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4123 (.c st321v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4145 (.c st545v 4111 .e))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4161 (.c st545v 4100 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st321v 4134 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4142 (.c st545v 4119 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4115 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4097 (.c st81v 4108 (.c st337v 4165 (.c st545v 4112 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4153 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st337v 4146 (.c st545v 4108 .e))))) (.l (.c st0v 4096 (.c st97v 4130 (.c st325v 4145 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st545v 4119 (.c st673v 4127 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4100 (.c st337v 4145 (.c st673v 4111 .e)))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st337v 4142 (.c st545v 4120 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4115 (.c st325v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4097 (.c st113v 4108 (.c st337v 4165 (.c st545v 4112 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st337v 4153 (.c st675v 4112 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st337v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4115 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4108 (.c st545v 4123 (.c st673v 4138 .e)))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4117 (.c st545v 4123 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4104 (.c st325v 4154 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st337v 4154 (.c st545v 4112 (.c st673v 4119 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4127 (.c st337v 4142 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st337v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st545v 4130 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st337v 4172 (.c st545v 4101 (.c st673v 4119 .e))))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st65v 4111 .e))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4097 (.c st321v 4127 (.c st545v 4112 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4127 (.c st337v 4146 (.c st545v 4108 (.c st673v 4119 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4116 (.c st337v 4153 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st545v 4100 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4153 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st337v 4154 (.c st545v 4101 (.c st673v 4119 .e))))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st97v 4130 .e))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4127 (.c st337v 4146 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4116 (.c st337v 4146 (.c st545v 4112 (.c st673v 4127 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4127 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st65v 4111 (.c st545v 4100 .e)))) (.l (.c st0v 4096 (.c st65v 4111 (.c st321v 4153 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4097 (.c st81v 4108 (.c st337v 4161 (.c st545v 4119 (.c st673v 4120 .e)))))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st65v 4111 (.c st321v 4127 (.c st545v 4108 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st337v 4153 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4108 (.c st337v 4161 (.c st545v 4112 (.c st673v 4120 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4123 (.c st545v 4119 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st545v 4111 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4108 (.c st321v 4142 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4116 (.c st545v 4119 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st321v 4149 (.c st545v 4112 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4127 (.c st337v 4142 (.c st545v 4119 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4123 (.c st337v 4154 (.c st545v 4108 (.c st673v 4119 .e))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st321v 4127 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st675v 4111 .e)))) (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4115 (.c st545v 4100 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4104 (.c st321v 4134 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)) (.n (.l (.c st0v 4096 (.c st1v 4092 (.c st97v 4108 (.c st321v 4127 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st113v 4116 (.c st545v 4123 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st65v 4097 (.c st113v 4109 (.c st337v 4146 (.c st545v 4112 (.c st673v 4127 .e)))))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4123 (.c st321v 4127 (.c st545v 4108 .e)))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st673v 4111 .e)))) (.l (.c st0v 4096 (.c st65v 4111 (.c st325v 4161 (.c st545v 4100 .e))))) (.l (.c st0v 4096 (.c st1v 4092 (.c st105v 4123 (.c st545v 4123 .e))))) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e) (.l .e)))
private def vv236 : T16 (Vec) := vv236T1
private def ps236T1 : T16 (List ℕ) := (.n (.n (.l [0]) (.l [2]) (.l [2]) (.l [2,11]) (.l [77]) (.l [77]) (.l [77]) (.l [85]) (.l [2]) (.l [21,99,100,102]) (.l [77]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [1]) (.l [13,14,15,16,17]) (.l [2]) (.l [2,11]) (.l [77]) (.l [78,77]) (.l [77]) (.l [84]) (.l [2]) (.l [77]) (.l [77]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [18,19,20]) (.l [2]) (.l [2,11]) (.l [77]) (.l [77]) (.l [2,11]) (.l [85,86]) (.l [2]) (.l [77]) (.l [84]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [21,22,23,24,1,25,26]) (.l [2]) (.l [2,11]) (.l [77]) (.l [77]) (.l [60,61,81]) (.l [85]) (.l [75]) (.l [77]) (.l [77]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [3]) (.l [2]) (.l [2]) (.l [2,11,12]) (.l [2]) (.l [77]) (.l [75]) (.l [85,86,87]) (.l [2,12]) (.l [77]) (.l [85,120]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [4,5]) (.l [2]) (.l [2]) (.l [2,11]) (.l [77]) (.l [77]) (.l [75]) (.l [88,84]) (.l [12,75]) (.l [77]) (.l [77]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [6]) (.l [27]) (.l [2]) (.l [2,11]) (.l [77]) (.l [77]) (.l [2]) (.l [2]) (.l [77,97]) (.l [77,97]) (.l [77]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [7,8]) (.l [2]) (.l [2]) (.l [60,61,13,62,63]) (.l [77]) (.l [77]) (.l [82,83]) (.l [85]) (.l [21,77,97]) (.l [21,77,97]) (.l [78,77]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [9]) (.l [2,11]) (.l [2]) (.l [64,65,66,67,68,69,70,71]) (.l [77]) (.l [77]) (.l [75]) (.l [75]) (.l [77,97]) (.l [85,86,115,87]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [2,11]) (.l [2]) (.l [7,8,72,73,74]) (.l [77]) (.l [79,77]) (.l [2]) (.l [2]) (.l [77,97]) (.l [12,77,97]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [28,29,30]) (.l [2]) (.l [2,11]) (.l [77]) (.l [77]) (.l [75]) (.l [2,11]) (.l [2,11]) (.l [88,84,116]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [10]) (.l [21,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]) (.l [2]) (.l [75,76]) (.l [77]) (.l [77]) (.l [2]) (.l [89,90,82,17]) (.l [90,98,99,100,28,30]) (.l [77,97]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [48,13,49,50,51]) (.l [2,11]) (.l [77]) (.l [77]) (.l [77]) (.l [2,11]) (.l [89,90,91,92,18,52,93]) (.l [90,101,102,103,104,105,36,37,106,107,43,45,44,47,108]) (.l [77,97]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [52]) (.l [2]) (.l [77]) (.l [77]) (.l [77]) (.l [2,11]) (.l [90,94,23,95,96]) (.l [90,83,109,110,60,61,63]) (.l [21,77,78,97,117,80]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2]) (.l [21,53,54,55,56,57,58,59,9]) (.l [2,11]) (.l [77]) (.l [77]) (.l [77]) (.l [75]) (.l [2]) (.l [90,91,92,111,52,67,69,112,113,71]) (.l [84]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])) (.n (.l [2,11,12]) (.l [2]) (.l [2,11]) (.l [2]) (.l [77]) (.l [78,77,80]) (.l [84]) (.l [75]) (.l [114,99,100]) (.l [83,118,119,48,81]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0]) (.l [0])))
private def ps236 : T16 (List ℕ) := ps236T1
private def sol236 : Lower := ⟨vv236,ps236⟩
private theorem dp236B0 : checkRangeFast (score book361 sol236 2360 1) 0 6 = true := by decide +kernel
private theorem dp236B6 : checkRangeFast (score book361 sol236 2360 1) 6 6 = true := by decide +kernel
private theorem dp236B12 : checkRangeFast (score book361 sol236 2360 1) 12 6 = true := by decide +kernel
private theorem dp236B18 : checkRangeFast (score book361 sol236 2360 1) 18 6 = true := by decide +kernel
private theorem dp236B24 : checkRangeFast (score book361 sol236 2360 1) 24 6 = true := by decide +kernel
private theorem dp236B30 : checkRangeFast (score book361 sol236 2360 1) 30 6 = true := by decide +kernel
private theorem dp236B36 : checkRangeFast (score book361 sol236 2360 1) 36 6 = true := by decide +kernel
private theorem dp236B42 : checkRangeFast (score book361 sol236 2360 1) 42 6 = true := by decide +kernel
private theorem dp236B48 : checkRangeFast (score book361 sol236 2360 1) 48 6 = true := by decide +kernel
private theorem dp236B54 : checkRangeFast (score book361 sol236 2360 1) 54 6 = true := by decide +kernel
private theorem dp236B60 : checkRangeFast (score book361 sol236 2360 1) 60 6 = true := by decide +kernel
private theorem dp236B66 : checkRangeFast (score book361 sol236 2360 1) 66 6 = true := by decide +kernel
private theorem dp236B72 : checkRangeFast (score book361 sol236 2360 1) 72 6 = true := by decide +kernel
private theorem dp236B78 : checkRangeFast (score book361 sol236 2360 1) 78 6 = true := by decide +kernel
private theorem dp236B84 : checkRangeFast (score book361 sol236 2360 1) 84 6 = true := by decide +kernel
private theorem dp236B90 : checkRangeFast (score book361 sol236 2360 1) 90 6 = true := by decide +kernel
private theorem dp236B96 : checkRangeFast (score book361 sol236 2360 1) 96 6 = true := by decide +kernel
private theorem dp236B102 : checkRangeFast (score book361 sol236 2360 1) 102 6 = true := by decide +kernel
private theorem dp236B108 : checkRangeFast (score book361 sol236 2360 1) 108 6 = true := by decide +kernel
private theorem dp236B114 : checkRangeFast (score book361 sol236 2360 1) 114 6 = true := by decide +kernel
private theorem dp236B120 : checkRangeFast (score book361 sol236 2360 1) 120 6 = true := by decide +kernel
private theorem dp236B126 : checkRangeFast (score book361 sol236 2360 1) 126 6 = true := by decide +kernel
private theorem dp236B132 : checkRangeFast (score book361 sol236 2360 1) 132 6 = true := by decide +kernel
private theorem dp236B138 : checkRangeFast (score book361 sol236 2360 1) 138 6 = true := by decide +kernel
private theorem dp236B144 : checkRangeFast (score book361 sol236 2360 1) 144 6 = true := by decide +kernel
private theorem dp236B150 : checkRangeFast (score book361 sol236 2360 1) 150 6 = true := by decide +kernel
private theorem dp236B156 : checkRangeFast (score book361 sol236 2360 1) 156 6 = true := by decide +kernel
private theorem dp236B162 : checkRangeFast (score book361 sol236 2360 1) 162 6 = true := by decide +kernel
private theorem bound236 : Sound book361 sol236 2360 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 168 at hi
  exact (if h : i < 84 then (if h : i < 42 then (if h : i < 18 then (if h : i < 6 then checkRangeFast_sound dp236B0 (by omega) (by omega) else (if h : i < 12 then checkRangeFast_sound dp236B6 (by omega) (by omega) else checkRangeFast_sound dp236B12 (by omega) (by omega))) else (if h : i < 30 then (if h : i < 24 then checkRangeFast_sound dp236B18 (by omega) (by omega) else checkRangeFast_sound dp236B24 (by omega) (by omega)) else (if h : i < 36 then checkRangeFast_sound dp236B30 (by omega) (by omega) else checkRangeFast_sound dp236B36 (by omega) (by omega)))) else (if h : i < 60 then (if h : i < 48 then checkRangeFast_sound dp236B42 (by omega) (by omega) else (if h : i < 54 then checkRangeFast_sound dp236B48 (by omega) (by omega) else checkRangeFast_sound dp236B54 (by omega) (by omega))) else (if h : i < 72 then (if h : i < 66 then checkRangeFast_sound dp236B60 (by omega) (by omega) else checkRangeFast_sound dp236B66 (by omega) (by omega)) else (if h : i < 78 then checkRangeFast_sound dp236B72 (by omega) (by omega) else checkRangeFast_sound dp236B78 (by omega) (by omega))))) else (if h : i < 126 then (if h : i < 102 then (if h : i < 90 then checkRangeFast_sound dp236B84 (by omega) (by omega) else (if h : i < 96 then checkRangeFast_sound dp236B90 (by omega) (by omega) else checkRangeFast_sound dp236B96 (by omega) (by omega))) else (if h : i < 114 then (if h : i < 108 then checkRangeFast_sound dp236B102 (by omega) (by omega) else checkRangeFast_sound dp236B108 (by omega) (by omega)) else (if h : i < 120 then checkRangeFast_sound dp236B114 (by omega) (by omega) else checkRangeFast_sound dp236B120 (by omega) (by omega)))) else (if h : i < 144 then (if h : i < 132 then checkRangeFast_sound dp236B126 (by omega) (by omega) else (if h : i < 138 then checkRangeFast_sound dp236B132 (by omega) (by omega) else checkRangeFast_sound dp236B138 (by omega) (by omega))) else (if h : i < 156 then (if h : i < 150 then checkRangeFast_sound dp236B144 (by omega) (by omega) else checkRangeFast_sound dp236B150 (by omega) (by omega)) else (if h : i < 162 then checkRangeFast_sound dp236B156 (by omega) (by omega) else checkRangeFast_sound dp236B162 (by omega) (by omega))))))
theorem cert236 : Certified book361 0 0 1 true 2360 := ⟨sol236,by decide +kernel,bound236⟩
