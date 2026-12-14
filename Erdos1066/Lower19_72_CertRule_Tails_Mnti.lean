module

public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk2
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk3
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk4
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk5
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk6
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Chk7

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRuleNat

set_option linter.unreachableTactic false
set_option maxRecDepth 200000

theorem mntiR_closedOK : mntiR_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 215
  · exact checkAdjChunk_sound mntiR_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 392
  · exact checkAdjChunk_sound mntiR_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 505
  · exact checkAdjChunk_sound mntiR_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 719
  · exact checkAdjChunk_sound mntiR_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 933
  · exact checkAdjChunk_sound mntiR_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 1117
  · exact checkAdjChunk_sound mntiR_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 1210
  · exact checkAdjChunk_sound mntiR_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 1276
  · exact checkAdjChunk_sound mntiR_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 1435
  · exact checkAdjChunk_sound mntiR_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 1509
  · exact checkAdjChunk_sound mntiR_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 1588
  · exact checkAdjChunk_sound mntiR_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 1780
  · exact checkAdjChunk_sound mntiR_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 1876
  · exact checkAdjChunk_sound mntiR_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 2023
  · exact checkAdjChunk_sound mntiR_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 2098
  · exact checkAdjChunk_sound mntiR_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 2246
  · exact checkAdjChunk_sound mntiR_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 2346
  · exact checkAdjChunk_sound mntiR_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 2428
  · exact checkAdjChunk_sound mntiR_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 2571
  · exact checkAdjChunk_sound mntiR_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 2650
  · exact checkAdjChunk_sound mntiR_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 2788
  · exact checkAdjChunk_sound mntiR_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 2847
  · exact checkAdjChunk_sound mntiR_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 2965
  · exact checkAdjChunk_sound mntiR_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 3075
  · exact checkAdjChunk_sound mntiR_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 3193
  · exact checkAdjChunk_sound mntiR_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 3260
  · exact checkAdjChunk_sound mntiR_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 3414
  · exact checkAdjChunk_sound mntiR_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 3530
  · exact checkAdjChunk_sound mntiR_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 3730
  · exact checkAdjChunk_sound mntiR_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 3805
  · exact checkAdjChunk_sound mntiR_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 3867
  · exact checkAdjChunk_sound mntiR_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 3929
  · exact checkAdjChunk_sound mntiR_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 4062
  · exact checkAdjChunk_sound mntiR_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 4202
  · exact checkAdjChunk_sound mntiR_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 4283
  · exact checkAdjChunk_sound mntiR_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 4345
  · exact checkAdjChunk_sound mntiR_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 4532
  · exact checkAdjChunk_sound mntiR_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 4611
  · exact checkAdjChunk_sound mntiR_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 4683
  · exact checkAdjChunk_sound mntiR_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 4745
  · exact checkAdjChunk_sound mntiR_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 4926
  · exact checkAdjChunk_sound mntiR_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 5009
  · exact checkAdjChunk_sound mntiR_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 5082
  · exact checkAdjChunk_sound mntiR_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 5143
  · exact checkAdjChunk_sound mntiR_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 5325
  · exact checkAdjChunk_sound mntiR_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 5403
  · exact checkAdjChunk_sound mntiR_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 5459
  · exact checkAdjChunk_sound mntiR_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 5514
  · exact checkAdjChunk_sound mntiR_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 5563
  · exact checkAdjChunk_sound mntiR_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 5770
  · exact checkAdjChunk_sound mntiR_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 5830
  · exact checkAdjChunk_sound mntiR_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 5879
  · exact checkAdjChunk_sound mntiR_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 5923
  · exact checkAdjChunk_sound mntiR_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 5976
  · exact checkAdjChunk_sound mntiR_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 6019
  · exact checkAdjChunk_sound mntiR_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 6180
  · exact checkAdjChunk_sound mntiR_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 6253
  · exact checkAdjChunk_sound mntiR_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 6305
  · exact checkAdjChunk_sound mntiR_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 6363
  · exact checkAdjChunk_sound mntiR_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 6421
  · exact checkAdjChunk_sound mntiR_chk_59 c1 (by omega) h59 hc1
  by_cases h60 : c1 < 6554
  · exact checkAdjChunk_sound mntiR_chk_60 c1 (by omega) h60 hc1
  by_cases h61 : c1 < 6635
  · exact checkAdjChunk_sound mntiR_chk_61 c1 (by omega) h61 hc1
  by_cases h62 : c1 < 6693
  · exact checkAdjChunk_sound mntiR_chk_62 c1 (by omega) h62 hc1
  by_cases h63 : c1 < 6747
  · exact checkAdjChunk_sound mntiR_chk_63 c1 (by omega) h63 hc1
  by_cases h64 : c1 < 6803
  · exact checkAdjChunk_sound mntiR_chk_64 c1 (by omega) h64 hc1
  by_cases h65 : c1 < 6939
  · exact checkAdjChunk_sound mntiR_chk_65 c1 (by omega) h65 hc1
  by_cases h66 : c1 < 7017
  · exact checkAdjChunk_sound mntiR_chk_66 c1 (by omega) h66 hc1
  by_cases h67 : c1 < 7064
  · exact checkAdjChunk_sound mntiR_chk_67 c1 (by omega) h67 hc1
  by_cases h68 : c1 < 7114
  · exact checkAdjChunk_sound mntiR_chk_68 c1 (by omega) h68 hc1
  by_cases h69 : c1 < 7167
  · exact checkAdjChunk_sound mntiR_chk_69 c1 (by omega) h69 hc1
  by_cases h70 : c1 < 7218
  · exact checkAdjChunk_sound mntiR_chk_70 c1 (by omega) h70 hc1
  by_cases h71 : c1 < 7389
  · exact checkAdjChunk_sound mntiR_chk_71 c1 (by omega) h71 hc1
  by_cases h72 : c1 < 7470
  · exact checkAdjChunk_sound mntiR_chk_72 c1 (by omega) h72 hc1
  by_cases h73 : c1 < 7547
  · exact checkAdjChunk_sound mntiR_chk_73 c1 (by omega) h73 hc1
  by_cases h74 : c1 < 7640
  · exact checkAdjChunk_sound mntiR_chk_74 c1 (by omega) h74 hc1
  by_cases h75 : c1 < 7779
  · exact checkAdjChunk_sound mntiR_chk_75 c1 (by omega) h75 hc1
  by_cases h76 : c1 < 7844
  · exact checkAdjChunk_sound mntiR_chk_76 c1 (by omega) h76 hc1
  by_cases h77 : c1 < 7907
  · exact checkAdjChunk_sound mntiR_chk_77 c1 (by omega) h77 hc1
  by_cases h78 : c1 < 7970
  · exact checkAdjChunk_sound mntiR_chk_78 c1 (by omega) h78 hc1
  by_cases h79 : c1 < 8054
  · exact checkAdjChunk_sound mntiR_chk_79 c1 (by omega) h79 hc1
  by_cases h80 : c1 < 8190
  · exact checkAdjChunk_sound mntiR_chk_80 c1 (by omega) h80 hc1
  by_cases h81 : c1 < 8256
  · exact checkAdjChunk_sound mntiR_chk_81 c1 (by omega) h81 hc1
  by_cases h82 : c1 < 8318
  · exact checkAdjChunk_sound mntiR_chk_82 c1 (by omega) h82 hc1
  by_cases h83 : c1 < 8373
  · exact checkAdjChunk_sound mntiR_chk_83 c1 (by omega) h83 hc1
  by_cases h84 : c1 < 8423
  · exact checkAdjChunk_sound mntiR_chk_84 c1 (by omega) h84 hc1
  by_cases h85 : c1 < 8488
  · exact checkAdjChunk_sound mntiR_chk_85 c1 (by omega) h85 hc1
  by_cases h86 : c1 < 8638
  · exact checkAdjChunk_sound mntiR_chk_86 c1 (by omega) h86 hc1
  by_cases h87 : c1 < 8712
  · exact checkAdjChunk_sound mntiR_chk_87 c1 (by omega) h87 hc1
  by_cases h88 : c1 < 8785
  · exact checkAdjChunk_sound mntiR_chk_88 c1 (by omega) h88 hc1
  by_cases h89 : c1 < 8860
  · exact checkAdjChunk_sound mntiR_chk_89 c1 (by omega) h89 hc1
  by_cases h90 : c1 < 8981
  · exact checkAdjChunk_sound mntiR_chk_90 c1 (by omega) h90 hc1
  by_cases h91 : c1 < 9061
  · exact checkAdjChunk_sound mntiR_chk_91 c1 (by omega) h91 hc1
  by_cases h92 : c1 < 9126
  · exact checkAdjChunk_sound mntiR_chk_92 c1 (by omega) h92 hc1
  by_cases h93 : c1 < 9196
  · exact checkAdjChunk_sound mntiR_chk_93 c1 (by omega) h93 hc1
  by_cases h94 : c1 < 9258
  · exact checkAdjChunk_sound mntiR_chk_94 c1 (by omega) h94 hc1
  by_cases h95 : c1 < 9399
  · exact checkAdjChunk_sound mntiR_chk_95 c1 (by omega) h95 hc1
  by_cases h96 : c1 < 9469
  · exact checkAdjChunk_sound mntiR_chk_96 c1 (by omega) h96 hc1
  by_cases h97 : c1 < 9529
  · exact checkAdjChunk_sound mntiR_chk_97 c1 (by omega) h97 hc1
  by_cases h98 : c1 < 9592
  · exact checkAdjChunk_sound mntiR_chk_98 c1 (by omega) h98 hc1
  by_cases h99 : c1 < 9650
  · exact checkAdjChunk_sound mntiR_chk_99 c1 (by omega) h99 hc1
  by_cases h100 : c1 < 9780
  · exact checkAdjChunk_sound mntiR_chk_100 c1 (by omega) h100 hc1
  by_cases h101 : c1 < 9859
  · exact checkAdjChunk_sound mntiR_chk_101 c1 (by omega) h101 hc1
  by_cases h102 : c1 < 9916
  · exact checkAdjChunk_sound mntiR_chk_102 c1 (by omega) h102 hc1
  by_cases h103 : c1 < 9989
  · exact checkAdjChunk_sound mntiR_chk_103 c1 (by omega) h103 hc1
  by_cases h104 : c1 < 10084
  · exact checkAdjChunk_sound mntiR_chk_104 c1 (by omega) h104 hc1
  by_cases h105 : c1 < 10224
  · exact checkAdjChunk_sound mntiR_chk_105 c1 (by omega) h105 hc1
  by_cases h106 : c1 < 10318
  · exact checkAdjChunk_sound mntiR_chk_106 c1 (by omega) h106 hc1
  by_cases h107 : c1 < 10411
  · exact checkAdjChunk_sound mntiR_chk_107 c1 (by omega) h107 hc1
  by_cases h108 : c1 < 10527
  · exact checkAdjChunk_sound mntiR_chk_108 c1 (by omega) h108 hc1
  by_cases h109 : c1 < 10615
  · exact checkAdjChunk_sound mntiR_chk_109 c1 (by omega) h109 hc1
  by_cases h110 : c1 < 10675
  · exact checkAdjChunk_sound mntiR_chk_110 c1 (by omega) h110 hc1
  by_cases h111 : c1 < 10734
  · exact checkAdjChunk_sound mntiR_chk_111 c1 (by omega) h111 hc1
  by_cases h112 : c1 < 10791
  · exact checkAdjChunk_sound mntiR_chk_112 c1 (by omega) h112 hc1
  by_cases h113 : c1 < 10833
  · exact checkAdjChunk_sound mntiR_chk_113 c1 (by omega) h113 hc1
  by_cases h114 : c1 < 10921
  · exact checkAdjChunk_sound mntiR_chk_114 c1 (by omega) h114 hc1
  by_cases h115 : c1 < 11022
  · exact checkAdjChunk_sound mntiR_chk_115 c1 (by omega) h115 hc1
  by_cases h116 : c1 < 11077
  · exact checkAdjChunk_sound mntiR_chk_116 c1 (by omega) h116 hc1
  by_cases h117 : c1 < 11139
  · exact checkAdjChunk_sound mntiR_chk_117 c1 (by omega) h117 hc1
  by_cases h118 : c1 < 11202
  · exact checkAdjChunk_sound mntiR_chk_118 c1 (by omega) h118 hc1
  by_cases h119 : c1 < 11251
  · exact checkAdjChunk_sound mntiR_chk_119 c1 (by omega) h119 hc1
  by_cases h120 : c1 < 11321
  · exact checkAdjChunk_sound mntiR_chk_120 c1 (by omega) h120 hc1
  by_cases h121 : c1 < 11433
  · exact checkAdjChunk_sound mntiR_chk_121 c1 (by omega) h121 hc1
  by_cases h122 : c1 < 11496
  · exact checkAdjChunk_sound mntiR_chk_122 c1 (by omega) h122 hc1
  by_cases h123 : c1 < 11550
  · exact checkAdjChunk_sound mntiR_chk_123 c1 (by omega) h123 hc1
  by_cases h124 : c1 < 11611
  · exact checkAdjChunk_sound mntiR_chk_124 c1 (by omega) h124 hc1
  by_cases h125 : c1 < 11708
  · exact checkAdjChunk_sound mntiR_chk_125 c1 (by omega) h125 hc1
  by_cases h126 : c1 < 11752
  · exact checkAdjChunk_sound mntiR_chk_126 c1 (by omega) h126 hc1
  by_cases h127 : c1 < 11794
  · exact checkAdjChunk_sound mntiR_chk_127 c1 (by omega) h127 hc1
  by_cases h128 : c1 < 11826
  · exact checkAdjChunk_sound mntiR_chk_128 c1 (by omega) h128 hc1
  exact checkAdjChunk_sound mntiR_chk_129 c1 (by omega) hc1 hc1

private theorem mntiR_meta_of_lt {cid : Nat} (hc : cid < mntiR_N) : mntiR_checkNodeMeta cid = true := by
  by_cases h0 : cid < 80
  · exact checkRangeAll_sound mntiR_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 160
  · exact checkRangeAll_sound mntiR_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 240
  · exact checkRangeAll_sound mntiR_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 320
  · exact checkRangeAll_sound mntiR_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 400
  · exact checkRangeAll_sound mntiR_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 480
  · exact checkRangeAll_sound mntiR_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 560
  · exact checkRangeAll_sound mntiR_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 640
  · exact checkRangeAll_sound mntiR_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 720
  · exact checkRangeAll_sound mntiR_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 800
  · exact checkRangeAll_sound mntiR_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 880
  · exact checkRangeAll_sound mntiR_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 960
  · exact checkRangeAll_sound mntiR_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 1040
  · exact checkRangeAll_sound mntiR_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 1120
  · exact checkRangeAll_sound mntiR_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 1200
  · exact checkRangeAll_sound mntiR_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 1280
  · exact checkRangeAll_sound mntiR_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1360
  · exact checkRangeAll_sound mntiR_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1440
  · exact checkRangeAll_sound mntiR_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1520
  · exact checkRangeAll_sound mntiR_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1600
  · exact checkRangeAll_sound mntiR_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1680
  · exact checkRangeAll_sound mntiR_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1760
  · exact checkRangeAll_sound mntiR_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1840
  · exact checkRangeAll_sound mntiR_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1920
  · exact checkRangeAll_sound mntiR_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 2000
  · exact checkRangeAll_sound mntiR_meta_chk_24 (by omega) h24
  by_cases h25 : cid < 2080
  · exact checkRangeAll_sound mntiR_meta_chk_25 (by omega) h25
  by_cases h26 : cid < 2160
  · exact checkRangeAll_sound mntiR_meta_chk_26 (by omega) h26
  by_cases h27 : cid < 2240
  · exact checkRangeAll_sound mntiR_meta_chk_27 (by omega) h27
  by_cases h28 : cid < 2320
  · exact checkRangeAll_sound mntiR_meta_chk_28 (by omega) h28
  by_cases h29 : cid < 2400
  · exact checkRangeAll_sound mntiR_meta_chk_29 (by omega) h29
  by_cases h30 : cid < 2480
  · exact checkRangeAll_sound mntiR_meta_chk_30 (by omega) h30
  by_cases h31 : cid < 2560
  · exact checkRangeAll_sound mntiR_meta_chk_31 (by omega) h31
  by_cases h32 : cid < 2640
  · exact checkRangeAll_sound mntiR_meta_chk_32 (by omega) h32
  by_cases h33 : cid < 2720
  · exact checkRangeAll_sound mntiR_meta_chk_33 (by omega) h33
  by_cases h34 : cid < 2800
  · exact checkRangeAll_sound mntiR_meta_chk_34 (by omega) h34
  by_cases h35 : cid < 2880
  · exact checkRangeAll_sound mntiR_meta_chk_35 (by omega) h35
  by_cases h36 : cid < 2960
  · exact checkRangeAll_sound mntiR_meta_chk_36 (by omega) h36
  by_cases h37 : cid < 3040
  · exact checkRangeAll_sound mntiR_meta_chk_37 (by omega) h37
  by_cases h38 : cid < 3120
  · exact checkRangeAll_sound mntiR_meta_chk_38 (by omega) h38
  by_cases h39 : cid < 3200
  · exact checkRangeAll_sound mntiR_meta_chk_39 (by omega) h39
  by_cases h40 : cid < 3280
  · exact checkRangeAll_sound mntiR_meta_chk_40 (by omega) h40
  by_cases h41 : cid < 3360
  · exact checkRangeAll_sound mntiR_meta_chk_41 (by omega) h41
  by_cases h42 : cid < 3440
  · exact checkRangeAll_sound mntiR_meta_chk_42 (by omega) h42
  by_cases h43 : cid < 3520
  · exact checkRangeAll_sound mntiR_meta_chk_43 (by omega) h43
  by_cases h44 : cid < 3600
  · exact checkRangeAll_sound mntiR_meta_chk_44 (by omega) h44
  by_cases h45 : cid < 3680
  · exact checkRangeAll_sound mntiR_meta_chk_45 (by omega) h45
  by_cases h46 : cid < 3760
  · exact checkRangeAll_sound mntiR_meta_chk_46 (by omega) h46
  by_cases h47 : cid < 3840
  · exact checkRangeAll_sound mntiR_meta_chk_47 (by omega) h47
  by_cases h48 : cid < 3920
  · exact checkRangeAll_sound mntiR_meta_chk_48 (by omega) h48
  by_cases h49 : cid < 4000
  · exact checkRangeAll_sound mntiR_meta_chk_49 (by omega) h49
  by_cases h50 : cid < 4080
  · exact checkRangeAll_sound mntiR_meta_chk_50 (by omega) h50
  by_cases h51 : cid < 4160
  · exact checkRangeAll_sound mntiR_meta_chk_51 (by omega) h51
  by_cases h52 : cid < 4240
  · exact checkRangeAll_sound mntiR_meta_chk_52 (by omega) h52
  by_cases h53 : cid < 4320
  · exact checkRangeAll_sound mntiR_meta_chk_53 (by omega) h53
  by_cases h54 : cid < 4400
  · exact checkRangeAll_sound mntiR_meta_chk_54 (by omega) h54
  by_cases h55 : cid < 4480
  · exact checkRangeAll_sound mntiR_meta_chk_55 (by omega) h55
  by_cases h56 : cid < 4560
  · exact checkRangeAll_sound mntiR_meta_chk_56 (by omega) h56
  by_cases h57 : cid < 4640
  · exact checkRangeAll_sound mntiR_meta_chk_57 (by omega) h57
  by_cases h58 : cid < 4720
  · exact checkRangeAll_sound mntiR_meta_chk_58 (by omega) h58
  by_cases h59 : cid < 4800
  · exact checkRangeAll_sound mntiR_meta_chk_59 (by omega) h59
  by_cases h60 : cid < 4880
  · exact checkRangeAll_sound mntiR_meta_chk_60 (by omega) h60
  by_cases h61 : cid < 4960
  · exact checkRangeAll_sound mntiR_meta_chk_61 (by omega) h61
  by_cases h62 : cid < 5040
  · exact checkRangeAll_sound mntiR_meta_chk_62 (by omega) h62
  by_cases h63 : cid < 5120
  · exact checkRangeAll_sound mntiR_meta_chk_63 (by omega) h63
  by_cases h64 : cid < 5200
  · exact checkRangeAll_sound mntiR_meta_chk_64 (by omega) h64
  by_cases h65 : cid < 5280
  · exact checkRangeAll_sound mntiR_meta_chk_65 (by omega) h65
  by_cases h66 : cid < 5360
  · exact checkRangeAll_sound mntiR_meta_chk_66 (by omega) h66
  by_cases h67 : cid < 5440
  · exact checkRangeAll_sound mntiR_meta_chk_67 (by omega) h67
  by_cases h68 : cid < 5520
  · exact checkRangeAll_sound mntiR_meta_chk_68 (by omega) h68
  by_cases h69 : cid < 5600
  · exact checkRangeAll_sound mntiR_meta_chk_69 (by omega) h69
  by_cases h70 : cid < 5680
  · exact checkRangeAll_sound mntiR_meta_chk_70 (by omega) h70
  by_cases h71 : cid < 5760
  · exact checkRangeAll_sound mntiR_meta_chk_71 (by omega) h71
  by_cases h72 : cid < 5840
  · exact checkRangeAll_sound mntiR_meta_chk_72 (by omega) h72
  by_cases h73 : cid < 5920
  · exact checkRangeAll_sound mntiR_meta_chk_73 (by omega) h73
  by_cases h74 : cid < 6000
  · exact checkRangeAll_sound mntiR_meta_chk_74 (by omega) h74
  by_cases h75 : cid < 6080
  · exact checkRangeAll_sound mntiR_meta_chk_75 (by omega) h75
  by_cases h76 : cid < 6160
  · exact checkRangeAll_sound mntiR_meta_chk_76 (by omega) h76
  by_cases h77 : cid < 6240
  · exact checkRangeAll_sound mntiR_meta_chk_77 (by omega) h77
  by_cases h78 : cid < 6320
  · exact checkRangeAll_sound mntiR_meta_chk_78 (by omega) h78
  by_cases h79 : cid < 6400
  · exact checkRangeAll_sound mntiR_meta_chk_79 (by omega) h79
  by_cases h80 : cid < 6480
  · exact checkRangeAll_sound mntiR_meta_chk_80 (by omega) h80
  by_cases h81 : cid < 6560
  · exact checkRangeAll_sound mntiR_meta_chk_81 (by omega) h81
  by_cases h82 : cid < 6640
  · exact checkRangeAll_sound mntiR_meta_chk_82 (by omega) h82
  by_cases h83 : cid < 6720
  · exact checkRangeAll_sound mntiR_meta_chk_83 (by omega) h83
  by_cases h84 : cid < 6800
  · exact checkRangeAll_sound mntiR_meta_chk_84 (by omega) h84
  by_cases h85 : cid < 6880
  · exact checkRangeAll_sound mntiR_meta_chk_85 (by omega) h85
  by_cases h86 : cid < 6960
  · exact checkRangeAll_sound mntiR_meta_chk_86 (by omega) h86
  by_cases h87 : cid < 7040
  · exact checkRangeAll_sound mntiR_meta_chk_87 (by omega) h87
  by_cases h88 : cid < 7120
  · exact checkRangeAll_sound mntiR_meta_chk_88 (by omega) h88
  by_cases h89 : cid < 7200
  · exact checkRangeAll_sound mntiR_meta_chk_89 (by omega) h89
  by_cases h90 : cid < 7280
  · exact checkRangeAll_sound mntiR_meta_chk_90 (by omega) h90
  by_cases h91 : cid < 7360
  · exact checkRangeAll_sound mntiR_meta_chk_91 (by omega) h91
  by_cases h92 : cid < 7440
  · exact checkRangeAll_sound mntiR_meta_chk_92 (by omega) h92
  by_cases h93 : cid < 7520
  · exact checkRangeAll_sound mntiR_meta_chk_93 (by omega) h93
  by_cases h94 : cid < 7600
  · exact checkRangeAll_sound mntiR_meta_chk_94 (by omega) h94
  by_cases h95 : cid < 7680
  · exact checkRangeAll_sound mntiR_meta_chk_95 (by omega) h95
  by_cases h96 : cid < 7760
  · exact checkRangeAll_sound mntiR_meta_chk_96 (by omega) h96
  by_cases h97 : cid < 7840
  · exact checkRangeAll_sound mntiR_meta_chk_97 (by omega) h97
  by_cases h98 : cid < 7920
  · exact checkRangeAll_sound mntiR_meta_chk_98 (by omega) h98
  by_cases h99 : cid < 8000
  · exact checkRangeAll_sound mntiR_meta_chk_99 (by omega) h99
  by_cases h100 : cid < 8080
  · exact checkRangeAll_sound mntiR_meta_chk_100 (by omega) h100
  by_cases h101 : cid < 8160
  · exact checkRangeAll_sound mntiR_meta_chk_101 (by omega) h101
  by_cases h102 : cid < 8240
  · exact checkRangeAll_sound mntiR_meta_chk_102 (by omega) h102
  by_cases h103 : cid < 8320
  · exact checkRangeAll_sound mntiR_meta_chk_103 (by omega) h103
  by_cases h104 : cid < 8400
  · exact checkRangeAll_sound mntiR_meta_chk_104 (by omega) h104
  by_cases h105 : cid < 8480
  · exact checkRangeAll_sound mntiR_meta_chk_105 (by omega) h105
  by_cases h106 : cid < 8560
  · exact checkRangeAll_sound mntiR_meta_chk_106 (by omega) h106
  by_cases h107 : cid < 8640
  · exact checkRangeAll_sound mntiR_meta_chk_107 (by omega) h107
  by_cases h108 : cid < 8720
  · exact checkRangeAll_sound mntiR_meta_chk_108 (by omega) h108
  by_cases h109 : cid < 8800
  · exact checkRangeAll_sound mntiR_meta_chk_109 (by omega) h109
  by_cases h110 : cid < 8880
  · exact checkRangeAll_sound mntiR_meta_chk_110 (by omega) h110
  by_cases h111 : cid < 8960
  · exact checkRangeAll_sound mntiR_meta_chk_111 (by omega) h111
  by_cases h112 : cid < 9040
  · exact checkRangeAll_sound mntiR_meta_chk_112 (by omega) h112
  by_cases h113 : cid < 9120
  · exact checkRangeAll_sound mntiR_meta_chk_113 (by omega) h113
  by_cases h114 : cid < 9200
  · exact checkRangeAll_sound mntiR_meta_chk_114 (by omega) h114
  by_cases h115 : cid < 9280
  · exact checkRangeAll_sound mntiR_meta_chk_115 (by omega) h115
  by_cases h116 : cid < 9360
  · exact checkRangeAll_sound mntiR_meta_chk_116 (by omega) h116
  by_cases h117 : cid < 9440
  · exact checkRangeAll_sound mntiR_meta_chk_117 (by omega) h117
  by_cases h118 : cid < 9520
  · exact checkRangeAll_sound mntiR_meta_chk_118 (by omega) h118
  by_cases h119 : cid < 9600
  · exact checkRangeAll_sound mntiR_meta_chk_119 (by omega) h119
  by_cases h120 : cid < 9680
  · exact checkRangeAll_sound mntiR_meta_chk_120 (by omega) h120
  by_cases h121 : cid < 9760
  · exact checkRangeAll_sound mntiR_meta_chk_121 (by omega) h121
  by_cases h122 : cid < 9840
  · exact checkRangeAll_sound mntiR_meta_chk_122 (by omega) h122
  by_cases h123 : cid < 9920
  · exact checkRangeAll_sound mntiR_meta_chk_123 (by omega) h123
  by_cases h124 : cid < 10000
  · exact checkRangeAll_sound mntiR_meta_chk_124 (by omega) h124
  by_cases h125 : cid < 10080
  · exact checkRangeAll_sound mntiR_meta_chk_125 (by omega) h125
  by_cases h126 : cid < 10160
  · exact checkRangeAll_sound mntiR_meta_chk_126 (by omega) h126
  by_cases h127 : cid < 10240
  · exact checkRangeAll_sound mntiR_meta_chk_127 (by omega) h127
  by_cases h128 : cid < 10320
  · exact checkRangeAll_sound mntiR_meta_chk_128 (by omega) h128
  by_cases h129 : cid < 10400
  · exact checkRangeAll_sound mntiR_meta_chk_129 (by omega) h129
  by_cases h130 : cid < 10480
  · exact checkRangeAll_sound mntiR_meta_chk_130 (by omega) h130
  by_cases h131 : cid < 10560
  · exact checkRangeAll_sound mntiR_meta_chk_131 (by omega) h131
  by_cases h132 : cid < 10640
  · exact checkRangeAll_sound mntiR_meta_chk_132 (by omega) h132
  by_cases h133 : cid < 10720
  · exact checkRangeAll_sound mntiR_meta_chk_133 (by omega) h133
  by_cases h134 : cid < 10800
  · exact checkRangeAll_sound mntiR_meta_chk_134 (by omega) h134
  by_cases h135 : cid < 10880
  · exact checkRangeAll_sound mntiR_meta_chk_135 (by omega) h135
  by_cases h136 : cid < 10960
  · exact checkRangeAll_sound mntiR_meta_chk_136 (by omega) h136
  by_cases h137 : cid < 11040
  · exact checkRangeAll_sound mntiR_meta_chk_137 (by omega) h137
  by_cases h138 : cid < 11120
  · exact checkRangeAll_sound mntiR_meta_chk_138 (by omega) h138
  by_cases h139 : cid < 11200
  · exact checkRangeAll_sound mntiR_meta_chk_139 (by omega) h139
  by_cases h140 : cid < 11280
  · exact checkRangeAll_sound mntiR_meta_chk_140 (by omega) h140
  by_cases h141 : cid < 11360
  · exact checkRangeAll_sound mntiR_meta_chk_141 (by omega) h141
  by_cases h142 : cid < 11440
  · exact checkRangeAll_sound mntiR_meta_chk_142 (by omega) h142
  by_cases h143 : cid < 11520
  · exact checkRangeAll_sound mntiR_meta_chk_143 (by omega) h143
  by_cases h144 : cid < 11600
  · exact checkRangeAll_sound mntiR_meta_chk_144 (by omega) h144
  by_cases h145 : cid < 11680
  · exact checkRangeAll_sound mntiR_meta_chk_145 (by omega) h145
  by_cases h146 : cid < 11760
  · exact checkRangeAll_sound mntiR_meta_chk_146 (by omega) h146
  by_cases h147 : cid < 11840
  · exact checkRangeAll_sound mntiR_meta_chk_147 (by omega) h147
  exact checkRangeAll_sound mntiR_meta_chk_148 (by omega) hc

private theorem mntiR_pa_of_lt {idx : Nat} (h : idx < mntiR_NBA) : mntiR_checkPhaseA idx = true := by
  by_cases h0 : idx < 60
  · exact checkRangeAll_sound mntiR_pa_chk_0 (by omega) h0
  by_cases h1 : idx < 120
  · exact checkRangeAll_sound mntiR_pa_chk_1 (by omega) h1
  by_cases h2 : idx < 180
  · exact checkRangeAll_sound mntiR_pa_chk_2 (by omega) h2
  by_cases h3 : idx < 240
  · exact checkRangeAll_sound mntiR_pa_chk_3 (by omega) h3
  by_cases h4 : idx < 300
  · exact checkRangeAll_sound mntiR_pa_chk_4 (by omega) h4
  by_cases h5 : idx < 360
  · exact checkRangeAll_sound mntiR_pa_chk_5 (by omega) h5
  by_cases h6 : idx < 420
  · exact checkRangeAll_sound mntiR_pa_chk_6 (by omega) h6
  by_cases h7 : idx < 480
  · exact checkRangeAll_sound mntiR_pa_chk_7 (by omega) h7
  by_cases h8 : idx < 540
  · exact checkRangeAll_sound mntiR_pa_chk_8 (by omega) h8
  by_cases h9 : idx < 600
  · exact checkRangeAll_sound mntiR_pa_chk_9 (by omega) h9
  exact checkRangeAll_sound mntiR_pa_chk_10 (by omega) h

private theorem mntiR_r0_of_lt {idx : Nat} (h : idx < mntiR_NBR0) : mntiR_checkR0 idx = true := by
  by_cases h0 : idx < 60
  · exact checkRangeAll_sound mntiR_r0_chk_0 (by omega) h0
  by_cases h1 : idx < 120
  · exact checkRangeAll_sound mntiR_r0_chk_1 (by omega) h1
  exact checkRangeAll_sound mntiR_r0_chk_2 (by omega) h

private theorem mntiR_pb_of_lt {idx : Nat} (h : idx < mntiR_NBB) : mntiR_checkPhaseB idx = true := by
  by_cases h0 : idx < 80
  · exact checkRangeAll_sound mntiR_pb_chk_0 (by omega) h0
  by_cases h1 : idx < 160
  · exact checkRangeAll_sound mntiR_pb_chk_1 (by omega) h1
  by_cases h2 : idx < 240
  · exact checkRangeAll_sound mntiR_pb_chk_2 (by omega) h2
  by_cases h3 : idx < 320
  · exact checkRangeAll_sound mntiR_pb_chk_3 (by omega) h3
  by_cases h4 : idx < 400
  · exact checkRangeAll_sound mntiR_pb_chk_4 (by omega) h4
  by_cases h5 : idx < 480
  · exact checkRangeAll_sound mntiR_pb_chk_5 (by omega) h5
  by_cases h6 : idx < 560
  · exact checkRangeAll_sound mntiR_pb_chk_6 (by omega) h6
  by_cases h7 : idx < 640
  · exact checkRangeAll_sound mntiR_pb_chk_7 (by omega) h7
  by_cases h8 : idx < 720
  · exact checkRangeAll_sound mntiR_pb_chk_8 (by omega) h8
  by_cases h9 : idx < 800
  · exact checkRangeAll_sound mntiR_pb_chk_9 (by omega) h9
  by_cases h10 : idx < 880
  · exact checkRangeAll_sound mntiR_pb_chk_10 (by omega) h10
  by_cases h11 : idx < 960
  · exact checkRangeAll_sound mntiR_pb_chk_11 (by omega) h11
  by_cases h12 : idx < 1040
  · exact checkRangeAll_sound mntiR_pb_chk_12 (by omega) h12
  by_cases h13 : idx < 1120
  · exact checkRangeAll_sound mntiR_pb_chk_13 (by omega) h13
  by_cases h14 : idx < 1200
  · exact checkRangeAll_sound mntiR_pb_chk_14 (by omega) h14
  by_cases h15 : idx < 1280
  · exact checkRangeAll_sound mntiR_pb_chk_15 (by omega) h15
  by_cases h16 : idx < 1360
  · exact checkRangeAll_sound mntiR_pb_chk_16 (by omega) h16
  by_cases h17 : idx < 1440
  · exact checkRangeAll_sound mntiR_pb_chk_17 (by omega) h17
  exact checkRangeAll_sound mntiR_pb_chk_18 (by omega) h

private def mntiR_l1_o6_wits : Bool → Bool → List Nat
  | false, false => [0]
  | false, true => [0]
  | true, false => []
  | true, true => [0]

private def mntiR_l1_o6_all : Bool :=
  [false, true].all fun lf => [false, true].all fun has_sL =>
    checkPoolLeDP6 (mntiR_open6Of 1 has_sL) (cornerL_open6.get (cornerL_open6Slot 1 lf has_sL)) (mntiR_l1_o6_wits lf has_sL)

private theorem mntiR_l1_o6_chk : mntiR_l1_o6_all = true := Eq.refl true

private def mntiR_tailF_o6_wits : Nat → Bool → Bool → List Nat
  | 2, false, false => [0]
  | 2, false, true => [0]
  | 3, false, false => [1]
  | 3, false, true => [1,2,3]
  | 4, false, false => [2]
  | 4, false, true => [4,5,6]
  | 5, false, false => [9]
  | 5, false, true => [114,32,0]
  | 6, false, false => [5]
  | 6, false, true => [11,28,32]
  | 7, false, false => [4]
  | 7, false, true => [14,27,0]
  | 8, false, false => [4]
  | 8, false, true => [10,27,0]
  | 9, false, false => [8]
  | 9, false, true => [14,1,31,0,0,0,0]
  | 10, false, false => [3,2,1]
  | 10, false, true => [38,4,1,1,1,26,5,2,40,6,3,38,40]
  | 11, false, false => [9,2,2,2,17]
  | 11, false, true => [22,4,4,4,24,64,54,79,32,5,5,5,61,0,6,63,63,4,0,6]
  | 12, false, false => [3,4,4,6,25,4,9]
  | 12, false, true => [7,0,10,10,12,13,1,0,18,10,22,1,24,26,27,27,29,100,27,32,0,32,29,32,0,10,39,0,42]
  | 13, false, false => [0,2,1,4,1,4,9]
  | 13, false, true => [0,0,4,1,4,10,0,14,0,14,1,10,22,1,24,0,5,2,27,2,27,32,0,0,0,0,0,0]
  | 14, false, false => [1,1,1,3,4,2,5,1,1]
  | 14, false, true => [1,1,10,1,10,7,10,4,11,1,1,1,1,1,1,2,2,2,26,27,5,28,2,2,0,0,0,0,0,3,0,0,10,0,0,0]
  | 15, false, false => [0,2,2,2,1,1,4]
  | 15, false, true => [10,10,0,0,4,4,4,4,1,0,0,1,1,1,10,1,1,1,0,5,5,5,2,2,27,0,0,0,0,0,0,0,0,0]
  | 16, false, false => [3,2,1,1,2,3,2,2,1,1,1]
  | 16, false, true => [7,7,1,1,0,4,1,1,4,7,4,4,0,1,1,1,1,1,1,1,26,5,2,2,5,26,5,5,2,2,2,0,0,0,0,0,0,0,3,0,0,1,4,0,0,0,0]
  | 17, false, false => [3,3,1,2,2,1,2,3,1]
  | 17, false, true => [7,4,0,7,1,4,4,4,1,1,1,4,1,4,7,1,1,1,26,26,2,5,5,2,5,26,2,0,0,0,0,3,0,0,0,0,0,0]
  | 18, false, false => [3,2,2,3,2,2,2,1,1,1]
  | 18, false, true => [7,7,4,4,7,4,4,4,1,1,1,1,1,1,1,1,26,5,5,26,5,5,5,2,2,2,0,6,0,6,0,3,0,0,0,8,8,4,0,0,0,6]
  | 19, false, false => [0,0,2,2,2,0,2,1,3,3,9]
  | 19, false, true => [0,0,0,0,4,4,4,4,0,4,0,14,0,0,1,4,1,1,7,7,22,1,1,24,0,0,5,5,5,0,5,2,26,26,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 20, false, false => [0,0,0,1,1,1,0,0,3,2,4,1,1,1,1]
  | 20, false, true => [0,0,0,1,10,1,1,4,10,4,0,0,7,4,10,0,14,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,2,2,2,0,0,26,5,27,2,2,2,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,10,0,0,0,0,0]
  | 21, false, false => [0,0,0,1,1,1,2,0,2,2,1,1,1,1,1,3]
  | 21, false, true => [0,7,10,7,0,0,0,1,10,1,1,4,4,4,0,4,4,4,1,0,0,1,1,1,1,1,1,1,1,7,1,1,1,1,0,0,0,2,2,2,5,0,5,5,2,2,2,2,2,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22, false, false => [0,3,3,1,3,0,2,1,1,2,2,0,2,2,1,1,1,1,1]
  | 22, false, true => [0,0,7,7,1,0,7,1,0,0,4,1,1,1,4,4,0,4,4,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,0,26,26,2,26,0,5,2,2,5,5,0,5,5,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23, false, false => [0,0,2,0,1,2,2,1,1,1,1]
  | 23, false, true => [0,0,0,4,1,0,0,1,1,4,4,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,5,0,2,5,5,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24, false, false => [3,3,3,9,3,1,2,6,3,2,15,1,1,1,1,1,1,20,3,7,3,2,2,23,7,1,1,9,2,29,5,32,34,35,9]
  | 24, false, true => [7,7,7,70,32,71,22,23,44,1,17,14,4,4,12,12,4,51,1,1,1,1,1,1,1,1,1,77,7,87,88,17,7,4,4,4,91,4,1,1,1,17,1,1,22,22,4,114,115,117,11,131,133,134,136,0,14,0,17,22,24,26,26,26,32,26,2,5,29,26,5,59,2,2,2,2,2,2,81,26,30,26,5,5,98,30,2,2,32,5,121,28,139,141,142,32,0,0,0,0,29,0,6,3,0,3,3,0,0,0,101,6,103,0,0,3,0,6,126,144,32,0,17,0,18,0,0,39,0,4,10,0,9,0,4,105,128,149,0,0,0,0,0,42,0,6,0,0,107,0,151]
  | 16, true, false => [3,26,16,4,5,1,19,6,25,15,1,7,8,9,21,10]
  | 16, true, true => [7,68,8,74,9,52,10,11,1,75,48,4,12,13,51,1,14,15,64,16,17,18,19,1,1,20,21,22,78,23,1,24,79,25,26,118,60,27,28,2,80,29,100,59,2,30,31,32,82,33,34,69,123,83,35,36,37,0,85,0,38,86,39,40,41,42]
  | 17, true, false => [11,10,10,2,12,7,13,3,3,20,24,14,15,25,16,1,1,17,18,10]
  | 17, true, true => [43,23,14,33,9,4,44,45,18,46,47,48,4,12,49,71,92,50,51,93,52,24,14,14,94,15,18,53,1,95,1,54,96,23,79,94,24,55,33,33,5,56,30,57,26,26,81,99,58,59,100,60,2,2,61,62,33,0,0,0,84,0,26,34,81,104,118,63,3,64,3,0,65,148,0,39,66,67,106,68,0,0,40,40,84,108,69]
  | 18, true, false => [3,3,11,10,26,15,4,12,19,6,14,25,15,7,7,1,17,20,30,21]
  | 18, true, true => [7,38,68,70,71,72,73,88,23,74,51,44,10,45,19,75,112,4,12,50,13,13,51,94,1,64,24,64,18,18,1,20,18,1,76,77,116,78,1,1,94,117,79,26,26,55,33,118,59,27,56,80,29,58,100,59,30,30,2,61,81,122,82,0,69,0,0,123,83,35,36,33,3,63,84,127,85,36,63,129,86,39,39,68,0,0,0,41,42,69]
  | 19, true, false => [3,17,10,20,14,7,20,0,27,2,7,15,7,3,22,23,33,24,27,34,25,7,7,36,18,9]
  | 19, true, true => [7,54,23,87,88,89,18,22,23,70,32,114,0,111,4,18,51,18,17,12,90,91,132,92,111,133,93,14,0,18,17,4,18,94,135,95,18,18,137,96,22,22,1,24,26,61,33,81,58,30,81,0,119,5,30,59,30,26,97,98,140,99,119,141,100,30,30,143,62,32,0,0,101,84,102,0,0,0,84,0,124,6,32,33,0,29,103,104,0,0,36,147,64,0,0,0,65,18,23,148,0,0,39,105,150,106,0,0,0,0,0,0,42,107,152,108]
  | 20, true, false => [6,26,23,14,9,10,1,27,28,33,15,7,8,7,1,29,9,30]
  | 20, true, true => [12,109,110,87,67,10,22,0,23,1,17,111,112,140,51,113,94,114,1,19,18,1,1,20,19,18,1,115,22,116,1,117,24,29,118,98,58,32,33,2,119,120,140,59,30,31,30,2,121,32,122,0,123,101,0,0,0,124,125,29,36,0,33,3,126,0,127,23,105,86,105,128,129,39,0,0,41,107,0,0,42]
  | 21, true, false => [0,9,10,9,20,7,31,4,5,2,32,14,33,34,15,9,7,29,18,29,35,36]
  | 21, true, true => [0,22,23,22,77,20,32,130,10,11,4,4,131,50,132,133,51,1,24,24,1,114,18,1,4,134,1,135,20,115,96,115,136,137,1,94,117,0,32,33,32,81,30,138,27,28,5,139,58,140,141,59,32,30,121,62,121,142,143,0,0,0,0,0,33,32,144,145,0,0,126,64,126,146,147,0,0,0,148,128,0,22,23,149,67,150,0,0,0,0,0,0,151,0,152]
  | 22, true, false => [3,8,14,3,20,2,15,15,2,5,2,6,33,32,2,34,1,7,35,1,8,8,9,20]
  | 22, true, true => [7,21,44,7,67,0,74,4,51,51,4,11,4,4,12,12,140,131,4,13,133,1,14,0,1,1,18,18,134,17,19,1,1,20,136,1,21,21,22,77,1,1,1,1,24,1,26,31,58,26,81,5,59,59,5,28,5,29,140,139,5,141,2,30,142,2,31,31,32,81,0,0,0,0,0,0,35,29,144,3,36,32,3,0,0,0,0,38,23,44,105,0,0,0,39,39,149,0,0,0,0,0,42,42,151]
  | 23, true, false => [9,3,9,10,9,0,2,1,3,3,3,14,23,15,2,1,17,7,9,7,1,1,9,9]
  | 23, true, true => [22,7,8,9,22,0,0,0,4,44,1,4,17,47,4,12,49,7,50,91,4,51,4,14,1,0,4,18,14,4,1,1,1,1,54,20,22,20,1,1,22,22,22,1,1,1,24,24,32,26,32,33,32,0,5,2,26,26,26,58,98,59,5,2,61,30,32,30,2,2,32,32,0,0,0,0,0,0,0,0,0,0,98,0,0,0,36,0,3,3,0,0,0,0,0,0,105,0,0,4,0,0,67,105,0,0,0,0,0,0,0,0,0,107]
  | _, _, _ => []

private def mntiR_tailF_o6_all : Bool :=
  ((List.range 23).all fun i => [false, true].all fun has_sL =>
    checkPoolLeDP6 (mntiR_open6Of 16 has_sL) (cornerL_open6.get (cornerL_open6Slot (i + 2) false has_sL)) (mntiR_tailF_o6_wits (i + 2) false has_sL)) &&
  ((List.range 8).all fun i => [false, true].all fun has_sL =>
    checkPoolLeDP6 (mntiR_open6Of 16 has_sL) (cornerL_open6.get (cornerL_open6Slot (i + 16) true has_sL)) (mntiR_tailF_o6_wits (i + 16) true has_sL))

private theorem mntiR_tailF_o6_chk : mntiR_tailF_o6_all = true := Eq.refl true

private def mntiR_tailT_o6_wits : Nat → Bool → Bool → List Nat
  | 2, false, false => [0]
  | 2, false, true => [0]
  | 3, false, false => [1]
  | 3, false, true => [1,2,3]
  | 4, false, false => [2]
  | 4, false, true => [4,5,6]
  | 5, false, false => [23]
  | 5, false, true => [7,81,0]
  | 6, false, false => [3]
  | 6, false, true => [8,9,81]
  | 7, false, false => [8]
  | 7, false, true => [64,35,0]
  | 8, false, false => [8]
  | 8, false, true => [15,35,0]
  | 9, false, false => [8]
  | 9, false, true => [11,1,35,0,0,0,0]
  | 10, false, false => [9,2,1]
  | 10, false, true => [19,4,1,1,1,36,5,2,43,6,3,50,54]
  | 11, false, false => [23,2,2,2,11]
  | 11, false, true => [70,4,4,4,72,7,24,25,81,5,5,5,38,0,6,45,51,4,0,6]
  | 12, false, false => [8,20,3,12,13,14,10]
  | 12, false, true => [11,0,63,8,26,27,1,0,28,29,7,1,7,35,78,9,39,40,41,37,0,81,46,47,0,15,52,0,55]
  | 13, false, false => [0,2,1,3,1,8,23]
  | 13, false, true => [0,0,4,1,4,8,0,64,0,30,1,11,70,1,72,0,5,2,9,2,35,81,0,0,0,0,0,0]
  | 14, false, false => [1,1,1,7,8,2,20,1,1]
  | 14, false, true => [1,1,15,1,15,11,11,4,63,1,1,1,1,1,1,2,2,2,34,35,5,78,2,2,0,0,0,0,0,3,0,0,15,0,0,0]
  | 15, false, false => [0,2,2,2,1,1,8]
  | 15, false, true => [11,11,0,0,4,4,4,4,1,0,0,1,1,1,11,1,1,1,0,5,5,5,2,2,35,0,0,0,0,0,0,0,0,0]
  | 16, false, false => [8,2,1,1,2,8,2,2,1,1,1]
  | 16, false, true => [11,11,1,1,0,4,1,1,4,11,4,4,0,1,1,1,1,1,1,1,35,5,2,2,5,35,5,5,2,2,2,0,0,0,0,0,0,0,3,0,0,1,4,0,0,0,0]
  | 17, false, false => [8,5,1,2,2,1,2,8,1]
  | 17, false, true => [11,4,0,7,1,4,4,4,1,1,1,4,1,4,7,1,1,1,35,32,2,5,5,2,5,35,2,0,0,0,0,3,0,0,0,0,0,0]
  | 18, false, false => [8,2,2,3,2,2,2,1,1,1]
  | 18, false, true => [7,7,4,4,8,4,4,4,1,1,1,1,1,1,1,1,35,5,5,9,5,5,5,2,2,2,0,6,0,6,0,3,0,0,0,7,8,4,0,0,0,6]
  | 19, false, false => [0,0,2,2,2,0,2,1,3,8,10]
  | 19, false, true => [0,0,0,0,4,4,4,4,0,4,0,7,0,0,1,4,1,1,8,11,7,1,1,7,0,0,5,5,5,0,5,2,9,35,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 20, false, false => [0,0,0,1,1,1,0,0,3,2,3,1,1,1,1]
  | 20, false, true => [0,0,0,1,8,1,1,4,7,4,0,0,8,4,8,0,7,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,2,2,2,0,0,9,5,9,2,2,2,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,8,0,0,0,0,0]
  | 21, false, false => [0,0,0,1,1,1,2,0,2,2,1,1,1,1,1,8]
  | 21, false, true => [0,11,7,8,0,0,0,1,8,1,1,4,4,4,0,4,4,4,1,0,0,1,1,1,1,1,1,1,1,11,1,1,1,1,0,0,0,2,2,2,5,0,5,5,2,2,2,2,2,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22, false, false => [0,3,7,1,8,0,2,1,1,2,2,0,2,2,1,1,1,1,1]
  | 22, false, true => [0,0,8,11,1,0,11,1,0,0,4,1,1,1,4,4,0,4,4,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,0,9,34,2,35,0,5,2,2,5,5,0,5,5,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 23, false, false => [0,0,2,0,1,2,2,1,1,1,1]
  | 23, false, true => [0,0,0,4,1,0,0,1,1,4,4,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,5,0,2,5,5,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 24, false, false => [21,4,22,15,5,1,2,6,7,2,20,1,1,1,1,1,1,8,22,21,22,2,2,9,21,1,1,10,2,11,3,12,13,14,23]
  | 24, false, true => [67,10,65,11,60,12,13,14,15,1,59,60,4,4,16,17,4,63,1,1,1,1,1,1,1,1,1,18,65,19,20,65,65,4,4,4,21,4,1,1,1,65,1,1,22,23,4,7,24,25,8,26,27,28,29,0,64,0,30,71,72,79,31,80,73,32,2,5,33,34,5,78,2,2,2,2,2,2,35,80,79,80,5,5,36,79,2,2,37,5,38,9,39,40,41,81,0,0,0,0,42,0,6,3,0,3,3,0,0,0,43,6,44,0,0,3,0,6,45,46,47,0,48,0,65,0,0,49,0,4,82,0,65,0,4,50,51,52,0,0,0,0,0,53,0,6,0,0,54,0,55]
  | 23, true, false => [15,16,8,17,8,0,2,1,7,18,19,8,9,20,2,1,21,22,8,11,1,1,11,23]
  | 23, true, true => [56,57,18,58,18,0,0,0,4,15,1,4,59,60,4,17,61,62,12,21,4,63,4,64,1,0,4,65,66,4,1,1,1,1,67,68,18,24,1,1,69,70,71,1,1,1,25,72,73,74,35,75,35,0,5,2,34,76,77,35,36,78,5,2,79,80,35,38,2,2,38,81,0,0,0,0,0,0,0,0,0,0,36,0,0,0,45,0,3,3,0,0,0,0,0,0,45,0,0,4,0,0,82,50,0,0,0,0,0,0,0,0,0,54]
  | _, _, _ => []

private def mntiR_tailT_o6_all : Bool :=
  ((List.range 23).all fun i => [false, true].all fun has_sL =>
    checkPoolLeDP6 (mntiR_open6Of 40 has_sL) (cornerL_open6.get (cornerL_open6Slot (i + 2) false has_sL)) (mntiR_tailT_o6_wits (i + 2) false has_sL)) &&
  ([false, true].all fun has_sL =>
    checkPoolLeDP6 (mntiR_open6Of 40 has_sL) (cornerL_open6.get (cornerL_open6Slot 23 true has_sL)) (mntiR_tailT_o6_wits 23 true has_sL))

private theorem mntiR_tailT_o6_chk : mntiR_tailT_o6_all = true := Eq.refl true

private lemma mntiR_poolLeDP6_refl (P : List DP6) : poolLeBool DP6.leBool P P = true := by
  unfold poolLeBool; rw [List.all_eq_true]; intro d hd; rw [List.any_eq_true]
  refine ⟨d, hd, ?_⟩
  unfold DP6.leBool AssocDP.leBool; rw [List.all_eq_true]; intro p hp
  rw [Bool.or_eq_true]; right; rw [List.any_eq_true]; exact ⟨p, hp, by simp⟩

theorem mntiR_open6_dom_L0 (is33 : Bool) :
    poolLeBool DP6.leBool (mntiR_open6Of (mntiR_lIdx is33 0 false) false)
      (cornerL_open6.get (cornerL_open6Slot 0 false false)) = true := by
  cases is33 <;> simp only [mntiR_lIdx, mntiR_open6Of] <;> exact mntiR_poolLeDP6_refl _

theorem mntiR_open6_dom_ge1 (is33 : Bool) (l4 : Nat) (hl4 : 1 ≤ l4) (lf_c has_sL : Bool) :
    let l4e := min l4 24
    let lfe := if 24 ≤ l4 then false else lf_c
    let lf_m := decide (2 ≤ l4) && lf_c
    poolLeBool DP6.leBool (mntiR_open6Of (mntiR_lIdx is33 l4 lf_m) has_sL)
      (cornerL_open6.get (cornerL_open6Slot l4e lfe has_sL)) = true := by
  dsimp only
  by_cases h1 : l4 = 1
  · subst h1
    have heq : mntiR_open6Of (mntiR_lIdx is33 1 (decide (2 ≤ 1) && lf_c)) has_sL = mntiR_open6Of 1 has_sL := by
      cases is33 <;> simp [mntiR_lIdx, mntiR_open6Of]
    rw [heq]
    have h1 := List.all_eq_true.mp mntiR_l1_o6_chk lf_c (by cases lf_c <;> simp)
    have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
    exact poolLeBool_dp6_of_wits h2
  · have hge2 : 2 ≤ l4 := by omega
    have hlfm : (decide (2 ≤ l4) && lf_c) = lf_c := by simp [hge2]
    rw [hlfm]
    cases is33
    · by_cases htail : 16 ≤ l4 ∨ !lf_c = true
      · have hi : mntiR_lIdx false l4 lf_c = 16 := by unfold mntiR_lIdx; simp only [show l4 ≠ 0 by omega, show l4 ≠ 1 by omega, ↓reduceIte, Bool.not_false, htail]
        rw [hi]
        have hc := mntiR_tailF_o6_chk; unfold mntiR_tailF_o6_all at hc; rw [Bool.and_eq_true] at hc
        by_cases hlfe : (if 24 ≤ l4 then false else lf_c) = false
        · rw [hlfe]
          have h1 := List.all_eq_true.mp hc.1 (min l4 24 - 2) (List.mem_range.mpr (by omega))
          have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
          rw [show min l4 24 - 2 + 2 = min l4 24 by omega] at h2
          exact poolLeBool_dp6_of_wits h2
        · have hlft : (if 24 ≤ l4 then false else lf_c) = true := Bool.eq_true_of_not_eq_false hlfe
          have hlt24 : l4 < 24 := by by_contra h; simp [show 24 ≤ l4 by omega] at hlft
          have hlfc : lf_c = true := by simpa [show ¬ 24 ≤ l4 by omega] using hlft
          have hge16 : 16 ≤ l4 := by rcases htail with h | h; exact h; simp [hlfc] at h
          rw [hlft, show min l4 24 = l4 by omega]
          have h1 := List.all_eq_true.mp hc.2 (l4 - 16) (List.mem_range.mpr (by omega))
          have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
          rw [show l4 - 16 + 16 = l4 by omega] at h2
          exact poolLeBool_dp6_of_wits h2
      · have hlt16 : l4 < 16 := by omega
        have hlfc : lf_c = true := by
          cases h : lf_c
          · exfalso; exact htail (Or.inr (by simp [h]))
          · rfl
        have hi : mntiR_lIdx false l4 lf_c = l4 := by
          unfold mntiR_lIdx; simp [show l4 ≠ 0 by omega, show l4 ≠ 1 by omega, hlfc, show ¬ 16 ≤ l4 by omega]
        rw [hi]; unfold mntiR_open6Of
        simp only [show ¬ (l4 = 0 ∨ l4 = 17) by omega, show ¬ (l4 = 1 ∨ l4 = 18) by omega, show l4 ≠ 16 by omega, show l4 ≠ 40 by omega, show l4 < 17 by omega, show min l4 24 = l4 by omega, show ¬ 24 ≤ l4 by omega, hlfc, ↓reduceIte]
        exact mntiR_poolLeDP6_refl _
    · by_cases htail : 23 ≤ l4 ∨ !lf_c = true
      · have hi : mntiR_lIdx true l4 lf_c = 40 := by
          unfold mntiR_lIdx
          rcases htail with h23 | hf
          · simp [show l4 ≠ 0 by omega, show l4 ≠ 1 by omega, h23]
          · cases lf_c
            · simp [show l4 ≠ 0 by omega, show l4 ≠ 1 by omega]
            · simp at hf
        rw [hi]
        have hc := mntiR_tailT_o6_chk; unfold mntiR_tailT_o6_all at hc; rw [Bool.and_eq_true] at hc
        by_cases hlfe : (if 24 ≤ l4 then false else lf_c) = false
        · rw [hlfe]
          have h1 := List.all_eq_true.mp hc.1 (min l4 24 - 2) (List.mem_range.mpr (by omega))
          have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
          rw [show min l4 24 - 2 + 2 = min l4 24 by omega] at h2
          exact poolLeBool_dp6_of_wits h2
        · have hlft : (if 24 ≤ l4 then false else lf_c) = true := Bool.eq_true_of_not_eq_false hlfe
          have hlt24 : l4 < 24 := by by_contra h; simp [show 24 ≤ l4 by omega] at hlft
          have hlfc : lf_c = true := by simpa [show ¬ 24 ≤ l4 by omega] using hlft
          have h23 : l4 = 23 := by rcases htail with h | h; omega; simp [hlfc] at h
          subst h23; rw [hlft, show min 23 24 = 23 by decide]
          have h2 := List.all_eq_true.mp hc.2 has_sL (by cases has_sL <;> simp)
          exact poolLeBool_dp6_of_wits h2
      · have hlt23 : l4 < 23 := by omega
        have hlfc : lf_c = true := by
          cases h : lf_c
          · exfalso; exact htail (Or.inr (by simp [h]))
          · rfl
        have hi : mntiR_lIdx true l4 lf_c = 17 + l4 := by
          unfold mntiR_lIdx; simp [show l4 ≠ 0 by omega, show l4 ≠ 1 by omega, hlfc, show ¬ 23 ≤ l4 by omega]
        rw [hi]; unfold mntiR_open6Of
        simp only [show ¬ (17 + l4 = 0 ∨ 17 + l4 = 17) by omega, show ¬ (17 + l4 = 1 ∨ 17 + l4 = 18) by omega, show 17 + l4 ≠ 16 by omega, show 17 + l4 ≠ 40 by omega, show ¬ 17 + l4 < 17 by omega, show 17 + l4 - 17 = l4 by omega, show min l4 24 = l4 by omega, show ¬ 24 ≤ l4 by omega, hlfc, ↓reduceIte]
        exact mntiR_poolLeDP6_refl _

private def mntiR_checkAllPAKeys : Bool :=
  (List.range 41).all fun lIdx =>
    let is33 := mntiR_is33Of lIdx
    let l4z := mntiR_l4IsZero lIdx
    [false, true].all fun has_sL =>
      [false, true].all fun aqL =>
        [false, true].all fun sa =>
          [false, true].all fun aw =>
            [false, true].all fun lowA =>
              if (l4z && has_sL) || (sa && !has_sL) || (is33 && (lowA || (aqL && aw))) then true
              else if (mntiR_open6Of lIdx has_sL).isEmpty then true
              else
                let idx := mntiR_paIdxMap.get (mntiR_paKey lIdx has_sL aqL sa aw lowA)
                let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
                let extWa := if lowA then min (2 - if sa then 1 else 0) eHi else eHi
                let c := mntiR_paCfg.get idx
                decide (idx < mntiR_NBA) && Nat.beq c.1 lIdx && (c.2.1 == l4z) && (c.2.2.1 == has_sL) &&
                (c.2.2.2.1 == aqL) && (c.2.2.2.2.1 == sa) && (c.2.2.2.2.2.1 == aw) &&
                (c.2.2.2.2.2.2.1 == lowA) && Nat.beq c.2.2.2.2.2.2.2.1 extWa

private theorem mntiR_allPAKeys_ok : mntiR_checkAllPAKeys = true := Eq.refl true

private def mntiR_checkAllR0Keys : Bool :=
  (List.range 41).all fun lIdx =>
    let is33 := mntiR_is33Of lIdx
    let isTail := mntiR_isTail lIdx
    let l4 := mntiR_l4OfIdx lIdx
    let lf := mntiR_lfOfIdx lIdx
    if !isTail && (mntiCanon is33 lf false l4 0).isSome then true
    else
      [false, true].all fun aw =>
        [false, true].all fun aqR =>
          [false, true].all fun lowA =>
            [false, true].all fun lowB =>
              if (is33 && (lowA || lowB || (aqR && aw))) || (!is33 && (lowA == lowB)) then true
              else if (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA)).isEmpty then true
              else
                let idx := mntiR_r0IdxMap.get (mntiR_r0Key lIdx aw aqR lowA lowB)
                let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
                let extWb := if lowB then min 2 eHi else eHi
                let c := mntiR_r0Cfg.get idx
                decide (idx < mntiR_NBR0) && Nat.beq c.1 lIdx && (c.2.1 == aw) && (c.2.2.1 == aqR) &&
                (c.2.2.2.1 == lowA) && (c.2.2.2.2.1 == lowB) && Nat.beq c.2.2.2.2.2.1 extWb

private theorem mntiR_allR0Keys_ok : mntiR_checkAllR0Keys = true := Eq.refl true

private def mntiR_checkAllPBKeys : Bool :=
  (List.range 41).all fun lIdx =>
    let is33 := mntiR_is33Of lIdx
    allCols5.all fun st1 =>
      [false, true].all fun aw =>
        [false, true].all fun aqR =>
          [false, true].all fun ra =>
            [false, true].all fun lowA =>
              [false, true].all fun lowB =>
                if (ra && !st1.hasL) || (is33 && (lowA || lowB || (aqR && aw))) || (!is33 && (lowA == lowB)) then true
                else if (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA)).isEmpty then true
                else
                  let idx := mntiR_pbIdxMap.get (mntiR_pbKey lIdx st1 aw aqR ra lowA lowB)
                  let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
                  let extWb := if lowB then min (2 - if ra then 1 else 0) eHi else eHi
                  let c := mntiR_pbCfg.get idx
                  decide (idx < mntiR_NBB) && Nat.beq c.1 lIdx && (c.2.1 == st1) && (c.2.2.1 == aw) &&
                  (c.2.2.2.1 == aqR) && (c.2.2.2.2.1 == ra) && (c.2.2.2.2.2.1 == lowA) &&
                  (c.2.2.2.2.2.2.1 == lowB) && Nat.beq c.2.2.2.2.2.2.2.1 extWb

private theorem mntiR_allPBKeys_ok : mntiR_checkAllPBKeys = true := Eq.refl true

private lemma mntiR_lIdx_lt (is33 : Bool) (l4 : Nat) (lf : Bool) : mntiR_lIdx is33 l4 lf < 41 := by
  unfold mntiR_lIdx; cases is33 <;> split_ifs <;> omega

private lemma mntiR_l4IsZero_lIdx (is33 : Bool) (l4 : Nat) (lf : Bool) :
    mntiR_l4IsZero (mntiR_lIdx is33 l4 lf) = decide (l4 = 0) := by
  unfold mntiR_l4IsZero mntiR_lIdx; cases is33 <;> split_ifs <;> (simp_all; try omega)

private lemma mntiR_is33Of_lIdx (is33 : Bool) (l4 : Nat) (lf : Bool) :
    mntiR_is33Of (mntiR_lIdx is33 l4 lf) = is33 := by
  unfold mntiR_is33Of mntiR_lIdx; cases is33 <;> split_ifs <;> (simp_all; try omega)

private lemma mntiR_l4OfIdx_lIdx {is33 lf : Bool} {l4 : Nat}
    (ht : mntiR_isTail (mntiR_lIdx is33 l4 lf) ≠ true) :
    mntiR_l4OfIdx (mntiR_lIdx is33 l4 lf) = l4 := by
  unfold mntiR_l4OfIdx; unfold mntiR_isTail at ht; unfold mntiR_lIdx at ht ⊢
  cases is33 <;> split_ifs at ht ⊢ <;> (simp_all; try omega)

private lemma mntiR_lfOfIdx_lIdx {is33 lf : Bool} {l4 : Nat}
    (hlf0 : l4 = 0 → lf = false) (hlf1 : l4 = 1 → lf = false)
    (ht : mntiR_isTail (mntiR_lIdx is33 l4 lf) ≠ true) :
    mntiR_lfOfIdx (mntiR_lIdx is33 l4 lf) = lf := by
  unfold mntiR_lfOfIdx; unfold mntiR_isTail at ht; unfold mntiR_lIdx at ht ⊢
  cases is33 <;> split_ifs at ht ⊢ <;> (simp_all; try omega)

theorem mntiR_phaseA_dom {is33 lf has_sL aqL sa aw lowA : Bool} {l4 : Nat}
    (hz_sL : l4 = 0 → has_sL = false) (hsa : sa = true → has_sL = true)
    (h33_a : is33 = true → lowA = false ∧ ¬ (aqL = true ∧ aw = true))
    (hne : mntiR_open6Of (mntiR_lIdx is33 l4 lf) has_sL ≠ []) :
    let lIdx := mntiR_lIdx is33 l4 lf
    let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
    let extWa := if lowA then min (2 - if sa then 1 else 0) eHi else eHi
    poolLeBool DPMidNt.leBool (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA))
      (poolBridgeMidNtStepA (decide (l4 = 0)) has_sL aqL sa extWa (mntiR_open6Of lIdx has_sL)) = true := by
  set lIdx := mntiR_lIdx is33 l4 lf
  have hlIdx : lIdx < 41 := mntiR_lIdx_lt is33 l4 lf
  have hl4z : mntiR_l4IsZero lIdx = decide (l4 = 0) := mntiR_l4IsZero_lIdx is33 l4 lf
  have his33 : mntiR_is33Of lIdx = is33 := mntiR_is33Of_lIdx is33 l4 lf
  have hguard : ((decide (l4 = 0) && has_sL) || (sa && !has_sL) || (is33 && (lowA || (aqL && aw)))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h0 : l4 = 0
      · exact Or.inr (hz_sL h0)
      · exact Or.inl h0
    · cases sa
      · exact Or.inl rfl
      · exact Or.inr (hsa rfl)
    · cases is33
      · exact Or.inl rfl
      · right; obtain ⟨h1, h2⟩ := h33_a rfl; refine ⟨h1, ?_⟩
        cases aqL <;> cases aw <;> simp_all
  have hne_b : (mntiR_open6Of lIdx has_sL).isEmpty = false := by cases h : mntiR_open6Of lIdx has_sL <;> simp_all
  have hk := mntiR_allPAKeys_ok; unfold mntiR_checkAllPAKeys at hk
  have h1 := List.all_eq_true.mp hk lIdx (List.mem_range.mpr hlIdx)
  have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
  have h3 := List.all_eq_true.mp h2 aqL (by cases aqL <;> simp)
  have h4 := List.all_eq_true.mp h3 sa (by cases sa <;> simp)
  have h5 := List.all_eq_true.mp h4 aw (by cases aw <;> simp)
  have h6 := List.all_eq_true.mp h5 lowA (by cases lowA <;> simp)
  rw [his33, hl4z] at h6
  simp only [hguard, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h6
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx_lt, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := h6
  set idx := mntiR_paIdxMap.get (mntiR_paKey lIdx has_sL aqL sa aw lowA)
  have hpa := mntiR_pa_of_lt hidx_lt; unfold mntiR_checkPhaseA at hpa
  rcases hcfg : mntiR_paCfg.get idx with ⟨c1, c2, c3, c4, c5, c6, c7, c8, sl⟩
  rw [hcfg] at e1 e2 e3 e4 e5 e6 e7 e8 hpa; dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 hpa
  have hc1 := Nat.eq_of_beq_eq_true e1; have hc2 := eq_of_beq e2; have hc3 := eq_of_beq e3
  have hc4 := eq_of_beq e4; have hc5 := eq_of_beq e5; have hc6 := eq_of_beq e6
  have hc7 := eq_of_beq e7; have hc8 := Nat.eq_of_beq_eq_true e8
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at hpa
  simp only [Bool.and_eq_true] at hpa
  have hsl := Nat.eq_of_beq_eq_true hpa.1; rw [hsl] at hpa
  exact poolLeBool_bridgeMidNtStepA_of_wits hpa.2

theorem mntiR_close_R0 {is33 lf aw aqR lowA lowB : Bool} {l4 : Nat}
    (hlf0 : l4 = 0 → lf = false) (hlf1 : l4 = 1 → lf = false)
    (h33_b : is33 = true → lowA = false ∧ lowB = false ∧ ¬ (aqR = true ∧ aw = true))
    (hn33_b : is33 = false → lowA ≠ lowB)
    (hmiss : mntiCanon is33 lf false l4 0 = none)
    (hne : mntiR_midNt.get (mntiR_midSlot (mntiR_lIdx is33 l4 lf) aw lowA) ≠ []) :
    let lIdx := mntiR_lIdx is33 l4 lf
    let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
    let extWb := if lowB then min 2 eHi else eHi
    closeJuncPoolNonNeg (.std (poolBridgeMidNtToR0 aw aqR extWb
      (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA)))) true 0 = true := by
  set lIdx := mntiR_lIdx is33 l4 lf
  have hlIdx : lIdx < 41 := mntiR_lIdx_lt is33 l4 lf
  have his33 : mntiR_is33Of lIdx = is33 := mntiR_is33Of_lIdx is33 l4 lf
  have hmiss_idx : (!mntiR_isTail lIdx && (mntiCanon (mntiR_is33Of lIdx) (mntiR_lfOfIdx lIdx) false (mntiR_l4OfIdx lIdx) 0).isSome) = false := by
    rw [his33]; by_cases ht : mntiR_isTail lIdx = true
    · simp [ht]
    · have hl4e : mntiR_l4OfIdx lIdx = l4 := mntiR_l4OfIdx_lIdx ht
      have hlfe : mntiR_lfOfIdx lIdx = lf := mntiR_lfOfIdx_lIdx hlf0 hlf1 ht
      rw [hl4e, hlfe, hmiss]; simp
  have hguard : ((is33 && (lowA || lowB || (aqR && aw))) || (!is33 && (lowA == lowB))) = false := by
    clear hne hlIdx his33 hmiss_idx hmiss hlf0 hlf1 lIdx
    cases is33 <;> cases lowA <;> cases lowB <;> cases aqR <;> cases aw <;> simp_all
  have hne_b : (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA)).isEmpty = false := by cases h : mntiR_midNt.get (mntiR_midSlot lIdx aw lowA) <;> simp_all
  have hk := mntiR_allR0Keys_ok; unfold mntiR_checkAllR0Keys at hk
  have h1 := List.all_eq_true.mp hk lIdx (List.mem_range.mpr hlIdx)
  simp only [hmiss_idx, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 aw (by cases aw <;> simp)
  have h3 := List.all_eq_true.mp h2 aqR (by cases aqR <;> simp)
  have h4 := List.all_eq_true.mp h3 lowA (by cases lowA <;> simp)
  have h5 := List.all_eq_true.mp h4 lowB (by cases lowB <;> simp)
  rw [his33] at h5
  simp only [hguard, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨⟨⟨⟨⟨⟨hidx_lt, e1⟩, e2⟩, e3⟩, e4⟩, _e5⟩, e6⟩ := h5
  set idx := mntiR_r0IdxMap.get (mntiR_r0Key lIdx aw aqR lowA lowB)
  have hr0 := mntiR_r0_of_lt hidx_lt; unfold mntiR_checkR0 at hr0
  rcases hcfg : mntiR_r0Cfg.get idx with ⟨c1, c2, c3, c4, _c5, c6, sl⟩
  rw [hcfg] at e1 e2 e3 e4 e6 hr0; dsimp only at e1 e2 e3 e4 e6 hr0
  have hc1 := Nat.eq_of_beq_eq_true e1; have hc2 := eq_of_beq e2; have hc3 := eq_of_beq e3
  have hc4 := eq_of_beq e4; have hc6 := Nat.eq_of_beq_eq_true e6
  rw [hc1, hc2, hc3, hc4, hc6] at hr0
  simp only [Bool.and_eq_true] at hr0
  have hsl := Nat.eq_of_beq_eq_true hr0.1; rw [hsl] at hr0
  exact closeJuncPoolNonNeg_bridgeMidNtToR0_of_wits hr0.2

theorem mntiR_phaseB_dom {is33 lf aw aqR ra lowA lowB : Bool} {l4 : Nat} {st1 : V10ColState}
    (h3 : st1 ≠ .st3) (hra : ra = true → st1.hasL = true)
    (h33_b : is33 = true → lowA = false ∧ lowB = false ∧ ¬ (aqR = true ∧ aw = true))
    (hn33_b : is33 = false → lowA ≠ lowB)
    (hne : mntiR_midNt.get (mntiR_midSlot (mntiR_lIdx is33 l4 lf) aw lowA) ≠ []) :
    let lIdx := mntiR_lIdx is33 l4 lf
    let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
    let extWb := if lowB then min (2 - if ra then 1 else 0) eHi else eHi
    mntiR_ctrl lIdx 1 (frozenInit st1) < mntiR_N ∧
    ((frozenInit st1).rClosed = 0 ∧ (frozenInit st1).rTele = 0 ∧ (frozenInit st1).has60 = false ∧ (frozenInit st1).age = 0 ∧ (frozenInit st1).atR.val = 0) ∧
    poolLeBool DP10.leBool (mntiR_table.poolAt (mntiR_ctrl lIdx 1 (frozenInit st1)))
      (poolBridgeMidNtToRun st1.hasL aw aqR ra extWb st1.qExt (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA))) = true := by
  set lIdx := mntiR_lIdx is33 l4 lf
  have hlIdx : lIdx < 41 := mntiR_lIdx_lt is33 l4 lf
  have his33 : mntiR_is33Of lIdx = is33 := mntiR_is33Of_lIdx is33 l4 lf
  have hguard : ((ra && !st1.hasL) || (is33 && (lowA || lowB || (aqR && aw))) || (!is33 && (lowA == lowB))) = false := by
    clear hne hlIdx his33 lIdx
    cases ra <;> cases hst : st1.hasL <;> cases is33 <;> cases lowA <;> cases lowB <;> cases aqR <;> cases aw <;> simp_all
  have hne_b : (mntiR_midNt.get (mntiR_midSlot lIdx aw lowA)).isEmpty = false := by cases h : mntiR_midNt.get (mntiR_midSlot lIdx aw lowA) <;> simp_all
  have hk := mntiR_allPBKeys_ok; unfold mntiR_checkAllPBKeys at hk
  have h1 := List.all_eq_true.mp hk lIdx (List.mem_range.mpr hlIdx)
  have h2 := List.all_eq_true.mp h1 st1 (mem_allCols5 h3)
  have h3' := List.all_eq_true.mp h2 aw (by cases aw <;> simp)
  have h4 := List.all_eq_true.mp h3' aqR (by cases aqR <;> simp)
  have h5 := List.all_eq_true.mp h4 ra (by cases ra <;> simp)
  have h6 := List.all_eq_true.mp h5 lowA (by cases lowA <;> simp)
  have h7 := List.all_eq_true.mp h6 lowB (by cases lowB <;> simp)
  rw [his33] at h7
  simp only [hguard, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h7
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx_lt, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, _e7⟩, e8⟩ := h7
  set idx := mntiR_pbIdxMap.get (mntiR_pbKey lIdx st1 aw aqR ra lowA lowB)
  have hpb := mntiR_pb_of_lt hidx_lt; unfold mntiR_checkPhaseB at hpb
  rcases hcfg : mntiR_pbCfg.get idx with ⟨c1, c2, c3, c4, c5, c6, _c7, c8, sl, cid1⟩
  rw [hcfg] at e1 e2 e3 e4 e5 e6 e8 hpb; dsimp only at e1 e2 e3 e4 e5 e6 e8 hpb
  have hc1 := Nat.eq_of_beq_eq_true e1; have hc2 := eq_of_beq e2; have hc3 := eq_of_beq e3
  have hc4 := eq_of_beq e4; have hc5 := eq_of_beq e5; have hc6 := eq_of_beq e6
  have hc8 := Nat.eq_of_beq_eq_true e8
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc8] at hpb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpb
  have hcid := Nat.eq_of_beq_eq_true hpb.1.1.2; have hsl := Nat.eq_of_beq_eq_true hpb.1.2
  rw [hcid, hsl] at hpb
  refine ⟨hpb.1.1.1, by cases st1 with | st3 => exact absurd rfl h3 | _ => decide, ?_⟩
  rw [mntiR_table, mkFixTableAdj_poolAt hpb.1.1.1]
  exact poolLeBool_bridgeMidNtToRun_of_wits hpb.2

private lemma mntiR_rLim_bounds (lIdx : Nat) : 4 ≤ mntiR_rLim lIdx ∧ mntiR_rLim lIdx ≤ 23 := by
  unfold mntiR_rLim; match lIdx with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 => decide | _ + 41 => simp

private lemma mntiR_rawCode_inj {l1 l2 r1 r2 : Nat} {s1 s2 : FrozenState}
    (hr1 : r1 < 24) (hr2 : r2 < 24)
    (h31 : s1.prevPrev ≠ .st3 ∧ s1.prev ≠ .st3) (h32 : s2.prevPrev ≠ .st3 ∧ s2.prev ≠ .st3)
    (hz1 : s1.rClosed = 0 ∧ s1.rTele = 0 ∧ s1.has60 = false ∧ s1.leftBusy = false ∧ s1.age = 0 ∧ s1.atR.val = 0)
    (hz2 : s2.rClosed = 0 ∧ s2.rTele = 0 ∧ s2.has60 = false ∧ s2.leftBusy = false ∧ s2.age = 0 ∧ s2.atR.val = 0)
    (heq : mntiR_rawCode l1 r1 s1 = mntiR_rawCode l2 r2 s2) : l1 = l2 ∧ r1 = r2 ∧ s1 = s2 := by
  unfold mntiR_rawCode at heq
  have h1 := colIdx5_lt h31.1; have h2 := colIdx5_lt h32.1
  have h3 := colIdx5_lt h31.2; have h4 := colIdx5_lt h32.2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  have hl : l1 = l2 := by omega
  have hr : r1 = r2 := by omega
  have hpp_eq := colIdx5_inj h31.1 h32.1 (show colIdx5 s1.prevPrev = colIdx5 s2.prevPrev by omega)
  have hp_eq := colIdx5_inj h31.2 h32.2 (show colIdx5 s1.prev = colIdx5 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hm : s1.merged = s2.merged := by cases hm1 : s1.merged <;> cases hm2 : s2.merged <;> simp_all [bm1, bm2]
  have hrn : s1.reqNext = s2.reqNext := by cases hr1' : s1.reqNext <;> cases hr2' : s2.reqNext <;> simp_all [br1, br2]
  have hrc : s1.rClosed = s2.rClosed := by omega
  have hrt : s1.rTele = s2.rTele := by omega
  have hh6 : s1.has60 = s2.has60 := by rw [hz1.2.2.1, hz2.2.2.1]
  have hlb : s1.leftBusy = s2.leftBusy := by rw [hz1.2.2.2.1, hz2.2.2.2.1]
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  rcases s1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1',i1,j1,k1⟩
  rcases s2 with ⟨a2,b2,c2,d2,e2,f2,g2,h2',i2,j2,k2⟩
  dsimp only at hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  subst hl hr hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl⟩

private lemma mntiR_decode {lIdx r4 : Nat} {s : FrozenState}
    (hlt : mntiR_ctrl lIdx r4 s < mntiR_N) (_hl : lIdx ≤ 40)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let cid := mntiR_ctrl lIdx r4 s
    lIdx = mntiR_lIdxOf.get cid ∧ min r4 (mntiR_rLim lIdx) = mntiR_r4Of.get cid ∧ stripLB s = mntiR_fsOf.get cid := by
  set cid := mntiR_ctrl lIdx r4 s
  have hinv : mntiR_codeOf.get cid = mntiR_code lIdx r4 s := bsearchT16_sound hlt
  have hmeta := mntiR_meta_of_lt hlt
  unfold mntiR_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨hbounds', h3'⟩, hz'⟩, hceq'⟩, _⟩, _⟩ := hmeta
  have hrlim' := (mntiR_rLim_bounds (mntiR_lIdxOf.get cid)).2
  have hrlim1 := (mntiR_rLim_bounds lIdx).2
  have hno3 : ¬ (s.prevPrev = .st3 ∨ s.prev = .st3) := by
    intro h3; unfold mntiR_code at hinv; simp only [h3, ↓reduceIte] at hinv
    have hraw := Nat.eq_of_beq_eq_true hceq'; rw [hinv] at hraw
    unfold mntiR_rawCode at hraw
    have := colIdx5_lt h3'.1; have := colIdx5_lt h3'.2; have := (mntiR_fsOf.get cid).inOneX.isLt
    split_ifs at hraw <;> omega
  have h3s : (stripLB s).prevPrev ≠ .st3 ∧ (stripLB s).prev ≠ .st3 := ⟨fun h => hno3 (Or.inl h), fun h => hno3 (Or.inr h)⟩
  have hcd_eq : mntiR_rawCode lIdx (min r4 (mntiR_rLim lIdx)) (stripLB s) = mntiR_rawCode (mntiR_lIdxOf.get cid) (mntiR_r4Of.get cid) (mntiR_fsOf.get cid) := by
    rw [Nat.eq_of_beq_eq_true hceq', hinv]; unfold mntiR_code; simp [hno3]
  have hsnz : (stripLB s).rClosed = 0 ∧ (stripLB s).rTele = 0 ∧ (stripLB s).has60 = false ∧ (stripLB s).leftBusy = false ∧ (stripLB s).age = 0 ∧ (stripLB s).atR.val = 0 := by
    simp [stripLB, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
  exact mntiR_rawCode_inj (by omega) (by omega) h3s h3' hsnz hz' hcd_eq

theorem mntiR_step_mem {lIdx r4 : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : mntiR_ctrl lIdx r4 s < mntiR_N) (hl : lIdx ≤ 40) (hr4 : 1 ≤ r4) (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (r4 + 1) c) :
    mntiR_ctrl lIdx (r4 + 1) s' < mntiR_N ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (mntiR_ctrl lIdx r4 s, mntiR_ctrl lIdx (r4 + 1) s', b.params s c) ∈ mntiR_table.edges := by
  obtain ⟨hl_eq, hr_eq, hs_eq⟩ := mntiR_decode hlt hl hz
  set cid := mntiR_ctrl lIdx r4 s
  have hmeta := mntiR_meta_of_lt hlt
  unfold mntiR_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.2
  have hz' := frozenTransitions0_inv hz htr
  obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 0 (mntiR_fsOf.get cid) (mntiR_r4Of.get cid + 1) c := by
    rw [← hs_eq, ← hr_eq]
    by_cases hltR : r4 < mntiR_rLim lIdx
    · rw [show min r4 (mntiR_rLim lIdx) = r4 by omega]; exact htr_sl
    · have hge4 := (mntiR_rLim_bounds lIdx).1
      rw [frozenTransitions_ge5 0 (stripLB s) (r4 + 1) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 0 (stripLB s) (min r4 (mntiR_rLim lIdx) + 1) (by omega) c]; exact htr_sl
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hctrl_eq : mntiR_ctrl lIdx (r4 + 1) s' = mntiR_ctrl (mntiR_lIdxOf.get cid) (mntiR_r4Of.get cid + 1) s'' := by
    rw [← hl_eq, ← hr_eq]; unfold mntiR_ctrl mntiR_code
    have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
      have h1' : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
      have h2' : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
      rw [h1', h2']
    by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
    · simp [h3, hpp3.mp h3]
    · simp only [h3, hpp3.not.mp h3, ↓reduceIte]
      have hmin : min (r4 + 1) (mntiR_rLim lIdx) = min (min r4 (mntiR_rLim lIdx) + 1) (mntiR_rLim lIdx) := by omega
      rw [hmin, hsl_eq]
  refine ⟨by rw [hctrl_eq]; exact h2.1, hz', ?_⟩
  rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hs_eq, hpar_eq] using h2.2)

theorem mntiR_close_ge1 {is33 lf rf : Bool} {l4 r4 : Nat} {s : FrozenState}
    (hlt : mntiR_ctrl (mntiR_lIdx is33 l4 lf) r4 s < mntiR_N) (hr4 : 1 ≤ r4)
    (hlf0 : l4 = 0 → lf = false) (hlf1 : l4 = 1 → lf = false)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (hrf : rf = (decide (2 ≤ r4) && decide (s.prev = .st2)))
    (hmiss : mntiCanon is33 lf rf l4 r4 = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
      (mntiR_table.poolAt (mntiR_ctrl (mntiR_lIdx is33 l4 lf) r4 s)))) true 0 = true := by
  set lIdx := mntiR_lIdx is33 l4 lf
  have hl : lIdx ≤ 40 := by unfold lIdx mntiR_lIdx; cases is33 <;> split_ifs <;> omega
  obtain ⟨hl_eq, hr_eq, hs_eq⟩ := mntiR_decode hlt hl hz
  set cid := mntiR_ctrl lIdx r4 s
  have hmeta := mntiR_meta_of_lt hlt
  unfold mntiR_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.2
  have hge4 := (mntiR_rLim_bounds lIdx).1
  have h2 : decide (2 ≤ mntiR_r4Of.get cid) = decide (2 ≤ r4) := by rw [← hr_eq]; apply decide_eq_decide.mpr; omega
  have hcond : mntiR_isTail (mntiR_lIdxOf.get cid) = true ∨ mntiR_r4Of.get cid = mntiR_rLim (mntiR_lIdxOf.get cid) ∨
      mntiCanon (mntiR_is33Of (mntiR_lIdxOf.get cid)) (mntiR_lfOfIdx (mntiR_lIdxOf.get cid))
        (decide (2 ≤ mntiR_r4Of.get cid) && decide ((mntiR_fsOf.get cid).prev = .st2))
        (mntiR_l4OfIdx (mntiR_lIdxOf.get cid)) (mntiR_r4Of.get cid) = none := by
    rw [h2, ← hl_eq, ← hr_eq, ← hs_eq]
    by_cases ht : mntiR_isTail lIdx = true
    · exact Or.inl ht
    · by_cases hrlim : mntiR_rLim lIdx ≤ r4
      · exact Or.inr (Or.inl (by omega))
      · right; right
        have hlt_r : min r4 (mntiR_rLim lIdx) = r4 := by omega
        have his33 : mntiR_is33Of lIdx = is33 := mntiR_is33Of_lIdx is33 l4 lf
        have hl4_e : mntiR_l4OfIdx lIdx = l4 := mntiR_l4OfIdx_lIdx ht
        have hlf_e : mntiR_lfOfIdx lIdx = lf := mntiR_lfOfIdx_lIdx hlf0 hlf1 ht
        have hrf' : (decide (2 ≤ r4) && decide ((stripLB s).prev = .st2)) = rf := hrf.symm
        rw [hlt_r, his33, hl4_e, hlf_e, hrf']; exact hmiss
  simp only [hcond, ↓reduceIte] at hcl
  rw [mntiR_table, mkFixTableAdj_poolAt hlt]
  have hpp : (mntiR_fsOf.get cid).prevPrev.hasR = s.prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : (mntiR_fsOf.get cid).prev.hasR = s.prev.hasR := by rw [← hs_eq]; rfl
  have hpL : (mntiR_fsOf.get cid).prev.hasL = s.prev.hasL := by rw [← hs_eq]; rfl
  have hm : (mntiR_fsOf.get cid).merged = s.merged := by rw [← hs_eq]; rfl
  rw [h2, hpp, hpR, hpL, hm] at hcl
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

#print axioms mntiR_closedOK
#print axioms mntiR_open6_dom_L0
#print axioms mntiR_open6_dom_ge1
#print axioms mntiR_phaseA_dom
#print axioms mntiR_close_R0
#print axioms mntiR_phaseB_dom
#print axioms mntiR_step_mem
#print axioms mntiR_close_ge1

end Erdos1066.Lower19_72.CertRuleTails
