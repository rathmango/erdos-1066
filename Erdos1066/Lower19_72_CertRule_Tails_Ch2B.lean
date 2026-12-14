module

public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk2
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk3
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk4
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk5
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk6
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_Chk7

@[expose] public section

/-!
# Pure-Kernel Single-Interval Tail Certificate: `Ch2B` (`CleanStrip`, first `.st3` at `Lm`, `r_disj = r_post = 0`)
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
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

theorem ch2B_closedOK : ch2B_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 367
  · exact checkAdjChunk_sound ch2B_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 499
  · exact checkAdjChunk_sound ch2B_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 600
  · exact checkAdjChunk_sound ch2B_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 697
  · exact checkAdjChunk_sound ch2B_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 796
  · exact checkAdjChunk_sound ch2B_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 897
  · exact checkAdjChunk_sound ch2B_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 1218
  · exact checkAdjChunk_sound ch2B_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 1370
  · exact checkAdjChunk_sound ch2B_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 1490
  · exact checkAdjChunk_sound ch2B_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 1601
  · exact checkAdjChunk_sound ch2B_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 1708
  · exact checkAdjChunk_sound ch2B_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 2066
  · exact checkAdjChunk_sound ch2B_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 2228
  · exact checkAdjChunk_sound ch2B_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 2365
  · exact checkAdjChunk_sound ch2B_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 2493
  · exact checkAdjChunk_sound ch2B_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 2845
  · exact checkAdjChunk_sound ch2B_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 3191
  · exact checkAdjChunk_sound ch2B_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 3368
  · exact checkAdjChunk_sound ch2B_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 3514
  · exact checkAdjChunk_sound ch2B_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 3653
  · exact checkAdjChunk_sound ch2B_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 3780
  · exact checkAdjChunk_sound ch2B_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 3904
  · exact checkAdjChunk_sound ch2B_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 4024
  · exact checkAdjChunk_sound ch2B_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 4133
  · exact checkAdjChunk_sound ch2B_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 4312
  · exact checkAdjChunk_sound ch2B_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 4791
  · exact checkAdjChunk_sound ch2B_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 4976
  · exact checkAdjChunk_sound ch2B_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 5101
  · exact checkAdjChunk_sound ch2B_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 5218
  · exact checkAdjChunk_sound ch2B_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 5320
  · exact checkAdjChunk_sound ch2B_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 5428
  · exact checkAdjChunk_sound ch2B_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 5527
  · exact checkAdjChunk_sound ch2B_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 5618
  · exact checkAdjChunk_sound ch2B_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 5715
  · exact checkAdjChunk_sound ch2B_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 5808
  · exact checkAdjChunk_sound ch2B_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 5903
  · exact checkAdjChunk_sound ch2B_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 6243
  · exact checkAdjChunk_sound ch2B_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 6353
  · exact checkAdjChunk_sound ch2B_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 6436
  · exact checkAdjChunk_sound ch2B_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 6518
  · exact checkAdjChunk_sound ch2B_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 6599
  · exact checkAdjChunk_sound ch2B_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 6674
  · exact checkAdjChunk_sound ch2B_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 6739
  · exact checkAdjChunk_sound ch2B_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 7047
  · exact checkAdjChunk_sound ch2B_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 7162
  · exact checkAdjChunk_sound ch2B_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 7245
  · exact checkAdjChunk_sound ch2B_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 7314
  · exact checkAdjChunk_sound ch2B_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 7383
  · exact checkAdjChunk_sound ch2B_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 7446
  · exact checkAdjChunk_sound ch2B_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 7515
  · exact checkAdjChunk_sound ch2B_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 7578
  · exact checkAdjChunk_sound ch2B_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 7846
  · exact checkAdjChunk_sound ch2B_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 7971
  · exact checkAdjChunk_sound ch2B_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 8058
  · exact checkAdjChunk_sound ch2B_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 8134
  · exact checkAdjChunk_sound ch2B_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 8200
  · exact checkAdjChunk_sound ch2B_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 8269
  · exact checkAdjChunk_sound ch2B_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 8339
  · exact checkAdjChunk_sound ch2B_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 8415
  · exact checkAdjChunk_sound ch2B_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 8609
  · exact checkAdjChunk_sound ch2B_chk_59 c1 (by omega) h59 hc1
  by_cases h60 : c1 < 8768
  · exact checkAdjChunk_sound ch2B_chk_60 c1 (by omega) h60 hc1
  by_cases h61 : c1 < 8863
  · exact checkAdjChunk_sound ch2B_chk_61 c1 (by omega) h61 hc1
  by_cases h62 : c1 < 8954
  · exact checkAdjChunk_sound ch2B_chk_62 c1 (by omega) h62 hc1
  by_cases h63 : c1 < 9038
  · exact checkAdjChunk_sound ch2B_chk_63 c1 (by omega) h63 hc1
  by_cases h64 : c1 < 9118
  · exact checkAdjChunk_sound ch2B_chk_64 c1 (by omega) h64 hc1
  by_cases h65 : c1 < 9195
  · exact checkAdjChunk_sound ch2B_chk_65 c1 (by omega) h65 hc1
  by_cases h66 : c1 < 9274
  · exact checkAdjChunk_sound ch2B_chk_66 c1 (by omega) h66 hc1
  by_cases h67 : c1 < 9524
  · exact checkAdjChunk_sound ch2B_chk_67 c1 (by omega) h67 hc1
  by_cases h68 : c1 < 9651
  · exact checkAdjChunk_sound ch2B_chk_68 c1 (by omega) h68 hc1
  by_cases h69 : c1 < 9740
  · exact checkAdjChunk_sound ch2B_chk_69 c1 (by omega) h69 hc1
  by_cases h70 : c1 < 9821
  · exact checkAdjChunk_sound ch2B_chk_70 c1 (by omega) h70 hc1
  by_cases h71 : c1 < 9903
  · exact checkAdjChunk_sound ch2B_chk_71 c1 (by omega) h71 hc1
  by_cases h72 : c1 < 9983
  · exact checkAdjChunk_sound ch2B_chk_72 c1 (by omega) h72 hc1
  by_cases h73 : c1 < 10059
  · exact checkAdjChunk_sound ch2B_chk_73 c1 (by omega) h73 hc1
  by_cases h74 : c1 < 10194
  · exact checkAdjChunk_sound ch2B_chk_74 c1 (by omega) h74 hc1
  by_cases h75 : c1 < 10424
  · exact checkAdjChunk_sound ch2B_chk_75 c1 (by omega) h75 hc1
  by_cases h76 : c1 < 10534
  · exact checkAdjChunk_sound ch2B_chk_76 c1 (by omega) h76 hc1
  by_cases h77 : c1 < 10631
  · exact checkAdjChunk_sound ch2B_chk_77 c1 (by omega) h77 hc1
  by_cases h78 : c1 < 10719
  · exact checkAdjChunk_sound ch2B_chk_78 c1 (by omega) h78 hc1
  by_cases h79 : c1 < 10803
  · exact checkAdjChunk_sound ch2B_chk_79 c1 (by omega) h79 hc1
  by_cases h80 : c1 < 10884
  · exact checkAdjChunk_sound ch2B_chk_80 c1 (by omega) h80 hc1
  by_cases h81 : c1 < 10971
  · exact checkAdjChunk_sound ch2B_chk_81 c1 (by omega) h81 hc1
  by_cases h82 : c1 < 11182
  · exact checkAdjChunk_sound ch2B_chk_82 c1 (by omega) h82 hc1
  by_cases h83 : c1 < 11325
  · exact checkAdjChunk_sound ch2B_chk_83 c1 (by omega) h83 hc1
  by_cases h84 : c1 < 11440
  · exact checkAdjChunk_sound ch2B_chk_84 c1 (by omega) h84 hc1
  by_cases h85 : c1 < 11541
  · exact checkAdjChunk_sound ch2B_chk_85 c1 (by omega) h85 hc1
  by_cases h86 : c1 < 11629
  · exact checkAdjChunk_sound ch2B_chk_86 c1 (by omega) h86 hc1
  by_cases h87 : c1 < 11715
  · exact checkAdjChunk_sound ch2B_chk_87 c1 (by omega) h87 hc1
  by_cases h88 : c1 < 11799
  · exact checkAdjChunk_sound ch2B_chk_88 c1 (by omega) h88 hc1
  by_cases h89 : c1 < 12026
  · exact checkAdjChunk_sound ch2B_chk_89 c1 (by omega) h89 hc1
  by_cases h90 : c1 < 12154
  · exact checkAdjChunk_sound ch2B_chk_90 c1 (by omega) h90 hc1
  by_cases h91 : c1 < 12236
  · exact checkAdjChunk_sound ch2B_chk_91 c1 (by omega) h91 hc1
  by_cases h92 : c1 < 12310
  · exact checkAdjChunk_sound ch2B_chk_92 c1 (by omega) h92 hc1
  by_cases h93 : c1 < 12388
  · exact checkAdjChunk_sound ch2B_chk_93 c1 (by omega) h93 hc1
  by_cases h94 : c1 < 12466
  · exact checkAdjChunk_sound ch2B_chk_94 c1 (by omega) h94 hc1
  by_cases h95 : c1 < 12530
  · exact checkAdjChunk_sound ch2B_chk_95 c1 (by omega) h95 hc1
  by_cases h96 : c1 < 12601
  · exact checkAdjChunk_sound ch2B_chk_96 c1 (by omega) h96 hc1
  by_cases h97 : c1 < 12782
  · exact checkAdjChunk_sound ch2B_chk_97 c1 (by omega) h97 hc1
  by_cases h98 : c1 < 12955
  · exact checkAdjChunk_sound ch2B_chk_98 c1 (by omega) h98 hc1
  by_cases h99 : c1 < 13043
  · exact checkAdjChunk_sound ch2B_chk_99 c1 (by omega) h99 hc1
  by_cases h100 : c1 < 13133
  · exact checkAdjChunk_sound ch2B_chk_100 c1 (by omega) h100 hc1
  by_cases h101 : c1 < 13224
  · exact checkAdjChunk_sound ch2B_chk_101 c1 (by omega) h101 hc1
  by_cases h102 : c1 < 13307
  · exact checkAdjChunk_sound ch2B_chk_102 c1 (by omega) h102 hc1
  by_cases h103 : c1 < 13394
  · exact checkAdjChunk_sound ch2B_chk_103 c1 (by omega) h103 hc1
  by_cases h104 : c1 < 13480
  · exact checkAdjChunk_sound ch2B_chk_104 c1 (by omega) h104 hc1
  by_cases h105 : c1 < 13659
  · exact checkAdjChunk_sound ch2B_chk_105 c1 (by omega) h105 hc1
  by_cases h106 : c1 < 13795
  · exact checkAdjChunk_sound ch2B_chk_106 c1 (by omega) h106 hc1
  by_cases h107 : c1 < 13882
  · exact checkAdjChunk_sound ch2B_chk_107 c1 (by omega) h107 hc1
  by_cases h108 : c1 < 13953
  · exact checkAdjChunk_sound ch2B_chk_108 c1 (by omega) h108 hc1
  by_cases h109 : c1 < 14031
  · exact checkAdjChunk_sound ch2B_chk_109 c1 (by omega) h109 hc1
  by_cases h110 : c1 < 14102
  · exact checkAdjChunk_sound ch2B_chk_110 c1 (by omega) h110 hc1
  by_cases h111 : c1 < 14164
  · exact checkAdjChunk_sound ch2B_chk_111 c1 (by omega) h111 hc1
  by_cases h112 : c1 < 14237
  · exact checkAdjChunk_sound ch2B_chk_112 c1 (by omega) h112 hc1
  by_cases h113 : c1 < 14333
  · exact checkAdjChunk_sound ch2B_chk_113 c1 (by omega) h113 hc1
  by_cases h114 : c1 < 14541
  · exact checkAdjChunk_sound ch2B_chk_114 c1 (by omega) h114 hc1
  by_cases h115 : c1 < 14670
  · exact checkAdjChunk_sound ch2B_chk_115 c1 (by omega) h115 hc1
  by_cases h116 : c1 < 14767
  · exact checkAdjChunk_sound ch2B_chk_116 c1 (by omega) h116 hc1
  by_cases h117 : c1 < 14865
  · exact checkAdjChunk_sound ch2B_chk_117 c1 (by omega) h117 hc1
  by_cases h118 : c1 < 14956
  · exact checkAdjChunk_sound ch2B_chk_118 c1 (by omega) h118 hc1
  by_cases h119 : c1 < 15047
  · exact checkAdjChunk_sound ch2B_chk_119 c1 (by omega) h119 hc1
  by_cases h120 : c1 < 15143
  · exact checkAdjChunk_sound ch2B_chk_120 c1 (by omega) h120 hc1
  by_cases h121 : c1 < 15336
  · exact checkAdjChunk_sound ch2B_chk_121 c1 (by omega) h121 hc1
  by_cases h122 : c1 < 15475
  · exact checkAdjChunk_sound ch2B_chk_122 c1 (by omega) h122 hc1
  by_cases h123 : c1 < 15563
  · exact checkAdjChunk_sound ch2B_chk_123 c1 (by omega) h123 hc1
  by_cases h124 : c1 < 15651
  · exact checkAdjChunk_sound ch2B_chk_124 c1 (by omega) h124 hc1
  by_cases h125 : c1 < 15738
  · exact checkAdjChunk_sound ch2B_chk_125 c1 (by omega) h125 hc1
  by_cases h126 : c1 < 15819
  · exact checkAdjChunk_sound ch2B_chk_126 c1 (by omega) h126 hc1
  by_cases h127 : c1 < 15914
  · exact checkAdjChunk_sound ch2B_chk_127 c1 (by omega) h127 hc1
  by_cases h128 : c1 < 16030
  · exact checkAdjChunk_sound ch2B_chk_128 c1 (by omega) h128 hc1
  by_cases h129 : c1 < 16247
  · exact checkAdjChunk_sound ch2B_chk_129 c1 (by omega) h129 hc1
  by_cases h130 : c1 < 16371
  · exact checkAdjChunk_sound ch2B_chk_130 c1 (by omega) h130 hc1
  by_cases h131 : c1 < 16467
  · exact checkAdjChunk_sound ch2B_chk_131 c1 (by omega) h131 hc1
  by_cases h132 : c1 < 16578
  · exact checkAdjChunk_sound ch2B_chk_132 c1 (by omega) h132 hc1
  by_cases h133 : c1 < 16669
  · exact checkAdjChunk_sound ch2B_chk_133 c1 (by omega) h133 hc1
  by_cases h134 : c1 < 16771
  · exact checkAdjChunk_sound ch2B_chk_134 c1 (by omega) h134 hc1
  by_cases h135 : c1 < 16909
  · exact checkAdjChunk_sound ch2B_chk_135 c1 (by omega) h135 hc1
  by_cases h136 : c1 < 17106
  · exact checkAdjChunk_sound ch2B_chk_136 c1 (by omega) h136 hc1
  by_cases h137 : c1 < 17207
  · exact checkAdjChunk_sound ch2B_chk_137 c1 (by omega) h137 hc1
  by_cases h138 : c1 < 17303
  · exact checkAdjChunk_sound ch2B_chk_138 c1 (by omega) h138 hc1
  by_cases h139 : c1 < 17399
  · exact checkAdjChunk_sound ch2B_chk_139 c1 (by omega) h139 hc1
  by_cases h140 : c1 < 17491
  · exact checkAdjChunk_sound ch2B_chk_140 c1 (by omega) h140 hc1
  by_cases h141 : c1 < 17583
  · exact checkAdjChunk_sound ch2B_chk_141 c1 (by omega) h141 hc1
  by_cases h142 : c1 < 17683
  · exact checkAdjChunk_sound ch2B_chk_142 c1 (by omega) h142 hc1
  by_cases h143 : c1 < 17867
  · exact checkAdjChunk_sound ch2B_chk_143 c1 (by omega) h143 hc1
  by_cases h144 : c1 < 17998
  · exact checkAdjChunk_sound ch2B_chk_144 c1 (by omega) h144 hc1
  by_cases h145 : c1 < 18085
  · exact checkAdjChunk_sound ch2B_chk_145 c1 (by omega) h145 hc1
  by_cases h146 : c1 < 18170
  · exact checkAdjChunk_sound ch2B_chk_146 c1 (by omega) h146 hc1
  by_cases h147 : c1 < 18235
  · exact checkAdjChunk_sound ch2B_chk_147 c1 (by omega) h147 hc1
  by_cases h148 : c1 < 18305
  · exact checkAdjChunk_sound ch2B_chk_148 c1 (by omega) h148 hc1
  by_cases h149 : c1 < 18372
  · exact checkAdjChunk_sound ch2B_chk_149 c1 (by omega) h149 hc1
  by_cases h150 : c1 < 18450
  · exact checkAdjChunk_sound ch2B_chk_150 c1 (by omega) h150 hc1
  by_cases h151 : c1 < 18540
  · exact checkAdjChunk_sound ch2B_chk_151 c1 (by omega) h151 hc1
  by_cases h152 : c1 < 18689
  · exact checkAdjChunk_sound ch2B_chk_152 c1 (by omega) h152 hc1
  by_cases h153 : c1 < 18794
  · exact checkAdjChunk_sound ch2B_chk_153 c1 (by omega) h153 hc1
  by_cases h154 : c1 < 18863
  · exact checkAdjChunk_sound ch2B_chk_154 c1 (by omega) h154 hc1
  by_cases h155 : c1 < 18926
  · exact checkAdjChunk_sound ch2B_chk_155 c1 (by omega) h155 hc1
  by_cases h156 : c1 < 18984
  · exact checkAdjChunk_sound ch2B_chk_156 c1 (by omega) h156 hc1
  by_cases h157 : c1 < 19047
  · exact checkAdjChunk_sound ch2B_chk_157 c1 (by omega) h157 hc1
  by_cases h158 : c1 < 19107
  · exact checkAdjChunk_sound ch2B_chk_158 c1 (by omega) h158 hc1
  by_cases h159 : c1 < 19163
  · exact checkAdjChunk_sound ch2B_chk_159 c1 (by omega) h159 hc1
  by_cases h160 : c1 < 19231
  · exact checkAdjChunk_sound ch2B_chk_160 c1 (by omega) h160 hc1
  by_cases h161 : c1 < 19318
  · exact checkAdjChunk_sound ch2B_chk_161 c1 (by omega) h161 hc1
  by_cases h162 : c1 < 19411
  · exact checkAdjChunk_sound ch2B_chk_162 c1 (by omega) h162 hc1
  by_cases h163 : c1 < 19467
  · exact checkAdjChunk_sound ch2B_chk_163 c1 (by omega) h163 hc1
  exact checkAdjChunk_sound ch2B_chk_164 c1 (by omega) hc1 hc1

private lemma ch2B_meta_of_lt {cid : Nat} (hc : cid < ch2B_N) : ch2B_checkNodeMeta cid = true := by
  by_cases h0 : cid < 60
  · exact checkRangeAll_sound ch2B_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 120
  · exact checkRangeAll_sound ch2B_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 180
  · exact checkRangeAll_sound ch2B_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 240
  · exact checkRangeAll_sound ch2B_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 300
  · exact checkRangeAll_sound ch2B_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 360
  · exact checkRangeAll_sound ch2B_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 420
  · exact checkRangeAll_sound ch2B_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 480
  · exact checkRangeAll_sound ch2B_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 540
  · exact checkRangeAll_sound ch2B_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 600
  · exact checkRangeAll_sound ch2B_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 660
  · exact checkRangeAll_sound ch2B_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 720
  · exact checkRangeAll_sound ch2B_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 780
  · exact checkRangeAll_sound ch2B_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 840
  · exact checkRangeAll_sound ch2B_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 900
  · exact checkRangeAll_sound ch2B_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 960
  · exact checkRangeAll_sound ch2B_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1020
  · exact checkRangeAll_sound ch2B_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1080
  · exact checkRangeAll_sound ch2B_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1140
  · exact checkRangeAll_sound ch2B_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1200
  · exact checkRangeAll_sound ch2B_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1260
  · exact checkRangeAll_sound ch2B_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1320
  · exact checkRangeAll_sound ch2B_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1380
  · exact checkRangeAll_sound ch2B_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1440
  · exact checkRangeAll_sound ch2B_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 1500
  · exact checkRangeAll_sound ch2B_meta_chk_24 (by omega) h24
  by_cases h25 : cid < 1560
  · exact checkRangeAll_sound ch2B_meta_chk_25 (by omega) h25
  by_cases h26 : cid < 1620
  · exact checkRangeAll_sound ch2B_meta_chk_26 (by omega) h26
  by_cases h27 : cid < 1680
  · exact checkRangeAll_sound ch2B_meta_chk_27 (by omega) h27
  by_cases h28 : cid < 1740
  · exact checkRangeAll_sound ch2B_meta_chk_28 (by omega) h28
  by_cases h29 : cid < 1800
  · exact checkRangeAll_sound ch2B_meta_chk_29 (by omega) h29
  by_cases h30 : cid < 1860
  · exact checkRangeAll_sound ch2B_meta_chk_30 (by omega) h30
  by_cases h31 : cid < 1920
  · exact checkRangeAll_sound ch2B_meta_chk_31 (by omega) h31
  by_cases h32 : cid < 1980
  · exact checkRangeAll_sound ch2B_meta_chk_32 (by omega) h32
  by_cases h33 : cid < 2040
  · exact checkRangeAll_sound ch2B_meta_chk_33 (by omega) h33
  by_cases h34 : cid < 2100
  · exact checkRangeAll_sound ch2B_meta_chk_34 (by omega) h34
  by_cases h35 : cid < 2160
  · exact checkRangeAll_sound ch2B_meta_chk_35 (by omega) h35
  by_cases h36 : cid < 2220
  · exact checkRangeAll_sound ch2B_meta_chk_36 (by omega) h36
  by_cases h37 : cid < 2280
  · exact checkRangeAll_sound ch2B_meta_chk_37 (by omega) h37
  by_cases h38 : cid < 2340
  · exact checkRangeAll_sound ch2B_meta_chk_38 (by omega) h38
  by_cases h39 : cid < 2400
  · exact checkRangeAll_sound ch2B_meta_chk_39 (by omega) h39
  by_cases h40 : cid < 2460
  · exact checkRangeAll_sound ch2B_meta_chk_40 (by omega) h40
  by_cases h41 : cid < 2520
  · exact checkRangeAll_sound ch2B_meta_chk_41 (by omega) h41
  by_cases h42 : cid < 2580
  · exact checkRangeAll_sound ch2B_meta_chk_42 (by omega) h42
  by_cases h43 : cid < 2640
  · exact checkRangeAll_sound ch2B_meta_chk_43 (by omega) h43
  by_cases h44 : cid < 2700
  · exact checkRangeAll_sound ch2B_meta_chk_44 (by omega) h44
  by_cases h45 : cid < 2760
  · exact checkRangeAll_sound ch2B_meta_chk_45 (by omega) h45
  by_cases h46 : cid < 2820
  · exact checkRangeAll_sound ch2B_meta_chk_46 (by omega) h46
  by_cases h47 : cid < 2880
  · exact checkRangeAll_sound ch2B_meta_chk_47 (by omega) h47
  by_cases h48 : cid < 2940
  · exact checkRangeAll_sound ch2B_meta_chk_48 (by omega) h48
  by_cases h49 : cid < 3000
  · exact checkRangeAll_sound ch2B_meta_chk_49 (by omega) h49
  by_cases h50 : cid < 3060
  · exact checkRangeAll_sound ch2B_meta_chk_50 (by omega) h50
  by_cases h51 : cid < 3120
  · exact checkRangeAll_sound ch2B_meta_chk_51 (by omega) h51
  by_cases h52 : cid < 3180
  · exact checkRangeAll_sound ch2B_meta_chk_52 (by omega) h52
  by_cases h53 : cid < 3240
  · exact checkRangeAll_sound ch2B_meta_chk_53 (by omega) h53
  by_cases h54 : cid < 3300
  · exact checkRangeAll_sound ch2B_meta_chk_54 (by omega) h54
  by_cases h55 : cid < 3360
  · exact checkRangeAll_sound ch2B_meta_chk_55 (by omega) h55
  by_cases h56 : cid < 3420
  · exact checkRangeAll_sound ch2B_meta_chk_56 (by omega) h56
  by_cases h57 : cid < 3480
  · exact checkRangeAll_sound ch2B_meta_chk_57 (by omega) h57
  by_cases h58 : cid < 3540
  · exact checkRangeAll_sound ch2B_meta_chk_58 (by omega) h58
  by_cases h59 : cid < 3600
  · exact checkRangeAll_sound ch2B_meta_chk_59 (by omega) h59
  by_cases h60 : cid < 3660
  · exact checkRangeAll_sound ch2B_meta_chk_60 (by omega) h60
  by_cases h61 : cid < 3720
  · exact checkRangeAll_sound ch2B_meta_chk_61 (by omega) h61
  by_cases h62 : cid < 3780
  · exact checkRangeAll_sound ch2B_meta_chk_62 (by omega) h62
  by_cases h63 : cid < 3840
  · exact checkRangeAll_sound ch2B_meta_chk_63 (by omega) h63
  by_cases h64 : cid < 3900
  · exact checkRangeAll_sound ch2B_meta_chk_64 (by omega) h64
  by_cases h65 : cid < 3960
  · exact checkRangeAll_sound ch2B_meta_chk_65 (by omega) h65
  by_cases h66 : cid < 4020
  · exact checkRangeAll_sound ch2B_meta_chk_66 (by omega) h66
  by_cases h67 : cid < 4080
  · exact checkRangeAll_sound ch2B_meta_chk_67 (by omega) h67
  by_cases h68 : cid < 4140
  · exact checkRangeAll_sound ch2B_meta_chk_68 (by omega) h68
  by_cases h69 : cid < 4200
  · exact checkRangeAll_sound ch2B_meta_chk_69 (by omega) h69
  by_cases h70 : cid < 4260
  · exact checkRangeAll_sound ch2B_meta_chk_70 (by omega) h70
  by_cases h71 : cid < 4320
  · exact checkRangeAll_sound ch2B_meta_chk_71 (by omega) h71
  by_cases h72 : cid < 4380
  · exact checkRangeAll_sound ch2B_meta_chk_72 (by omega) h72
  by_cases h73 : cid < 4440
  · exact checkRangeAll_sound ch2B_meta_chk_73 (by omega) h73
  by_cases h74 : cid < 4500
  · exact checkRangeAll_sound ch2B_meta_chk_74 (by omega) h74
  by_cases h75 : cid < 4560
  · exact checkRangeAll_sound ch2B_meta_chk_75 (by omega) h75
  by_cases h76 : cid < 4620
  · exact checkRangeAll_sound ch2B_meta_chk_76 (by omega) h76
  by_cases h77 : cid < 4680
  · exact checkRangeAll_sound ch2B_meta_chk_77 (by omega) h77
  by_cases h78 : cid < 4740
  · exact checkRangeAll_sound ch2B_meta_chk_78 (by omega) h78
  by_cases h79 : cid < 4800
  · exact checkRangeAll_sound ch2B_meta_chk_79 (by omega) h79
  by_cases h80 : cid < 4860
  · exact checkRangeAll_sound ch2B_meta_chk_80 (by omega) h80
  by_cases h81 : cid < 4920
  · exact checkRangeAll_sound ch2B_meta_chk_81 (by omega) h81
  by_cases h82 : cid < 4980
  · exact checkRangeAll_sound ch2B_meta_chk_82 (by omega) h82
  by_cases h83 : cid < 5040
  · exact checkRangeAll_sound ch2B_meta_chk_83 (by omega) h83
  by_cases h84 : cid < 5100
  · exact checkRangeAll_sound ch2B_meta_chk_84 (by omega) h84
  by_cases h85 : cid < 5160
  · exact checkRangeAll_sound ch2B_meta_chk_85 (by omega) h85
  by_cases h86 : cid < 5220
  · exact checkRangeAll_sound ch2B_meta_chk_86 (by omega) h86
  by_cases h87 : cid < 5280
  · exact checkRangeAll_sound ch2B_meta_chk_87 (by omega) h87
  by_cases h88 : cid < 5340
  · exact checkRangeAll_sound ch2B_meta_chk_88 (by omega) h88
  by_cases h89 : cid < 5400
  · exact checkRangeAll_sound ch2B_meta_chk_89 (by omega) h89
  by_cases h90 : cid < 5460
  · exact checkRangeAll_sound ch2B_meta_chk_90 (by omega) h90
  by_cases h91 : cid < 5520
  · exact checkRangeAll_sound ch2B_meta_chk_91 (by omega) h91
  by_cases h92 : cid < 5580
  · exact checkRangeAll_sound ch2B_meta_chk_92 (by omega) h92
  by_cases h93 : cid < 5640
  · exact checkRangeAll_sound ch2B_meta_chk_93 (by omega) h93
  by_cases h94 : cid < 5700
  · exact checkRangeAll_sound ch2B_meta_chk_94 (by omega) h94
  by_cases h95 : cid < 5760
  · exact checkRangeAll_sound ch2B_meta_chk_95 (by omega) h95
  by_cases h96 : cid < 5820
  · exact checkRangeAll_sound ch2B_meta_chk_96 (by omega) h96
  by_cases h97 : cid < 5880
  · exact checkRangeAll_sound ch2B_meta_chk_97 (by omega) h97
  by_cases h98 : cid < 5940
  · exact checkRangeAll_sound ch2B_meta_chk_98 (by omega) h98
  by_cases h99 : cid < 6000
  · exact checkRangeAll_sound ch2B_meta_chk_99 (by omega) h99
  by_cases h100 : cid < 6060
  · exact checkRangeAll_sound ch2B_meta_chk_100 (by omega) h100
  by_cases h101 : cid < 6120
  · exact checkRangeAll_sound ch2B_meta_chk_101 (by omega) h101
  by_cases h102 : cid < 6180
  · exact checkRangeAll_sound ch2B_meta_chk_102 (by omega) h102
  by_cases h103 : cid < 6240
  · exact checkRangeAll_sound ch2B_meta_chk_103 (by omega) h103
  by_cases h104 : cid < 6300
  · exact checkRangeAll_sound ch2B_meta_chk_104 (by omega) h104
  by_cases h105 : cid < 6360
  · exact checkRangeAll_sound ch2B_meta_chk_105 (by omega) h105
  by_cases h106 : cid < 6420
  · exact checkRangeAll_sound ch2B_meta_chk_106 (by omega) h106
  by_cases h107 : cid < 6480
  · exact checkRangeAll_sound ch2B_meta_chk_107 (by omega) h107
  by_cases h108 : cid < 6540
  · exact checkRangeAll_sound ch2B_meta_chk_108 (by omega) h108
  by_cases h109 : cid < 6600
  · exact checkRangeAll_sound ch2B_meta_chk_109 (by omega) h109
  by_cases h110 : cid < 6660
  · exact checkRangeAll_sound ch2B_meta_chk_110 (by omega) h110
  by_cases h111 : cid < 6720
  · exact checkRangeAll_sound ch2B_meta_chk_111 (by omega) h111
  by_cases h112 : cid < 6780
  · exact checkRangeAll_sound ch2B_meta_chk_112 (by omega) h112
  by_cases h113 : cid < 6840
  · exact checkRangeAll_sound ch2B_meta_chk_113 (by omega) h113
  by_cases h114 : cid < 6900
  · exact checkRangeAll_sound ch2B_meta_chk_114 (by omega) h114
  by_cases h115 : cid < 6960
  · exact checkRangeAll_sound ch2B_meta_chk_115 (by omega) h115
  by_cases h116 : cid < 7020
  · exact checkRangeAll_sound ch2B_meta_chk_116 (by omega) h116
  by_cases h117 : cid < 7080
  · exact checkRangeAll_sound ch2B_meta_chk_117 (by omega) h117
  by_cases h118 : cid < 7140
  · exact checkRangeAll_sound ch2B_meta_chk_118 (by omega) h118
  by_cases h119 : cid < 7200
  · exact checkRangeAll_sound ch2B_meta_chk_119 (by omega) h119
  by_cases h120 : cid < 7260
  · exact checkRangeAll_sound ch2B_meta_chk_120 (by omega) h120
  by_cases h121 : cid < 7320
  · exact checkRangeAll_sound ch2B_meta_chk_121 (by omega) h121
  by_cases h122 : cid < 7380
  · exact checkRangeAll_sound ch2B_meta_chk_122 (by omega) h122
  by_cases h123 : cid < 7440
  · exact checkRangeAll_sound ch2B_meta_chk_123 (by omega) h123
  by_cases h124 : cid < 7500
  · exact checkRangeAll_sound ch2B_meta_chk_124 (by omega) h124
  by_cases h125 : cid < 7560
  · exact checkRangeAll_sound ch2B_meta_chk_125 (by omega) h125
  by_cases h126 : cid < 7620
  · exact checkRangeAll_sound ch2B_meta_chk_126 (by omega) h126
  by_cases h127 : cid < 7680
  · exact checkRangeAll_sound ch2B_meta_chk_127 (by omega) h127
  by_cases h128 : cid < 7740
  · exact checkRangeAll_sound ch2B_meta_chk_128 (by omega) h128
  by_cases h129 : cid < 7800
  · exact checkRangeAll_sound ch2B_meta_chk_129 (by omega) h129
  by_cases h130 : cid < 7860
  · exact checkRangeAll_sound ch2B_meta_chk_130 (by omega) h130
  by_cases h131 : cid < 7920
  · exact checkRangeAll_sound ch2B_meta_chk_131 (by omega) h131
  by_cases h132 : cid < 7980
  · exact checkRangeAll_sound ch2B_meta_chk_132 (by omega) h132
  by_cases h133 : cid < 8040
  · exact checkRangeAll_sound ch2B_meta_chk_133 (by omega) h133
  by_cases h134 : cid < 8100
  · exact checkRangeAll_sound ch2B_meta_chk_134 (by omega) h134
  by_cases h135 : cid < 8160
  · exact checkRangeAll_sound ch2B_meta_chk_135 (by omega) h135
  by_cases h136 : cid < 8220
  · exact checkRangeAll_sound ch2B_meta_chk_136 (by omega) h136
  by_cases h137 : cid < 8280
  · exact checkRangeAll_sound ch2B_meta_chk_137 (by omega) h137
  by_cases h138 : cid < 8340
  · exact checkRangeAll_sound ch2B_meta_chk_138 (by omega) h138
  by_cases h139 : cid < 8400
  · exact checkRangeAll_sound ch2B_meta_chk_139 (by omega) h139
  by_cases h140 : cid < 8460
  · exact checkRangeAll_sound ch2B_meta_chk_140 (by omega) h140
  by_cases h141 : cid < 8520
  · exact checkRangeAll_sound ch2B_meta_chk_141 (by omega) h141
  by_cases h142 : cid < 8580
  · exact checkRangeAll_sound ch2B_meta_chk_142 (by omega) h142
  by_cases h143 : cid < 8640
  · exact checkRangeAll_sound ch2B_meta_chk_143 (by omega) h143
  by_cases h144 : cid < 8700
  · exact checkRangeAll_sound ch2B_meta_chk_144 (by omega) h144
  by_cases h145 : cid < 8760
  · exact checkRangeAll_sound ch2B_meta_chk_145 (by omega) h145
  by_cases h146 : cid < 8820
  · exact checkRangeAll_sound ch2B_meta_chk_146 (by omega) h146
  by_cases h147 : cid < 8880
  · exact checkRangeAll_sound ch2B_meta_chk_147 (by omega) h147
  by_cases h148 : cid < 8940
  · exact checkRangeAll_sound ch2B_meta_chk_148 (by omega) h148
  by_cases h149 : cid < 9000
  · exact checkRangeAll_sound ch2B_meta_chk_149 (by omega) h149
  by_cases h150 : cid < 9060
  · exact checkRangeAll_sound ch2B_meta_chk_150 (by omega) h150
  by_cases h151 : cid < 9120
  · exact checkRangeAll_sound ch2B_meta_chk_151 (by omega) h151
  by_cases h152 : cid < 9180
  · exact checkRangeAll_sound ch2B_meta_chk_152 (by omega) h152
  by_cases h153 : cid < 9240
  · exact checkRangeAll_sound ch2B_meta_chk_153 (by omega) h153
  by_cases h154 : cid < 9300
  · exact checkRangeAll_sound ch2B_meta_chk_154 (by omega) h154
  by_cases h155 : cid < 9360
  · exact checkRangeAll_sound ch2B_meta_chk_155 (by omega) h155
  by_cases h156 : cid < 9420
  · exact checkRangeAll_sound ch2B_meta_chk_156 (by omega) h156
  by_cases h157 : cid < 9480
  · exact checkRangeAll_sound ch2B_meta_chk_157 (by omega) h157
  by_cases h158 : cid < 9540
  · exact checkRangeAll_sound ch2B_meta_chk_158 (by omega) h158
  by_cases h159 : cid < 9600
  · exact checkRangeAll_sound ch2B_meta_chk_159 (by omega) h159
  by_cases h160 : cid < 9660
  · exact checkRangeAll_sound ch2B_meta_chk_160 (by omega) h160
  by_cases h161 : cid < 9720
  · exact checkRangeAll_sound ch2B_meta_chk_161 (by omega) h161
  by_cases h162 : cid < 9780
  · exact checkRangeAll_sound ch2B_meta_chk_162 (by omega) h162
  by_cases h163 : cid < 9840
  · exact checkRangeAll_sound ch2B_meta_chk_163 (by omega) h163
  by_cases h164 : cid < 9900
  · exact checkRangeAll_sound ch2B_meta_chk_164 (by omega) h164
  by_cases h165 : cid < 9960
  · exact checkRangeAll_sound ch2B_meta_chk_165 (by omega) h165
  by_cases h166 : cid < 10020
  · exact checkRangeAll_sound ch2B_meta_chk_166 (by omega) h166
  by_cases h167 : cid < 10080
  · exact checkRangeAll_sound ch2B_meta_chk_167 (by omega) h167
  by_cases h168 : cid < 10140
  · exact checkRangeAll_sound ch2B_meta_chk_168 (by omega) h168
  by_cases h169 : cid < 10200
  · exact checkRangeAll_sound ch2B_meta_chk_169 (by omega) h169
  by_cases h170 : cid < 10260
  · exact checkRangeAll_sound ch2B_meta_chk_170 (by omega) h170
  by_cases h171 : cid < 10320
  · exact checkRangeAll_sound ch2B_meta_chk_171 (by omega) h171
  by_cases h172 : cid < 10380
  · exact checkRangeAll_sound ch2B_meta_chk_172 (by omega) h172
  by_cases h173 : cid < 10440
  · exact checkRangeAll_sound ch2B_meta_chk_173 (by omega) h173
  by_cases h174 : cid < 10500
  · exact checkRangeAll_sound ch2B_meta_chk_174 (by omega) h174
  by_cases h175 : cid < 10560
  · exact checkRangeAll_sound ch2B_meta_chk_175 (by omega) h175
  by_cases h176 : cid < 10620
  · exact checkRangeAll_sound ch2B_meta_chk_176 (by omega) h176
  by_cases h177 : cid < 10680
  · exact checkRangeAll_sound ch2B_meta_chk_177 (by omega) h177
  by_cases h178 : cid < 10740
  · exact checkRangeAll_sound ch2B_meta_chk_178 (by omega) h178
  by_cases h179 : cid < 10800
  · exact checkRangeAll_sound ch2B_meta_chk_179 (by omega) h179
  by_cases h180 : cid < 10860
  · exact checkRangeAll_sound ch2B_meta_chk_180 (by omega) h180
  by_cases h181 : cid < 10920
  · exact checkRangeAll_sound ch2B_meta_chk_181 (by omega) h181
  by_cases h182 : cid < 10980
  · exact checkRangeAll_sound ch2B_meta_chk_182 (by omega) h182
  by_cases h183 : cid < 11040
  · exact checkRangeAll_sound ch2B_meta_chk_183 (by omega) h183
  by_cases h184 : cid < 11100
  · exact checkRangeAll_sound ch2B_meta_chk_184 (by omega) h184
  by_cases h185 : cid < 11160
  · exact checkRangeAll_sound ch2B_meta_chk_185 (by omega) h185
  by_cases h186 : cid < 11220
  · exact checkRangeAll_sound ch2B_meta_chk_186 (by omega) h186
  by_cases h187 : cid < 11280
  · exact checkRangeAll_sound ch2B_meta_chk_187 (by omega) h187
  by_cases h188 : cid < 11340
  · exact checkRangeAll_sound ch2B_meta_chk_188 (by omega) h188
  by_cases h189 : cid < 11400
  · exact checkRangeAll_sound ch2B_meta_chk_189 (by omega) h189
  by_cases h190 : cid < 11460
  · exact checkRangeAll_sound ch2B_meta_chk_190 (by omega) h190
  by_cases h191 : cid < 11520
  · exact checkRangeAll_sound ch2B_meta_chk_191 (by omega) h191
  by_cases h192 : cid < 11580
  · exact checkRangeAll_sound ch2B_meta_chk_192 (by omega) h192
  by_cases h193 : cid < 11640
  · exact checkRangeAll_sound ch2B_meta_chk_193 (by omega) h193
  by_cases h194 : cid < 11700
  · exact checkRangeAll_sound ch2B_meta_chk_194 (by omega) h194
  by_cases h195 : cid < 11760
  · exact checkRangeAll_sound ch2B_meta_chk_195 (by omega) h195
  by_cases h196 : cid < 11820
  · exact checkRangeAll_sound ch2B_meta_chk_196 (by omega) h196
  by_cases h197 : cid < 11880
  · exact checkRangeAll_sound ch2B_meta_chk_197 (by omega) h197
  by_cases h198 : cid < 11940
  · exact checkRangeAll_sound ch2B_meta_chk_198 (by omega) h198
  by_cases h199 : cid < 12000
  · exact checkRangeAll_sound ch2B_meta_chk_199 (by omega) h199
  by_cases h200 : cid < 12060
  · exact checkRangeAll_sound ch2B_meta_chk_200 (by omega) h200
  by_cases h201 : cid < 12120
  · exact checkRangeAll_sound ch2B_meta_chk_201 (by omega) h201
  by_cases h202 : cid < 12180
  · exact checkRangeAll_sound ch2B_meta_chk_202 (by omega) h202
  by_cases h203 : cid < 12240
  · exact checkRangeAll_sound ch2B_meta_chk_203 (by omega) h203
  by_cases h204 : cid < 12300
  · exact checkRangeAll_sound ch2B_meta_chk_204 (by omega) h204
  by_cases h205 : cid < 12360
  · exact checkRangeAll_sound ch2B_meta_chk_205 (by omega) h205
  by_cases h206 : cid < 12420
  · exact checkRangeAll_sound ch2B_meta_chk_206 (by omega) h206
  by_cases h207 : cid < 12480
  · exact checkRangeAll_sound ch2B_meta_chk_207 (by omega) h207
  by_cases h208 : cid < 12540
  · exact checkRangeAll_sound ch2B_meta_chk_208 (by omega) h208
  by_cases h209 : cid < 12600
  · exact checkRangeAll_sound ch2B_meta_chk_209 (by omega) h209
  by_cases h210 : cid < 12660
  · exact checkRangeAll_sound ch2B_meta_chk_210 (by omega) h210
  by_cases h211 : cid < 12720
  · exact checkRangeAll_sound ch2B_meta_chk_211 (by omega) h211
  by_cases h212 : cid < 12780
  · exact checkRangeAll_sound ch2B_meta_chk_212 (by omega) h212
  by_cases h213 : cid < 12840
  · exact checkRangeAll_sound ch2B_meta_chk_213 (by omega) h213
  by_cases h214 : cid < 12900
  · exact checkRangeAll_sound ch2B_meta_chk_214 (by omega) h214
  by_cases h215 : cid < 12960
  · exact checkRangeAll_sound ch2B_meta_chk_215 (by omega) h215
  by_cases h216 : cid < 13020
  · exact checkRangeAll_sound ch2B_meta_chk_216 (by omega) h216
  by_cases h217 : cid < 13080
  · exact checkRangeAll_sound ch2B_meta_chk_217 (by omega) h217
  by_cases h218 : cid < 13140
  · exact checkRangeAll_sound ch2B_meta_chk_218 (by omega) h218
  by_cases h219 : cid < 13200
  · exact checkRangeAll_sound ch2B_meta_chk_219 (by omega) h219
  by_cases h220 : cid < 13260
  · exact checkRangeAll_sound ch2B_meta_chk_220 (by omega) h220
  by_cases h221 : cid < 13320
  · exact checkRangeAll_sound ch2B_meta_chk_221 (by omega) h221
  by_cases h222 : cid < 13380
  · exact checkRangeAll_sound ch2B_meta_chk_222 (by omega) h222
  by_cases h223 : cid < 13440
  · exact checkRangeAll_sound ch2B_meta_chk_223 (by omega) h223
  by_cases h224 : cid < 13500
  · exact checkRangeAll_sound ch2B_meta_chk_224 (by omega) h224
  by_cases h225 : cid < 13560
  · exact checkRangeAll_sound ch2B_meta_chk_225 (by omega) h225
  by_cases h226 : cid < 13620
  · exact checkRangeAll_sound ch2B_meta_chk_226 (by omega) h226
  by_cases h227 : cid < 13680
  · exact checkRangeAll_sound ch2B_meta_chk_227 (by omega) h227
  by_cases h228 : cid < 13740
  · exact checkRangeAll_sound ch2B_meta_chk_228 (by omega) h228
  by_cases h229 : cid < 13800
  · exact checkRangeAll_sound ch2B_meta_chk_229 (by omega) h229
  by_cases h230 : cid < 13860
  · exact checkRangeAll_sound ch2B_meta_chk_230 (by omega) h230
  by_cases h231 : cid < 13920
  · exact checkRangeAll_sound ch2B_meta_chk_231 (by omega) h231
  by_cases h232 : cid < 13980
  · exact checkRangeAll_sound ch2B_meta_chk_232 (by omega) h232
  by_cases h233 : cid < 14040
  · exact checkRangeAll_sound ch2B_meta_chk_233 (by omega) h233
  by_cases h234 : cid < 14100
  · exact checkRangeAll_sound ch2B_meta_chk_234 (by omega) h234
  by_cases h235 : cid < 14160
  · exact checkRangeAll_sound ch2B_meta_chk_235 (by omega) h235
  by_cases h236 : cid < 14220
  · exact checkRangeAll_sound ch2B_meta_chk_236 (by omega) h236
  by_cases h237 : cid < 14280
  · exact checkRangeAll_sound ch2B_meta_chk_237 (by omega) h237
  by_cases h238 : cid < 14340
  · exact checkRangeAll_sound ch2B_meta_chk_238 (by omega) h238
  by_cases h239 : cid < 14400
  · exact checkRangeAll_sound ch2B_meta_chk_239 (by omega) h239
  by_cases h240 : cid < 14460
  · exact checkRangeAll_sound ch2B_meta_chk_240 (by omega) h240
  by_cases h241 : cid < 14520
  · exact checkRangeAll_sound ch2B_meta_chk_241 (by omega) h241
  by_cases h242 : cid < 14580
  · exact checkRangeAll_sound ch2B_meta_chk_242 (by omega) h242
  by_cases h243 : cid < 14640
  · exact checkRangeAll_sound ch2B_meta_chk_243 (by omega) h243
  by_cases h244 : cid < 14700
  · exact checkRangeAll_sound ch2B_meta_chk_244 (by omega) h244
  by_cases h245 : cid < 14760
  · exact checkRangeAll_sound ch2B_meta_chk_245 (by omega) h245
  by_cases h246 : cid < 14820
  · exact checkRangeAll_sound ch2B_meta_chk_246 (by omega) h246
  by_cases h247 : cid < 14880
  · exact checkRangeAll_sound ch2B_meta_chk_247 (by omega) h247
  by_cases h248 : cid < 14940
  · exact checkRangeAll_sound ch2B_meta_chk_248 (by omega) h248
  by_cases h249 : cid < 15000
  · exact checkRangeAll_sound ch2B_meta_chk_249 (by omega) h249
  by_cases h250 : cid < 15060
  · exact checkRangeAll_sound ch2B_meta_chk_250 (by omega) h250
  by_cases h251 : cid < 15120
  · exact checkRangeAll_sound ch2B_meta_chk_251 (by omega) h251
  by_cases h252 : cid < 15180
  · exact checkRangeAll_sound ch2B_meta_chk_252 (by omega) h252
  by_cases h253 : cid < 15240
  · exact checkRangeAll_sound ch2B_meta_chk_253 (by omega) h253
  by_cases h254 : cid < 15300
  · exact checkRangeAll_sound ch2B_meta_chk_254 (by omega) h254
  by_cases h255 : cid < 15360
  · exact checkRangeAll_sound ch2B_meta_chk_255 (by omega) h255
  by_cases h256 : cid < 15420
  · exact checkRangeAll_sound ch2B_meta_chk_256 (by omega) h256
  by_cases h257 : cid < 15480
  · exact checkRangeAll_sound ch2B_meta_chk_257 (by omega) h257
  by_cases h258 : cid < 15540
  · exact checkRangeAll_sound ch2B_meta_chk_258 (by omega) h258
  by_cases h259 : cid < 15600
  · exact checkRangeAll_sound ch2B_meta_chk_259 (by omega) h259
  by_cases h260 : cid < 15660
  · exact checkRangeAll_sound ch2B_meta_chk_260 (by omega) h260
  by_cases h261 : cid < 15720
  · exact checkRangeAll_sound ch2B_meta_chk_261 (by omega) h261
  by_cases h262 : cid < 15780
  · exact checkRangeAll_sound ch2B_meta_chk_262 (by omega) h262
  by_cases h263 : cid < 15840
  · exact checkRangeAll_sound ch2B_meta_chk_263 (by omega) h263
  by_cases h264 : cid < 15900
  · exact checkRangeAll_sound ch2B_meta_chk_264 (by omega) h264
  by_cases h265 : cid < 15960
  · exact checkRangeAll_sound ch2B_meta_chk_265 (by omega) h265
  by_cases h266 : cid < 16020
  · exact checkRangeAll_sound ch2B_meta_chk_266 (by omega) h266
  by_cases h267 : cid < 16080
  · exact checkRangeAll_sound ch2B_meta_chk_267 (by omega) h267
  by_cases h268 : cid < 16140
  · exact checkRangeAll_sound ch2B_meta_chk_268 (by omega) h268
  by_cases h269 : cid < 16200
  · exact checkRangeAll_sound ch2B_meta_chk_269 (by omega) h269
  by_cases h270 : cid < 16260
  · exact checkRangeAll_sound ch2B_meta_chk_270 (by omega) h270
  by_cases h271 : cid < 16320
  · exact checkRangeAll_sound ch2B_meta_chk_271 (by omega) h271
  by_cases h272 : cid < 16380
  · exact checkRangeAll_sound ch2B_meta_chk_272 (by omega) h272
  by_cases h273 : cid < 16440
  · exact checkRangeAll_sound ch2B_meta_chk_273 (by omega) h273
  by_cases h274 : cid < 16500
  · exact checkRangeAll_sound ch2B_meta_chk_274 (by omega) h274
  by_cases h275 : cid < 16560
  · exact checkRangeAll_sound ch2B_meta_chk_275 (by omega) h275
  by_cases h276 : cid < 16620
  · exact checkRangeAll_sound ch2B_meta_chk_276 (by omega) h276
  by_cases h277 : cid < 16680
  · exact checkRangeAll_sound ch2B_meta_chk_277 (by omega) h277
  by_cases h278 : cid < 16740
  · exact checkRangeAll_sound ch2B_meta_chk_278 (by omega) h278
  by_cases h279 : cid < 16800
  · exact checkRangeAll_sound ch2B_meta_chk_279 (by omega) h279
  by_cases h280 : cid < 16860
  · exact checkRangeAll_sound ch2B_meta_chk_280 (by omega) h280
  by_cases h281 : cid < 16920
  · exact checkRangeAll_sound ch2B_meta_chk_281 (by omega) h281
  by_cases h282 : cid < 16980
  · exact checkRangeAll_sound ch2B_meta_chk_282 (by omega) h282
  by_cases h283 : cid < 17040
  · exact checkRangeAll_sound ch2B_meta_chk_283 (by omega) h283
  by_cases h284 : cid < 17100
  · exact checkRangeAll_sound ch2B_meta_chk_284 (by omega) h284
  by_cases h285 : cid < 17160
  · exact checkRangeAll_sound ch2B_meta_chk_285 (by omega) h285
  by_cases h286 : cid < 17220
  · exact checkRangeAll_sound ch2B_meta_chk_286 (by omega) h286
  by_cases h287 : cid < 17280
  · exact checkRangeAll_sound ch2B_meta_chk_287 (by omega) h287
  by_cases h288 : cid < 17340
  · exact checkRangeAll_sound ch2B_meta_chk_288 (by omega) h288
  by_cases h289 : cid < 17400
  · exact checkRangeAll_sound ch2B_meta_chk_289 (by omega) h289
  by_cases h290 : cid < 17460
  · exact checkRangeAll_sound ch2B_meta_chk_290 (by omega) h290
  by_cases h291 : cid < 17520
  · exact checkRangeAll_sound ch2B_meta_chk_291 (by omega) h291
  by_cases h292 : cid < 17580
  · exact checkRangeAll_sound ch2B_meta_chk_292 (by omega) h292
  by_cases h293 : cid < 17640
  · exact checkRangeAll_sound ch2B_meta_chk_293 (by omega) h293
  by_cases h294 : cid < 17700
  · exact checkRangeAll_sound ch2B_meta_chk_294 (by omega) h294
  by_cases h295 : cid < 17760
  · exact checkRangeAll_sound ch2B_meta_chk_295 (by omega) h295
  by_cases h296 : cid < 17820
  · exact checkRangeAll_sound ch2B_meta_chk_296 (by omega) h296
  by_cases h297 : cid < 17880
  · exact checkRangeAll_sound ch2B_meta_chk_297 (by omega) h297
  by_cases h298 : cid < 17940
  · exact checkRangeAll_sound ch2B_meta_chk_298 (by omega) h298
  by_cases h299 : cid < 18000
  · exact checkRangeAll_sound ch2B_meta_chk_299 (by omega) h299
  by_cases h300 : cid < 18060
  · exact checkRangeAll_sound ch2B_meta_chk_300 (by omega) h300
  by_cases h301 : cid < 18120
  · exact checkRangeAll_sound ch2B_meta_chk_301 (by omega) h301
  by_cases h302 : cid < 18180
  · exact checkRangeAll_sound ch2B_meta_chk_302 (by omega) h302
  by_cases h303 : cid < 18240
  · exact checkRangeAll_sound ch2B_meta_chk_303 (by omega) h303
  by_cases h304 : cid < 18300
  · exact checkRangeAll_sound ch2B_meta_chk_304 (by omega) h304
  by_cases h305 : cid < 18360
  · exact checkRangeAll_sound ch2B_meta_chk_305 (by omega) h305
  by_cases h306 : cid < 18420
  · exact checkRangeAll_sound ch2B_meta_chk_306 (by omega) h306
  by_cases h307 : cid < 18480
  · exact checkRangeAll_sound ch2B_meta_chk_307 (by omega) h307
  by_cases h308 : cid < 18540
  · exact checkRangeAll_sound ch2B_meta_chk_308 (by omega) h308
  by_cases h309 : cid < 18600
  · exact checkRangeAll_sound ch2B_meta_chk_309 (by omega) h309
  by_cases h310 : cid < 18660
  · exact checkRangeAll_sound ch2B_meta_chk_310 (by omega) h310
  by_cases h311 : cid < 18720
  · exact checkRangeAll_sound ch2B_meta_chk_311 (by omega) h311
  by_cases h312 : cid < 18780
  · exact checkRangeAll_sound ch2B_meta_chk_312 (by omega) h312
  by_cases h313 : cid < 18840
  · exact checkRangeAll_sound ch2B_meta_chk_313 (by omega) h313
  by_cases h314 : cid < 18900
  · exact checkRangeAll_sound ch2B_meta_chk_314 (by omega) h314
  by_cases h315 : cid < 18960
  · exact checkRangeAll_sound ch2B_meta_chk_315 (by omega) h315
  by_cases h316 : cid < 19020
  · exact checkRangeAll_sound ch2B_meta_chk_316 (by omega) h316
  by_cases h317 : cid < 19080
  · exact checkRangeAll_sound ch2B_meta_chk_317 (by omega) h317
  by_cases h318 : cid < 19140
  · exact checkRangeAll_sound ch2B_meta_chk_318 (by omega) h318
  by_cases h319 : cid < 19200
  · exact checkRangeAll_sound ch2B_meta_chk_319 (by omega) h319
  by_cases h320 : cid < 19260
  · exact checkRangeAll_sound ch2B_meta_chk_320 (by omega) h320
  by_cases h321 : cid < 19320
  · exact checkRangeAll_sound ch2B_meta_chk_321 (by omega) h321
  by_cases h322 : cid < 19380
  · exact checkRangeAll_sound ch2B_meta_chk_322 (by omega) h322
  by_cases h323 : cid < 19440
  · exact checkRangeAll_sound ch2B_meta_chk_323 (by omega) h323
  exact checkRangeAll_sound ch2B_meta_chk_324 (by omega) hc

private lemma ch2B_rawCode_inj {ph1 ph2 lm1 lm2 rm1 rm2 : Nat} {lf1 lf2 p1 p2 : Bool} {s1 s2 : FrozenState}
    (_hph1 : ph1 < 2) (_hph2 : ph2 < 2) (hlm1 : lm1 ≤ 20) (hlm2 : lm2 ≤ 20)
    (hrm1 : rm1 < 20) (hrm2 : rm2 < 20)
    (hc1 : Cap2CntInv s1) (hc2 : Cap2CntInv s2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (heq : ch2B_rawCode ph1 lm1 rm1 lf1 p1 s1 = ch2B_rawCode ph2 lm2 rm2 lf2 p2 s2) :
    ph1 = ph2 ∧ lm1 = lm2 ∧ rm1 = rm2 ∧ lf1 = lf2 ∧ p1 = p2 ∧ s1 = s2 := by
  unfold ch2B_rawCode at heq; dsimp only at heq
  have h1 := colIdx6_lt s1.prevPrev; have h2 := colIdx6_lt s2.prevPrev
  have h3 := colIdx6_lt s1.prev; have h4 := colIdx6_lt s2.prev
  have hcnt1 := cap2CntIdx_lt s1; have hcnt2 := cap2CntIdx_lt s2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  have har1 := s1.atR.isLt; have har2 := s2.atR.isLt
  set blf1 : Nat := if lf1 then 1 else 0; have hblf1 : blf1 < 2 := by dsimp [blf1]; cases lf1 <;> decide
  set blf2 : Nat := if lf2 then 1 else 0; have hblf2 : blf2 < 2 := by dsimp [blf2]; cases lf2 <;> decide
  set bp1 : Nat := if p1 then 1 else 0; have hbp1 : bp1 < 2 := by dsimp [bp1]; cases p1 <;> decide
  set bp2 : Nat := if p2 then 1 else 0; have hbp2 : bp2 < 2 := by dsimp [bp2]; cases p2 <;> decide
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  set bl1 : Nat := if s1.leftBusy then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases s1.leftBusy <;> decide
  set bl2 : Nat := if s2.leftBusy then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases s2.leftBusy <;> decide
  set ba1 : Nat := (min s1.age 2 + 1).toNat; have hba1 : ba1 < 4 := by omega
  set ba2 : Nat := (min s2.age 2 + 1).toNat; have hba2 : ba2 < 4 := by omega
  have hph : ph1 = ph2 := by omega
  have hlm : lm1 = lm2 := by omega
  have hrm : rm1 = rm2 := by omega
  have hblf : blf1 = blf2 := by omega
  have hbp : bp1 = bp2 := by omega
  have hpp_eq := colIdx6_inj (show colIdx6 s1.prevPrev = colIdx6 s2.prevPrev by omega)
  have hp_eq := colIdx6_inj (show colIdx6 s1.prev = colIdx6 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hcnt : cap2CntIdx s1 = cap2CntIdx s2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  obtain ⟨hrc, hrt, hh6⟩ := cap2CntIdx_inj hc1 hc2 hcnt
  have hlf : lf1 = lf2 := by cases lf1 <;> cases lf2 <;> simp_all [blf1, blf2]
  have hp : p1 = p2 := by cases p1 <;> cases p2 <;> simp_all [bp1, bp2]
  have hm : s1.merged = s2.merged := by cases hm1 : s1.merged <;> cases hm2 : s2.merged <;> simp_all [bm1, bm2]
  have hrn : s1.reqNext = s2.reqNext := by cases hr1 : s1.reqNext <;> cases hr2 : s2.reqNext <;> simp_all [br1, br2]
  have hlb : s1.leftBusy = s2.leftBusy := by cases hl1 : s1.leftBusy <;> cases hl2 : s2.leftBusy <;> simp_all [bl1, bl2]
  rcases s1 with ⟨a1',b1',c1',d1',e1',f1',g1',h1',i1',j1',k1'⟩
  rcases s2 with ⟨a2',b2',c2',d2',e2',f2',g2',h2',i2',j2',k2'⟩
  dsimp only at hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  subst hph hlm hrm hlf hp hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma ch2B_decode_pre {lm : Nat} {s : FrozenState}
    (hlt : ch2B_ctrlPre lm s < ch2B_N) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) :
    let cid := ch2B_ctrlPre lm s
    ch2B_phOf.get cid = 0 ∧ min lm 20 = ch2B_lmOf.get cid ∧ ch2B_rmOf.get cid = 0 ∧
    ch2B_lfOf.get cid = false ∧ ch2B_p1xOf.get cid = false ∧
    ch2B_normPreState (min lm 20) s = ch2B_fsOf.get cid := by
  set cid := ch2B_ctrlPre lm s
  have hinv : ch2B_codeOf.get cid = ch2B_preCode lm s := bsearchT16_sound hlt
  have hmeta := ch2B_meta_of_lt hlt
  unfold ch2B_checkNodeMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hph', hlm'⟩, hrm'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, hceq'⟩, _⟩, _⟩ := hmeta
  have hcd_eq : ch2B_rawCode 0 (min lm 20) 0 false false (ch2B_normPreState (min lm 20) s) =
      ch2B_rawCode (ch2B_phOf.get cid) (ch2B_lmOf.get cid) (ch2B_rmOf.get cid) (ch2B_lfOf.get cid) (ch2B_p1xOf.get cid) (ch2B_fsOf.get cid) := by
    rw [Nat.eq_of_beq_eq_true hceq', hinv]; rfl
  have hsn_cnt : Cap2CntInv (ch2B_normPreState (min lm 20) s) := by unfold ch2B_normPreState; split_ifs <;> exact hcnt
  have hsn_ag : -1 ≤ (ch2B_normPreState (min lm 20) s).age ∧ (ch2B_normPreState (min lm 20) s).age ≤ 2 := by
    unfold ch2B_normPreState; split_ifs <;> simp [stripLB, capAge] <;> omega
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ch2B_rawCode_inj (by omega) hph' (Nat.min_le_right _ _) hlm' (by omega) hrm' hsn_cnt (cap2CntInv_of_bool hcntb') hsn_ag ⟨haglo', haghi'⟩ hcd_eq
  exact ⟨e1.symm, e2, e3.symm, e4.symm, e5.symm, e6⟩

private lemma ch2B_decode_post {lm rm : Nat} {lf p1x : Bool} {s : FrozenState}
    (hlt : ch2B_ctrlPost lm rm lf p1x s < ch2B_N) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) :
    let cid := ch2B_ctrlPost lm rm lf p1x s
    ch2B_phOf.get cid = 1 ∧ ch2B_normPostLm lm rm lf = ch2B_lmOf.get cid ∧
    ch2B_normPostRm lm rm lf = ch2B_rmOf.get cid ∧ ch2B_normPostLf lm rm lf = ch2B_lfOf.get cid ∧
    p1x = ch2B_p1xOf.get cid ∧ stripLB s = ch2B_fsOf.get cid := by
  set cid := ch2B_ctrlPost lm rm lf p1x s
  have hinv : ch2B_codeOf.get cid = ch2B_postCode lm rm lf p1x s := bsearchT16_sound hlt
  have hmeta := ch2B_meta_of_lt hlt
  unfold ch2B_checkNodeMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hph', hlm'⟩, hrm'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, hceq'⟩, _⟩, _⟩ := hmeta
  have hcd_eq : ch2B_rawCode 1 (ch2B_normPostLm lm rm lf) (ch2B_normPostRm lm rm lf) (ch2B_normPostLf lm rm lf) p1x (stripLB s) =
      ch2B_rawCode (ch2B_phOf.get cid) (ch2B_lmOf.get cid) (ch2B_rmOf.get cid) (ch2B_lfOf.get cid) (ch2B_p1xOf.get cid) (ch2B_fsOf.get cid) := by
    rw [Nat.eq_of_beq_eq_true hceq', hinv]; rfl
  have hlm_le : ch2B_normPostLm lm rm lf ≤ 20 := by
    unfold ch2B_normPostLm ch2B_postTail; split_ifs with h
    · omega
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at h; omega
  have hrm_lt : ch2B_normPostRm lm rm lf < 20 := by unfold ch2B_normPostRm; split_ifs <;> omega
  have hsn_ag : -1 ≤ (stripLB s).age ∧ (stripLB s).age ≤ 2 := by unfold stripLB; dsimp; omega
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ch2B_rawCode_inj (by omega) hph' hlm_le hlm' hrm_lt hrm' (cap2CntInv_stripLB hcnt) (cap2CntInv_of_bool hcntb') hsn_ag ⟨haglo', haghi'⟩ hcd_eq
  exact ⟨e1.symm, e2, e3, e4, e5, e6⟩

theorem ch2B_init_dom (c1 : V10ColState) (h1 : c1 ≠ .st1L) :
    let cid0 := if c1 = .st3 then ch2B_ctrlPost 0 0 false false (frozenInit c1) else ch2B_ctrlPre 1 (frozenInit c1)
    cid0 < ch2B_N ∧
    poolLeBool DP10.leBool (ch2B_table.poolAt cid0)
      (poolInitRunFromFrontier false false c1.hasL c1.qExt
        (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
  cases c1 with
  | st1L => exact absurd rfl h1
  | st3 =>
    refine ⟨by decide, ?_⟩; rw [ch2B_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st2 =>
    refine ⟨by decide, ?_⟩; rw [ch2B_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1R =>
    refine ⟨by decide, ?_⟩; rw [ch2B_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1X =>
    refine ⟨by decide, ?_⟩; rw [ch2B_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st0 =>
    refine ⟨by decide, ?_⟩; rw [ch2B_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)

theorem ch2B_step_pre_cont {lm : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : ch2B_ctrlPre lm s < ch2B_N) (hlm : 1 ≤ lm) (hc : c ≠ .st3)
    (hcnt : Cap2CntInv s) (ht0 : s.total = 0) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 2 s (lm + 1) c) (ht1' : s'.total ≤ 1) :
    ch2B_ctrlPre (lm + 1) s' < ch2B_N ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
    (ch2B_ctrlPre lm s, ch2B_ctrlPre (lm + 1) s', b.params s c) ∈ ch2B_table.edges := by
  obtain ⟨hph, hlm_eq, _, _, _, hs_eq⟩ := ch2B_decode_pre hlt hcnt hag
  set cid := ch2B_ctrlPre lm s
  have hmeta := ch2B_meta_of_lt hlt
  unfold ch2B_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, hph, ↓reduceIte] at hmeta
  have hcont := hmeta.1.2.2
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  have htot_fs : (ch2B_fsOf.get cid).total = 0 := by
    rw [← hs_eq]; unfold ch2B_normPreState; split_ifs <;> simp [stripLB_total, capAge_total, ht0]
  simp only [htot_fs, ↓reduceIte] at hcont
  by_cases h20 : lm < 20
  · have hl : ch2B_lmOf.get cid = lm := by omega
    have hsn : capAge s = ch2B_fsOf.get cid := by rw [← hs_eq]; unfold ch2B_normPreState; simp [show ¬ 20 ≤ min lm 20 by omega]
    obtain ⟨b', s'', htr_ca, hpar_eq, _, hca_eq⟩ := frozenTransitions_capAge_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + 1) c := by rw [hl, ← hsn]; exact htr_ca
    have h1 := List.all_eq_true.mp hcont c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    have htot'' : s''.total = s'.total := by have := congrArg FrozenState.total hca_eq; simpa [capAge_total] using this
    simp only [htot'', ht1', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : ch2B_ctrlPre (lm + 1) s' = ch2B_ctrlPre (ch2B_lmOf.get cid + 1) s'' := by
      rw [hl]; unfold ch2B_ctrlPre ch2B_preCode ch2B_normPreState
      congr 2; split_ifs
      · rcases s' with ⟨a1,b1,c1,d1,e1,f1,g1,h1',ox1,ag1,ar1⟩
        rcases s'' with ⟨a2,b2,c2,d2,e2,f2,g2,h2',ox2,ag2,ar2⟩
        unfold capAge at hca_eq; injection hca_eq with e1' e2' e3' e4' e5' e6' e7' e8' e9' e10' e11'
        subst e1' e2' e3' e4' e5' e6' e7' e8' e9' e11'; unfold stripLB; simp [e10']
      · exact hca_eq.symm
    refine ⟨by rw [hctrl_eq]; exact h2.1, ⟨hcnt', hage'⟩, ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hsn, hpar_eq] using h2.2)
  · have hl : ch2B_lmOf.get cid = 20 := by omega
    have hsn : stripLB s = ch2B_fsOf.get cid := by rw [← hs_eq]; unfold ch2B_normPreState; simp [show 20 ≤ min lm 20 by omega]
    obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + 1) c := by
      rw [hl, ← hsn]
      rw [frozenTransitions_ge5 2 (stripLB s) (lm + 1) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 2 (stripLB s) 21 (by omega) c]; exact htr_sl
    have h1 := List.all_eq_true.mp hcont c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    have htot'' : s''.total = s'.total := by have := congrArg FrozenState.total hsl_eq; simpa [stripLB_total] using this
    simp only [htot'', ht1', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : ch2B_ctrlPre (lm + 1) s' = ch2B_ctrlPre (ch2B_lmOf.get cid + 1) s'' := by
      rw [hl]; unfold ch2B_ctrlPre ch2B_preCode ch2B_normPreState
      simp only [show min (lm + 1) 20 = 20 by omega, show min (20 + 1) 20 = 20 by decide, show (20 : Nat) ≤ 20 by omega, ↓reduceIte, hsl_eq]
    refine ⟨by rw [hctrl_eq]; exact h2.1, ⟨hcnt', hage'⟩, ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hsn, hpar_eq] using h2.2)

theorem ch2B_step_pre_to_post {lm : Nat} {s s' : FrozenState} {b : FrozenBranch}
    (hlt : ch2B_ctrlPre lm s < ch2B_N) (hlm : 1 ≤ lm)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 2 s (lm + 1) .st3) :
    let lf := decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)
    ch2B_ctrlPost lm 0 lf false s' < ch2B_N ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
    (ch2B_ctrlPre lm s, ch2B_ctrlPost lm 0 lf false s', b.params s .st3) ∈ ch2B_table.edges := by
  obtain ⟨hph, hlm_eq, _, _, _, hs_eq⟩ := ch2B_decode_pre hlt hcnt hag
  set cid := ch2B_ctrlPre lm s
  have hmeta := ch2B_meta_of_lt hlt
  unfold ch2B_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, hph, ↓reduceIte] at hmeta
  have hst3 := hmeta.1.2.1.2
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  by_cases h20 : lm < 20
  · have hl : ch2B_lmOf.get cid = lm := by omega
    have hsn : capAge s = ch2B_fsOf.get cid := by rw [← hs_eq]; unfold ch2B_normPreState; simp [show ¬ 20 ≤ min lm 20 by omega]
    obtain ⟨b', s'', htr_ca, hpar_eq, _, hca_eq⟩ := frozenTransitions_capAge_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + 1) .st3 := by rw [hl, ← hsn]; exact htr_ca
    have h2 := List.all_eq_true.mp hst3 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hsl_eq : stripLB s'' = stripLB s' := by
      rcases s' with ⟨a1,b1,c1,d1,e1,f1,g1,h1',ox1,ag1,ar1⟩
      rcases s'' with ⟨a2,b2,c2,d2,e2,f2,g2,h2',ox2,ag2,ar2⟩
      unfold capAge at hca_eq; injection hca_eq with e1' e2' e3' e4' e5' e6' e7' e8' e9' e10' e11'
      subst e1' e2' e3' e4' e5' e6' e7' e8' e9' e11'; unfold stripLB; simp [e10']
    have hctrl_eq : ch2B_ctrlPost lm 0 (decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)) false s' =
        ch2B_ctrlPost (ch2B_lmOf.get cid) 0 (decide (2 ≤ ch2B_lmOf.get cid) && !(ch2B_fsOf.get cid).leftBusy && decide ((ch2B_fsOf.get cid).inOneX.val ≠ 1)) false s'' := by
      rw [hl, ← hsn]; unfold ch2B_ctrlPost ch2B_postCode; simp only [capAge, hsl_eq]; rfl
    refine ⟨by rw [hctrl_eq]; exact h2.1, ⟨hcnt', hage'⟩, ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hsn, hpar_eq] using h2.2)
  · have hl : ch2B_lmOf.get cid = 20 := by omega
    have hsn : stripLB s = ch2B_fsOf.get cid := by rw [← hs_eq]; unfold ch2B_normPreState; simp [show 20 ≤ min lm 20 by omega]
    obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + 1) .st3 := by
      rw [hl, ← hsn]
      rw [frozenTransitions_ge5 2 (stripLB s) (lm + 1) (by omega) .st3] at htr_sl
      rw [frozenTransitions_ge5 2 (stripLB s) 21 (by omega) .st3]; exact htr_sl
    have h2 := List.all_eq_true.mp hst3 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : ch2B_ctrlPost lm 0 (decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)) false s' =
        ch2B_ctrlPost (ch2B_lmOf.get cid) 0 (decide (2 ≤ ch2B_lmOf.get cid) && !(ch2B_fsOf.get cid).leftBusy && decide ((ch2B_fsOf.get cid).inOneX.val ≠ 1)) false s'' := by
      rw [hl]; unfold ch2B_ctrlPost ch2B_postCode ch2B_normPostLm ch2B_normPostRm ch2B_normPostLf ch2B_postTail
      simp only [show 20 ≤ lm by omega, show (20 : Nat) ≤ 20 by omega, decide_true, Bool.true_or, true_or, ↓reduceIte, hsl_eq]
    refine ⟨by rw [hctrl_eq]; exact h2.1, ⟨hcnt', hage'⟩, ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hsn, hpar_eq] using h2.2)

private lemma frozenBranches_budget_two_set60 {ss : FrozenState} {kk : Nat} {cc : V10ColState} {bb : FrozenBranch}
    (hb : bb ∈ frozenBranches ss kk cc) (hbd : bb.budget = .two) : bb.set60 = false := by
  unfold frozenBranches at hb
  by_cases hc0 : cc = .st0
  · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb; subst hb; cases hbd
  · simp only [hc0, ↓reduceIte] at hb
    by_cases hc3 : cc = .st3
    · simp only [hc3, ↓reduceIte] at hb
      split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      · rcases hb with rfl | rfl <;> cases hbd
      · subst hb; cases hbd
    · simp only [hc3, ↓reduceIte] at hb
      by_cases hp3 : ss.prev = .st3
      · simp only [hp3, ↓reduceIte] at hb
        split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        · rcases hb with rfl | rfl <;> cases hbd
        · subst hb; cases hbd
      · simp only [hp3, ↓reduceIte] at hb
        by_cases h22 : ss.prev = .st2 ∧ cc = .st2
        · simp only [h22, and_self, ↓reduceIte] at hb
          by_cases he : (frozenEntry ss kk .st2).add = 0
          · simp only [he, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | (rfl | rfl)
            · rfl
            · cases hbd
            · cases hbd
          · simp only [he, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
            subst hb; rfl
        · simp only [h22, ↓reduceIte] at hb
          by_cases h1r2 : ss.prev = .st1R ∧ cc = .st2
          · simp only [h1r2, and_self, ↓reduceIte] at hb
            by_cases hpp2 : ss.prevPrev = .st2
            · simp only [hpp2, ↓reduceIte] at hb
              by_cases he : (frozenEntry ss kk .st2).add = 0
              · simp only [he, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · rfl
                · cases hbd
              · simp only [he, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
                subst hb; rfl
            · simp only [hpp2, ↓reduceIte, List.mem_singleton] at hb; subst hb; cases hbd
          · simp only [h1r2, ↓reduceIte] at hb
            by_cases h21l : ss.prev = .st2 ∧ cc = .st1L
            · simp only [h21l, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · rfl
              · cases hbd
            · simp only [h21l, ↓reduceIte] at hb
              by_cases h1r1l : ss.prev = .st1R ∧ cc = .st1L
              · simp only [h1r1l, and_self, ↓reduceIte, List.mem_singleton] at hb; subst hb; cases hbd
              · simp only [h1r1l, ↓reduceIte, List.mem_singleton] at hb; subst hb; cases hbd

private lemma ch2B_normPost_step (lm rm : Nat) (lf : Bool) :
    ch2B_normPostLm lm (rm + 1) lf = ch2B_normPostLm (ch2B_normPostLm lm rm lf) (ch2B_normPostRm lm rm lf + 1) (ch2B_normPostLf lm rm lf) ∧
    ch2B_normPostRm lm (rm + 1) lf = ch2B_normPostRm (ch2B_normPostLm lm rm lf) (ch2B_normPostRm lm rm lf + 1) (ch2B_normPostLf lm rm lf) ∧
    ch2B_normPostLf lm (rm + 1) lf = ch2B_normPostLf (ch2B_normPostLm lm rm lf) (ch2B_normPostRm lm rm lf + 1) (ch2B_normPostLf lm rm lf) := by
  by_cases ht : ch2B_postTail lm rm lf = true
  · have ht1 : ch2B_postTail lm (rm + 1) lf = true := by
      unfold ch2B_postTail at ht ⊢; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
      rcases ht with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (by omega)
    have hlm : ch2B_normPostLm lm rm lf = 20 := by unfold ch2B_normPostLm; simp [ht]
    have hlf : ch2B_normPostLf lm rm lf = false := by unfold ch2B_normPostLf; simp [ht]
    have hrm : ch2B_normPostRm lm rm lf = min rm 3 := by
      unfold ch2B_postTail at ht; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
      unfold ch2B_normPostRm; split_ifs with h1 h2
      · rfl
      · omega
      · exfalso; rcases ht with (h | ⟨h3, h4⟩) | h
        · exact h1 (Or.inl h)
        · exact h1 (Or.inr (by simp [h3, h4]))
        · exact h2 h
    have hrm1 : ch2B_normPostRm lm (rm + 1) lf = min (rm + 1) 3 := by
      unfold ch2B_postTail at ht1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht1
      unfold ch2B_normPostRm; split_ifs with h1 h2
      · rfl
      · omega
      · exfalso; rcases ht1 with (h | ⟨h3, h4⟩) | h
        · exact h1 (Or.inl h)
        · exact h1 (Or.inr (by simp [h3, h4]))
        · exact h2 h
    rw [hlm, hlf, hrm]
    have ht_rhs : ch2B_postTail 20 (min rm 3 + 1) false = true := by unfold ch2B_postTail; simp
    refine ⟨by unfold ch2B_normPostLm; simp [ht1, ht_rhs], ?_, by unfold ch2B_normPostLf; simp [ht1, ht_rhs]⟩
    rw [hrm1]; unfold ch2B_normPostRm; simp only [le_refl, true_or, ↓reduceIte]; omega
  · have hlm : ch2B_normPostLm lm rm lf = lm := by unfold ch2B_normPostLm; simp [ht]
    have hlf : ch2B_normPostLf lm rm lf = lf := by unfold ch2B_normPostLf; simp [ht]
    have hrm : ch2B_normPostRm lm rm lf = rm := by
      unfold ch2B_postTail at ht; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at ht
      unfold ch2B_normPostRm; split_ifs with h1 h2
      · exfalso; rcases h1 with h1 | h1
        · exact ht.1.1 h1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact ht.1.2 h1
      · exact absurd h2 ht.2
      · rfl
    rw [hlm, hlf, hrm]; exact ⟨rfl, rfl, rfl⟩

theorem ch2B_step_post {lm rm : Nat} {lf p1x : Bool} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : ch2B_ctrlPost lm rm lf p1x s < ch2B_N)
    (hc : rm ≠ 0 → c ≠ .st3) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 2 s (lm + rm + 2) c)
    (hallow : ch2B_postAllowed rm p1x s c b = true) :
    let np1x := ch2B_nextP1x rm p1x s c
    ch2B_ctrlPost lm (rm + 1) lf np1x s' < ch2B_N ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
    (ch2B_ctrlPost lm rm lf p1x s, ch2B_ctrlPost lm (rm + 1) lf np1x s', b.params s c) ∈ ch2B_table.edges := by
  obtain ⟨hph, hlm_eq, hrm_eq, hlf_eq, hp1x_eq, hs_eq⟩ := ch2B_decode_post hlt hcnt hag
  set cid := ch2B_ctrlPost lm rm lf p1x s
  have hmeta := ch2B_meta_of_lt hlt
  unfold ch2B_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, hph, ↓reduceIte] at hmeta
  have hsteps := hmeta.2.1
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  obtain ⟨b', s'', htr_sl, hpar_eq, hbud_eq, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_fsOf.get cid) (ch2B_lmOf.get cid + ch2B_rmOf.get cid + 2) c := by
    rw [← hs_eq, ← hlm_eq, ← hrm_eq]
    by_cases htail : ch2B_postTail lm rm lf = true
    · have hge5 : 5 ≤ lm + rm + 2 := by
        unfold ch2B_postTail at htail; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htail
        rcases htail with (h | h) | h <;> omega
      have hge5' : 5 ≤ ch2B_normPostLm lm rm lf + ch2B_normPostRm lm rm lf + 2 := by
        unfold ch2B_normPostLm; simp [htail]; omega
      rw [frozenTransitions_ge5 2 (stripLB s) (lm + rm + 2) hge5 c] at htr_sl
      rw [frozenTransitions_ge5 2 (stripLB s) _ hge5' c]; exact htr_sl
    · have hlm_n : ch2B_normPostLm lm rm lf = lm := by unfold ch2B_normPostLm; simp [htail]
      have hrm_n : ch2B_normPostRm lm rm lf = rm := by
        unfold ch2B_postTail at htail; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at htail
        unfold ch2B_normPostRm; split_ifs with h1 h2
        · exfalso; rcases h1 with h1 | h1
          · exact htail.1.1 h1
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact htail.1.2 h1
        · exact absurd h2 htail.2
        · rfl
      rw [hlm_n, hrm_n]; exact htr_sl
  have hcmem : c ∈ (if ch2B_rmOf.get cid = 0 then allCols6 else allCols5) := by
    split_ifs with hr0
    · exact mem_allCols6 c
    · have hrnz : rm ≠ 0 := by intro h0; subst h0; rw [← hrm_eq] at hr0; unfold ch2B_normPostRm at hr0; simp at hr0
      exact mem_allCols5 (hc hrnz)
  have h1 := List.all_eq_true.mp hsteps c hcmem
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  have hallow' : ch2B_postAllowed (ch2B_rmOf.get cid) (ch2B_p1xOf.get cid) (ch2B_fsOf.get cid) c b' = true := by
    rw [← hrm_eq, ← hp1x_eq, ← hs_eq]
    have hrm_le : ch2B_normPostRm lm rm lf ≤ rm := by unfold ch2B_normPostRm; split_ifs <;> omega
    have hrm_ge2 : 2 ≤ ch2B_normPostRm lm rm lf → 2 ≤ rm := fun h => by omega
    have hrm_ge3 : 3 ≤ ch2B_normPostRm lm rm lf → 3 ≤ rm := fun h => by omega
    have huS_eq : b'.uS = b.uS := by
      have := congrArg RunColParams.uS hpar_eq; exact this
    have hbud2_s60 : b.budget = .two → b.set60 = false ∧ b'.set60 = false := by
      intro hbud2
      have h_no : ∀ {ss : FrozenState} {kk : Nat} {bb : FrozenBranch} {ss' : FrozenState},
          (bb, ss') ∈ frozenTransitions 2 ss kk c → bb.budget = .two → bb.set60 = false := by
        intro ss kk bb ss' hm hbd
        unfold frozenTransitions at hm; split_ifs at hm
        · simp only [List.mem_map, List.mem_filter] at hm
          obtain ⟨b1, ⟨hb1, _⟩, hp1⟩ := hm; have := (Prod.mk.inj hp1).1; subst this
          exact frozenBranches_budget_two_set60 hb1 hbd
        · simp at hm
      exact ⟨h_no htr hbud2, h_no htr_sl (by rw [hbud_eq]; exact hbud2)⟩
    unfold ch2B_postAllowed at hallow ⊢
    split_ifs with hlt2
    · rfl
    · have hge2 : ¬ rm < 2 := by omega
      simp only [hge2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hallow
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, stripLB, hbud_eq, huS_eq]
      refine ⟨⟨⟨⟨hallow.1.1.1.1, hallow.1.1.1.2⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases h3 : 3 ≤ ch2B_normPostRm lm rm lf
        · have := hallow.1.1.2; simp only [hrm_ge3 h3, h3, decide_true, Bool.true_and] at this ⊢; exact this
        · simp [h3]
      · cases hbud : b.budget with
        | two => have h0 := hbud2_s60 hbud; have := hallow.1.2; simp only [hbud, h0.1, h0.2, decide_true, Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false] at this ⊢
        | absent => have := hallow.1.2; simp only [hbud, reduceCtorEq, decide_false, Bool.false_and, Bool.not_false, Bool.and_true] at this ⊢; exact this
        | three => have := hallow.1.2; simp only [hbud, reduceCtorEq, decide_false, Bool.false_and, Bool.not_false, Bool.and_true] at this ⊢; exact this
      · by_cases h3 : 3 ≤ ch2B_normPostRm lm rm lf
        · have := hallow.2; simp only [hrm_ge3 h3, h3, decide_true, Bool.true_and] at this ⊢; exact this
        · simp [h3]
  simp only [hallow', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  have hnp1x : ch2B_nextP1x rm p1x s c = ch2B_nextP1x (ch2B_rmOf.get cid) (ch2B_p1xOf.get cid) (ch2B_fsOf.get cid) c := by
    rw [← hrm_eq, ← hp1x_eq, ← hs_eq]; unfold ch2B_nextP1x
    have hiff : (ch2B_normPostRm lm rm lf ≤ 1) ↔ (rm ≤ 1) := by unfold ch2B_normPostRm; split_ifs <;> omega
    simp only [hiff, stripLB]; rfl
  have hctrl_eq : ch2B_ctrlPost lm (rm + 1) lf (ch2B_nextP1x rm p1x s c) s' =
      ch2B_ctrlPost (ch2B_lmOf.get cid) (ch2B_rmOf.get cid + 1) (ch2B_lfOf.get cid) (ch2B_nextP1x (ch2B_rmOf.get cid) (ch2B_p1xOf.get cid) (ch2B_fsOf.get cid) c) s'' := by
    rw [← hnp1x, ← hlm_eq, ← hrm_eq, ← hlf_eq]
    unfold ch2B_ctrlPost ch2B_postCode
    obtain ⟨h1', h2', h3'⟩ := ch2B_normPost_step lm rm lf
    rw [h1', h2', h3', hsl_eq]
  refine ⟨by rw [hctrl_eq]; exact h2.1, ⟨hcnt', hage'⟩, ?_⟩
  rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hs_eq, hpar_eq] using h2.2)

/-- 1-witness `ra = 0` closure for `SingleIntervalRefuted.ch2B` (all missing `(lf, rf, Lm, Rm)` + infinite tail). -/
theorem ch2B_close {lm rm : Nat} {lf rf p1x : Bool} {s : FrozenState}
    (hlt : ch2B_ctrlPost lm rm lf p1x s < ch2B_N) (hne0 : ¬ (lm = 0 ∧ rm = 0))
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (hrf : rf = (decide (2 ≤ rm) && decide (s.prev = .st2)))
    (hmiss : ch2BCanon lf rf lm rm = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (ch2B_table.poolAt (ch2B_ctrlPost lm rm lf p1x s)))) true 0 = true := by
  obtain ⟨hph, hlm_eq, hrm_eq, hlf_eq, _, hs_eq⟩ := ch2B_decode_post hlt hcnt hag
  set cid := ch2B_ctrlPost lm rm lf p1x s
  have hmeta := ch2B_meta_of_lt hlt
  unfold ch2B_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, hph, ↓reduceIte] at hmeta
  have hcl := hmeta.2.2
  have hcond : ¬ (ch2B_lmOf.get cid = 0 ∧ ch2B_rmOf.get cid = 0) ∧
      (ch2B_lmOf.get cid = 20 ∨ ch2BCanon (ch2B_lfOf.get cid) (decide (2 ≤ ch2B_rmOf.get cid) && decide ((ch2B_fsOf.get cid).prev = .st2)) (ch2B_lmOf.get cid) (ch2B_rmOf.get cid) = none) := by
    rw [← hlm_eq, ← hrm_eq, ← hlf_eq, ← hs_eq]
    by_cases htail : ch2B_postTail lm rm lf = true
    · have hl20 : ch2B_normPostLm lm rm lf = 20 := by unfold ch2B_normPostLm; simp [htail]
      exact ⟨by omega, Or.inl hl20⟩
    · have hl : ch2B_normPostLm lm rm lf = lm := by unfold ch2B_normPostLm; simp [htail]
      have hr : ch2B_normPostRm lm rm lf = rm := by
        unfold ch2B_postTail at htail; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at htail
        unfold ch2B_normPostRm; split_ifs with h1 h2
        · exfalso; rcases h1 with h1 | h1
          · exact htail.1.1 h1
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact htail.1.2 h1
        · exact absurd h2 htail.2
        · rfl
      have hlf : ch2B_normPostLf lm rm lf = lf := by unfold ch2B_normPostLf; simp [htail]
      rw [hl, hr, hlf]; refine ⟨hne0, Or.inr ?_⟩
      simpa [stripLB, hrf] using hmiss
  split_ifs at hcl
  rw [ch2B_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (ch2B_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (ch2B_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (ch2B_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (ch2B_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (ch2B_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

#print axioms ch2B_closedOK
#print axioms ch2B_init_dom
#print axioms ch2B_step_pre_cont
#print axioms ch2B_step_pre_to_post
#print axioms ch2B_step_post
#print axioms ch2B_close

end Erdos1066.Lower19_72.CertRuleTails
