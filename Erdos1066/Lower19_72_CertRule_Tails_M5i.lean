module

public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk2
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk3
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk4
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk5
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk6
public import Erdos1066.Lower19_72_CertRule_Tails_M5i_Chk7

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

theorem m5iR_closedOK : m5iR_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 241
  · exact checkAdjChunk_sound m5iR_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 331
  · exact checkAdjChunk_sound m5iR_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 403
  · exact checkAdjChunk_sound m5iR_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 466
  · exact checkAdjChunk_sound m5iR_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 659
  · exact checkAdjChunk_sound m5iR_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 785
  · exact checkAdjChunk_sound m5iR_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 875
  · exact checkAdjChunk_sound m5iR_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 948
  · exact checkAdjChunk_sound m5iR_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 1125
  · exact checkAdjChunk_sound m5iR_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 1198
  · exact checkAdjChunk_sound m5iR_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 1249
  · exact checkAdjChunk_sound m5iR_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 1296
  · exact checkAdjChunk_sound m5iR_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 1341
  · exact checkAdjChunk_sound m5iR_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 1393
  · exact checkAdjChunk_sound m5iR_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 1442
  · exact checkAdjChunk_sound m5iR_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 1647
  · exact checkAdjChunk_sound m5iR_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 1727
  · exact checkAdjChunk_sound m5iR_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 1794
  · exact checkAdjChunk_sound m5iR_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 1853
  · exact checkAdjChunk_sound m5iR_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 1911
  · exact checkAdjChunk_sound m5iR_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 2105
  · exact checkAdjChunk_sound m5iR_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 2199
  · exact checkAdjChunk_sound m5iR_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 2257
  · exact checkAdjChunk_sound m5iR_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 2314
  · exact checkAdjChunk_sound m5iR_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 2365
  · exact checkAdjChunk_sound m5iR_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 2419
  · exact checkAdjChunk_sound m5iR_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 2633
  · exact checkAdjChunk_sound m5iR_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 2705
  · exact checkAdjChunk_sound m5iR_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 2764
  · exact checkAdjChunk_sound m5iR_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 2817
  · exact checkAdjChunk_sound m5iR_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 2865
  · exact checkAdjChunk_sound m5iR_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 2918
  · exact checkAdjChunk_sound m5iR_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 3142
  · exact checkAdjChunk_sound m5iR_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 3202
  · exact checkAdjChunk_sound m5iR_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 3251
  · exact checkAdjChunk_sound m5iR_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 3295
  · exact checkAdjChunk_sound m5iR_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 3347
  · exact checkAdjChunk_sound m5iR_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 3394
  · exact checkAdjChunk_sound m5iR_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 3608
  · exact checkAdjChunk_sound m5iR_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 3677
  · exact checkAdjChunk_sound m5iR_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 3728
  · exact checkAdjChunk_sound m5iR_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 3770
  · exact checkAdjChunk_sound m5iR_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 3814
  · exact checkAdjChunk_sound m5iR_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 3864
  · exact checkAdjChunk_sound m5iR_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 4008
  · exact checkAdjChunk_sound m5iR_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 4118
  · exact checkAdjChunk_sound m5iR_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 4171
  · exact checkAdjChunk_sound m5iR_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 4215
  · exact checkAdjChunk_sound m5iR_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 4257
  · exact checkAdjChunk_sound m5iR_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 4304
  · exact checkAdjChunk_sound m5iR_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 4362
  · exact checkAdjChunk_sound m5iR_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 4493
  · exact checkAdjChunk_sound m5iR_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 4561
  · exact checkAdjChunk_sound m5iR_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 4607
  · exact checkAdjChunk_sound m5iR_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 4645
  · exact checkAdjChunk_sound m5iR_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 4681
  · exact checkAdjChunk_sound m5iR_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 4715
  · exact checkAdjChunk_sound m5iR_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 4765
  · exact checkAdjChunk_sound m5iR_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 4808
  · exact checkAdjChunk_sound m5iR_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 4851
  · exact checkAdjChunk_sound m5iR_chk_59 c1 (by omega) h59 hc1
  by_cases h60 : c1 < 5011
  · exact checkAdjChunk_sound m5iR_chk_60 c1 (by omega) h60 hc1
  by_cases h61 : c1 < 5090
  · exact checkAdjChunk_sound m5iR_chk_61 c1 (by omega) h61 hc1
  by_cases h62 : c1 < 5136
  · exact checkAdjChunk_sound m5iR_chk_62 c1 (by omega) h62 hc1
  by_cases h63 : c1 < 5187
  · exact checkAdjChunk_sound m5iR_chk_63 c1 (by omega) h63 hc1
  by_cases h64 : c1 < 5231
  · exact checkAdjChunk_sound m5iR_chk_64 c1 (by omega) h64 hc1
  by_cases h65 : c1 < 5277
  · exact checkAdjChunk_sound m5iR_chk_65 c1 (by omega) h65 hc1
  by_cases h66 : c1 < 5334
  · exact checkAdjChunk_sound m5iR_chk_66 c1 (by omega) h66 hc1
  by_cases h67 : c1 < 5470
  · exact checkAdjChunk_sound m5iR_chk_67 c1 (by omega) h67 hc1
  by_cases h68 : c1 < 5554
  · exact checkAdjChunk_sound m5iR_chk_68 c1 (by omega) h68 hc1
  by_cases h69 : c1 < 5614
  · exact checkAdjChunk_sound m5iR_chk_69 c1 (by omega) h69 hc1
  by_cases h70 : c1 < 5665
  · exact checkAdjChunk_sound m5iR_chk_70 c1 (by omega) h70 hc1
  by_cases h71 : c1 < 5718
  · exact checkAdjChunk_sound m5iR_chk_71 c1 (by omega) h71 hc1
  by_cases h72 : c1 < 5767
  · exact checkAdjChunk_sound m5iR_chk_72 c1 (by omega) h72 hc1
  by_cases h73 : c1 < 5823
  · exact checkAdjChunk_sound m5iR_chk_73 c1 (by omega) h73 hc1
  by_cases h74 : c1 < 5982
  · exact checkAdjChunk_sound m5iR_chk_74 c1 (by omega) h74 hc1
  by_cases h75 : c1 < 6069
  · exact checkAdjChunk_sound m5iR_chk_75 c1 (by omega) h75 hc1
  by_cases h76 : c1 < 6131
  · exact checkAdjChunk_sound m5iR_chk_76 c1 (by omega) h76 hc1
  by_cases h77 : c1 < 6184
  · exact checkAdjChunk_sound m5iR_chk_77 c1 (by omega) h77 hc1
  by_cases h78 : c1 < 6226
  · exact checkAdjChunk_sound m5iR_chk_78 c1 (by omega) h78 hc1
  by_cases h79 : c1 < 6274
  · exact checkAdjChunk_sound m5iR_chk_79 c1 (by omega) h79 hc1
  by_cases h80 : c1 < 6323
  · exact checkAdjChunk_sound m5iR_chk_80 c1 (by omega) h80 hc1
  by_cases h81 : c1 < 6497
  · exact checkAdjChunk_sound m5iR_chk_81 c1 (by omega) h81 hc1
  by_cases h82 : c1 < 6567
  · exact checkAdjChunk_sound m5iR_chk_82 c1 (by omega) h82 hc1
  by_cases h83 : c1 < 6630
  · exact checkAdjChunk_sound m5iR_chk_83 c1 (by omega) h83 hc1
  by_cases h84 : c1 < 6691
  · exact checkAdjChunk_sound m5iR_chk_84 c1 (by omega) h84 hc1
  by_cases h85 : c1 < 6742
  · exact checkAdjChunk_sound m5iR_chk_85 c1 (by omega) h85 hc1
  by_cases h86 : c1 < 6797
  · exact checkAdjChunk_sound m5iR_chk_86 c1 (by omega) h86 hc1
  by_cases h87 : c1 < 6948
  · exact checkAdjChunk_sound m5iR_chk_87 c1 (by omega) h87 hc1
  by_cases h88 : c1 < 7022
  · exact checkAdjChunk_sound m5iR_chk_88 c1 (by omega) h88 hc1
  by_cases h89 : c1 < 7078
  · exact checkAdjChunk_sound m5iR_chk_89 c1 (by omega) h89 hc1
  by_cases h90 : c1 < 7137
  · exact checkAdjChunk_sound m5iR_chk_90 c1 (by omega) h90 hc1
  by_cases h91 : c1 < 7181
  · exact checkAdjChunk_sound m5iR_chk_91 c1 (by omega) h91 hc1
  by_cases h92 : c1 < 7242
  · exact checkAdjChunk_sound m5iR_chk_92 c1 (by omega) h92 hc1
  by_cases h93 : c1 < 7290
  · exact checkAdjChunk_sound m5iR_chk_93 c1 (by omega) h93 hc1
  by_cases h94 : c1 < 7414
  · exact checkAdjChunk_sound m5iR_chk_94 c1 (by omega) h94 hc1
  by_cases h95 : c1 < 7483
  · exact checkAdjChunk_sound m5iR_chk_95 c1 (by omega) h95 hc1
  by_cases h96 : c1 < 7541
  · exact checkAdjChunk_sound m5iR_chk_96 c1 (by omega) h96 hc1
  by_cases h97 : c1 < 7596
  · exact checkAdjChunk_sound m5iR_chk_97 c1 (by omega) h97 hc1
  by_cases h98 : c1 < 7645
  · exact checkAdjChunk_sound m5iR_chk_98 c1 (by omega) h98 hc1
  by_cases h99 : c1 < 7692
  · exact checkAdjChunk_sound m5iR_chk_99 c1 (by omega) h99 hc1
  by_cases h100 : c1 < 7750
  · exact checkAdjChunk_sound m5iR_chk_100 c1 (by omega) h100 hc1
  by_cases h101 : c1 < 7823
  · exact checkAdjChunk_sound m5iR_chk_101 c1 (by omega) h101 hc1
  by_cases h102 : c1 < 7932
  · exact checkAdjChunk_sound m5iR_chk_102 c1 (by omega) h102 hc1
  by_cases h103 : c1 < 7985
  · exact checkAdjChunk_sound m5iR_chk_103 c1 (by omega) h103 hc1
  by_cases h104 : c1 < 8026
  · exact checkAdjChunk_sound m5iR_chk_104 c1 (by omega) h104 hc1
  by_cases h105 : c1 < 8060
  · exact checkAdjChunk_sound m5iR_chk_105 c1 (by omega) h105 hc1
  by_cases h106 : c1 < 8098
  · exact checkAdjChunk_sound m5iR_chk_106 c1 (by omega) h106 hc1
  by_cases h107 : c1 < 8137
  · exact checkAdjChunk_sound m5iR_chk_107 c1 (by omega) h107 hc1
  by_cases h108 : c1 < 8176
  · exact checkAdjChunk_sound m5iR_chk_108 c1 (by omega) h108 hc1
  by_cases h109 : c1 < 8216
  · exact checkAdjChunk_sound m5iR_chk_109 c1 (by omega) h109 hc1
  by_cases h110 : c1 < 8248
  · exact checkAdjChunk_sound m5iR_chk_110 c1 (by omega) h110 hc1
  by_cases h111 : c1 < 8289
  · exact checkAdjChunk_sound m5iR_chk_111 c1 (by omega) h111 hc1
  by_cases h112 : c1 < 8409
  · exact checkAdjChunk_sound m5iR_chk_112 c1 (by omega) h112 hc1
  by_cases h113 : c1 < 8472
  · exact checkAdjChunk_sound m5iR_chk_113 c1 (by omega) h113 hc1
  by_cases h114 : c1 < 8526
  · exact checkAdjChunk_sound m5iR_chk_114 c1 (by omega) h114 hc1
  by_cases h115 : c1 < 8577
  · exact checkAdjChunk_sound m5iR_chk_115 c1 (by omega) h115 hc1
  by_cases h116 : c1 < 8624
  · exact checkAdjChunk_sound m5iR_chk_116 c1 (by omega) h116 hc1
  by_cases h117 : c1 < 8679
  · exact checkAdjChunk_sound m5iR_chk_117 c1 (by omega) h117 hc1
  by_cases h118 : c1 < 8731
  · exact checkAdjChunk_sound m5iR_chk_118 c1 (by omega) h118 hc1
  by_cases h119 : c1 < 8795
  · exact checkAdjChunk_sound m5iR_chk_119 c1 (by omega) h119 hc1
  by_cases h120 : c1 < 8891
  · exact checkAdjChunk_sound m5iR_chk_120 c1 (by omega) h120 hc1
  by_cases h121 : c1 < 8946
  · exact checkAdjChunk_sound m5iR_chk_121 c1 (by omega) h121 hc1
  by_cases h122 : c1 < 8999
  · exact checkAdjChunk_sound m5iR_chk_122 c1 (by omega) h122 hc1
  by_cases h123 : c1 < 9043
  · exact checkAdjChunk_sound m5iR_chk_123 c1 (by omega) h123 hc1
  by_cases h124 : c1 < 9086
  · exact checkAdjChunk_sound m5iR_chk_124 c1 (by omega) h124 hc1
  by_cases h125 : c1 < 9136
  · exact checkAdjChunk_sound m5iR_chk_125 c1 (by omega) h125 hc1
  by_cases h126 : c1 < 9190
  · exact checkAdjChunk_sound m5iR_chk_126 c1 (by omega) h126 hc1
  by_cases h127 : c1 < 9237
  · exact checkAdjChunk_sound m5iR_chk_127 c1 (by omega) h127 hc1
  by_cases h128 : c1 < 9312
  · exact checkAdjChunk_sound m5iR_chk_128 c1 (by omega) h128 hc1
  by_cases h129 : c1 < 9390
  · exact checkAdjChunk_sound m5iR_chk_129 c1 (by omega) h129 hc1
  by_cases h130 : c1 < 9440
  · exact checkAdjChunk_sound m5iR_chk_130 c1 (by omega) h130 hc1
  by_cases h131 : c1 < 9477
  · exact checkAdjChunk_sound m5iR_chk_131 c1 (by omega) h131 hc1
  by_cases h132 : c1 < 9515
  · exact checkAdjChunk_sound m5iR_chk_132 c1 (by omega) h132 hc1
  by_cases h133 : c1 < 9553
  · exact checkAdjChunk_sound m5iR_chk_133 c1 (by omega) h133 hc1
  by_cases h134 : c1 < 9593
  · exact checkAdjChunk_sound m5iR_chk_134 c1 (by omega) h134 hc1
  by_cases h135 : c1 < 9626
  · exact checkAdjChunk_sound m5iR_chk_135 c1 (by omega) h135 hc1
  by_cases h136 : c1 < 9666
  · exact checkAdjChunk_sound m5iR_chk_136 c1 (by omega) h136 hc1
  by_cases h137 : c1 < 9704
  · exact checkAdjChunk_sound m5iR_chk_137 c1 (by omega) h137 hc1
  by_cases h138 : c1 < 9740
  · exact checkAdjChunk_sound m5iR_chk_138 c1 (by omega) h138 hc1
  by_cases h139 : c1 < 9883
  · exact checkAdjChunk_sound m5iR_chk_139 c1 (by omega) h139 hc1
  by_cases h140 : c1 < 9954
  · exact checkAdjChunk_sound m5iR_chk_140 c1 (by omega) h140 hc1
  by_cases h141 : c1 < 10008
  · exact checkAdjChunk_sound m5iR_chk_141 c1 (by omega) h141 hc1
  by_cases h142 : c1 < 10067
  · exact checkAdjChunk_sound m5iR_chk_142 c1 (by omega) h142 hc1
  by_cases h143 : c1 < 10128
  · exact checkAdjChunk_sound m5iR_chk_143 c1 (by omega) h143 hc1
  by_cases h144 : c1 < 10190
  · exact checkAdjChunk_sound m5iR_chk_144 c1 (by omega) h144 hc1
  by_cases h145 : c1 < 10252
  · exact checkAdjChunk_sound m5iR_chk_145 c1 (by omega) h145 hc1
  by_cases h146 : c1 < 10340
  · exact checkAdjChunk_sound m5iR_chk_146 c1 (by omega) h146 hc1
  by_cases h147 : c1 < 10388
  · exact checkAdjChunk_sound m5iR_chk_147 c1 (by omega) h147 hc1
  by_cases h148 : c1 < 10425
  · exact checkAdjChunk_sound m5iR_chk_148 c1 (by omega) h148 hc1
  by_cases h149 : c1 < 10461
  · exact checkAdjChunk_sound m5iR_chk_149 c1 (by omega) h149 hc1
  by_cases h150 : c1 < 10489
  · exact checkAdjChunk_sound m5iR_chk_150 c1 (by omega) h150 hc1
  by_cases h151 : c1 < 10518
  · exact checkAdjChunk_sound m5iR_chk_151 c1 (by omega) h151 hc1
  by_cases h152 : c1 < 10547
  · exact checkAdjChunk_sound m5iR_chk_152 c1 (by omega) h152 hc1
  by_cases h153 : c1 < 10578
  · exact checkAdjChunk_sound m5iR_chk_153 c1 (by omega) h153 hc1
  by_cases h154 : c1 < 10612
  · exact checkAdjChunk_sound m5iR_chk_154 c1 (by omega) h154 hc1
  by_cases h155 : c1 < 10647
  · exact checkAdjChunk_sound m5iR_chk_155 c1 (by omega) h155 hc1
  by_cases h156 : c1 < 10677
  · exact checkAdjChunk_sound m5iR_chk_156 c1 (by omega) h156 hc1
  by_cases h157 : c1 < 10703
  · exact checkAdjChunk_sound m5iR_chk_157 c1 (by omega) h157 hc1
  by_cases h158 : c1 < 10802
  · exact checkAdjChunk_sound m5iR_chk_158 c1 (by omega) h158 hc1
  by_cases h159 : c1 < 10875
  · exact checkAdjChunk_sound m5iR_chk_159 c1 (by omega) h159 hc1
  by_cases h160 : c1 < 10915
  · exact checkAdjChunk_sound m5iR_chk_160 c1 (by omega) h160 hc1
  by_cases h161 : c1 < 10949
  · exact checkAdjChunk_sound m5iR_chk_161 c1 (by omega) h161 hc1
  by_cases h162 : c1 < 10974
  · exact checkAdjChunk_sound m5iR_chk_162 c1 (by omega) h162 hc1
  by_cases h163 : c1 < 11001
  · exact checkAdjChunk_sound m5iR_chk_163 c1 (by omega) h163 hc1
  by_cases h164 : c1 < 11029
  · exact checkAdjChunk_sound m5iR_chk_164 c1 (by omega) h164 hc1
  by_cases h165 : c1 < 11055
  · exact checkAdjChunk_sound m5iR_chk_165 c1 (by omega) h165 hc1
  by_cases h166 : c1 < 11084
  · exact checkAdjChunk_sound m5iR_chk_166 c1 (by omega) h166 hc1
  by_cases h167 : c1 < 11113
  · exact checkAdjChunk_sound m5iR_chk_167 c1 (by omega) h167 hc1
  by_cases h168 : c1 < 11143
  · exact checkAdjChunk_sound m5iR_chk_168 c1 (by omega) h168 hc1
  by_cases h169 : c1 < 11176
  · exact checkAdjChunk_sound m5iR_chk_169 c1 (by omega) h169 hc1
  by_cases h170 : c1 < 11206
  · exact checkAdjChunk_sound m5iR_chk_170 c1 (by omega) h170 hc1
  by_cases h171 : c1 < 11283
  · exact checkAdjChunk_sound m5iR_chk_171 c1 (by omega) h171 hc1
  by_cases h172 : c1 < 11331
  · exact checkAdjChunk_sound m5iR_chk_172 c1 (by omega) h172 hc1
  by_cases h173 : c1 < 11361
  · exact checkAdjChunk_sound m5iR_chk_173 c1 (by omega) h173 hc1
  by_cases h174 : c1 < 11394
  · exact checkAdjChunk_sound m5iR_chk_174 c1 (by omega) h174 hc1
  by_cases h175 : c1 < 11415
  · exact checkAdjChunk_sound m5iR_chk_175 c1 (by omega) h175 hc1
  by_cases h176 : c1 < 11436
  · exact checkAdjChunk_sound m5iR_chk_176 c1 (by omega) h176 hc1
  by_cases h177 : c1 < 11457
  · exact checkAdjChunk_sound m5iR_chk_177 c1 (by omega) h177 hc1
  by_cases h178 : c1 < 11478
  · exact checkAdjChunk_sound m5iR_chk_178 c1 (by omega) h178 hc1
  by_cases h179 : c1 < 11499
  · exact checkAdjChunk_sound m5iR_chk_179 c1 (by omega) h179 hc1
  by_cases h180 : c1 < 11519
  · exact checkAdjChunk_sound m5iR_chk_180 c1 (by omega) h180 hc1
  by_cases h181 : c1 < 11541
  · exact checkAdjChunk_sound m5iR_chk_181 c1 (by omega) h181 hc1
  by_cases h182 : c1 < 11562
  · exact checkAdjChunk_sound m5iR_chk_182 c1 (by omega) h182 hc1
  by_cases h183 : c1 < 11583
  · exact checkAdjChunk_sound m5iR_chk_183 c1 (by omega) h183 hc1
  by_cases h184 : c1 < 11604
  · exact checkAdjChunk_sound m5iR_chk_184 c1 (by omega) h184 hc1
  by_cases h185 : c1 < 11625
  · exact checkAdjChunk_sound m5iR_chk_185 c1 (by omega) h185 hc1
  by_cases h186 : c1 < 11647
  · exact checkAdjChunk_sound m5iR_chk_186 c1 (by omega) h186 hc1
  by_cases h187 : c1 < 11673
  · exact checkAdjChunk_sound m5iR_chk_187 c1 (by omega) h187 hc1
  by_cases h188 : c1 < 11724
  · exact checkAdjChunk_sound m5iR_chk_188 c1 (by omega) h188 hc1
  by_cases h189 : c1 < 11807
  · exact checkAdjChunk_sound m5iR_chk_189 c1 (by omega) h189 hc1
  by_cases h190 : c1 < 11860
  · exact checkAdjChunk_sound m5iR_chk_190 c1 (by omega) h190 hc1
  by_cases h191 : c1 < 11902
  · exact checkAdjChunk_sound m5iR_chk_191 c1 (by omega) h191 hc1
  by_cases h192 : c1 < 11939
  · exact checkAdjChunk_sound m5iR_chk_192 c1 (by omega) h192 hc1
  by_cases h193 : c1 < 11974
  · exact checkAdjChunk_sound m5iR_chk_193 c1 (by omega) h193 hc1
  by_cases h194 : c1 < 12007
  · exact checkAdjChunk_sound m5iR_chk_194 c1 (by omega) h194 hc1
  by_cases h195 : c1 < 12036
  · exact checkAdjChunk_sound m5iR_chk_195 c1 (by omega) h195 hc1
  by_cases h196 : c1 < 12072
  · exact checkAdjChunk_sound m5iR_chk_196 c1 (by omega) h196 hc1
  by_cases h197 : c1 < 12112
  · exact checkAdjChunk_sound m5iR_chk_197 c1 (by omega) h197 hc1
  by_cases h198 : c1 < 12149
  · exact checkAdjChunk_sound m5iR_chk_198 c1 (by omega) h198 hc1
  by_cases h199 : c1 < 12221
  · exact checkAdjChunk_sound m5iR_chk_199 c1 (by omega) h199 hc1
  exact checkAdjChunk_sound m5iR_chk_200 c1 (by omega) hc1 hc1

private theorem m5iR_meta_of_lt {cid : Nat} (hc : cid < m5iR_N) : m5iR_checkNodeMeta cid = true := by
  by_cases h0 : cid < 80
  · exact checkRangeAll_sound m5iR_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 160
  · exact checkRangeAll_sound m5iR_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 240
  · exact checkRangeAll_sound m5iR_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 320
  · exact checkRangeAll_sound m5iR_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 400
  · exact checkRangeAll_sound m5iR_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 480
  · exact checkRangeAll_sound m5iR_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 560
  · exact checkRangeAll_sound m5iR_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 640
  · exact checkRangeAll_sound m5iR_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 720
  · exact checkRangeAll_sound m5iR_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 800
  · exact checkRangeAll_sound m5iR_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 880
  · exact checkRangeAll_sound m5iR_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 960
  · exact checkRangeAll_sound m5iR_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 1040
  · exact checkRangeAll_sound m5iR_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 1120
  · exact checkRangeAll_sound m5iR_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 1200
  · exact checkRangeAll_sound m5iR_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 1280
  · exact checkRangeAll_sound m5iR_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1360
  · exact checkRangeAll_sound m5iR_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1440
  · exact checkRangeAll_sound m5iR_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1520
  · exact checkRangeAll_sound m5iR_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1600
  · exact checkRangeAll_sound m5iR_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1680
  · exact checkRangeAll_sound m5iR_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1760
  · exact checkRangeAll_sound m5iR_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1840
  · exact checkRangeAll_sound m5iR_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1920
  · exact checkRangeAll_sound m5iR_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 2000
  · exact checkRangeAll_sound m5iR_meta_chk_24 (by omega) h24
  by_cases h25 : cid < 2080
  · exact checkRangeAll_sound m5iR_meta_chk_25 (by omega) h25
  by_cases h26 : cid < 2160
  · exact checkRangeAll_sound m5iR_meta_chk_26 (by omega) h26
  by_cases h27 : cid < 2240
  · exact checkRangeAll_sound m5iR_meta_chk_27 (by omega) h27
  by_cases h28 : cid < 2320
  · exact checkRangeAll_sound m5iR_meta_chk_28 (by omega) h28
  by_cases h29 : cid < 2400
  · exact checkRangeAll_sound m5iR_meta_chk_29 (by omega) h29
  by_cases h30 : cid < 2480
  · exact checkRangeAll_sound m5iR_meta_chk_30 (by omega) h30
  by_cases h31 : cid < 2560
  · exact checkRangeAll_sound m5iR_meta_chk_31 (by omega) h31
  by_cases h32 : cid < 2640
  · exact checkRangeAll_sound m5iR_meta_chk_32 (by omega) h32
  by_cases h33 : cid < 2720
  · exact checkRangeAll_sound m5iR_meta_chk_33 (by omega) h33
  by_cases h34 : cid < 2800
  · exact checkRangeAll_sound m5iR_meta_chk_34 (by omega) h34
  by_cases h35 : cid < 2880
  · exact checkRangeAll_sound m5iR_meta_chk_35 (by omega) h35
  by_cases h36 : cid < 2960
  · exact checkRangeAll_sound m5iR_meta_chk_36 (by omega) h36
  by_cases h37 : cid < 3040
  · exact checkRangeAll_sound m5iR_meta_chk_37 (by omega) h37
  by_cases h38 : cid < 3120
  · exact checkRangeAll_sound m5iR_meta_chk_38 (by omega) h38
  by_cases h39 : cid < 3200
  · exact checkRangeAll_sound m5iR_meta_chk_39 (by omega) h39
  by_cases h40 : cid < 3280
  · exact checkRangeAll_sound m5iR_meta_chk_40 (by omega) h40
  by_cases h41 : cid < 3360
  · exact checkRangeAll_sound m5iR_meta_chk_41 (by omega) h41
  by_cases h42 : cid < 3440
  · exact checkRangeAll_sound m5iR_meta_chk_42 (by omega) h42
  by_cases h43 : cid < 3520
  · exact checkRangeAll_sound m5iR_meta_chk_43 (by omega) h43
  by_cases h44 : cid < 3600
  · exact checkRangeAll_sound m5iR_meta_chk_44 (by omega) h44
  by_cases h45 : cid < 3680
  · exact checkRangeAll_sound m5iR_meta_chk_45 (by omega) h45
  by_cases h46 : cid < 3760
  · exact checkRangeAll_sound m5iR_meta_chk_46 (by omega) h46
  by_cases h47 : cid < 3840
  · exact checkRangeAll_sound m5iR_meta_chk_47 (by omega) h47
  by_cases h48 : cid < 3920
  · exact checkRangeAll_sound m5iR_meta_chk_48 (by omega) h48
  by_cases h49 : cid < 4000
  · exact checkRangeAll_sound m5iR_meta_chk_49 (by omega) h49
  by_cases h50 : cid < 4080
  · exact checkRangeAll_sound m5iR_meta_chk_50 (by omega) h50
  by_cases h51 : cid < 4160
  · exact checkRangeAll_sound m5iR_meta_chk_51 (by omega) h51
  by_cases h52 : cid < 4240
  · exact checkRangeAll_sound m5iR_meta_chk_52 (by omega) h52
  by_cases h53 : cid < 4320
  · exact checkRangeAll_sound m5iR_meta_chk_53 (by omega) h53
  by_cases h54 : cid < 4400
  · exact checkRangeAll_sound m5iR_meta_chk_54 (by omega) h54
  by_cases h55 : cid < 4480
  · exact checkRangeAll_sound m5iR_meta_chk_55 (by omega) h55
  by_cases h56 : cid < 4560
  · exact checkRangeAll_sound m5iR_meta_chk_56 (by omega) h56
  by_cases h57 : cid < 4640
  · exact checkRangeAll_sound m5iR_meta_chk_57 (by omega) h57
  by_cases h58 : cid < 4720
  · exact checkRangeAll_sound m5iR_meta_chk_58 (by omega) h58
  by_cases h59 : cid < 4800
  · exact checkRangeAll_sound m5iR_meta_chk_59 (by omega) h59
  by_cases h60 : cid < 4880
  · exact checkRangeAll_sound m5iR_meta_chk_60 (by omega) h60
  by_cases h61 : cid < 4960
  · exact checkRangeAll_sound m5iR_meta_chk_61 (by omega) h61
  by_cases h62 : cid < 5040
  · exact checkRangeAll_sound m5iR_meta_chk_62 (by omega) h62
  by_cases h63 : cid < 5120
  · exact checkRangeAll_sound m5iR_meta_chk_63 (by omega) h63
  by_cases h64 : cid < 5200
  · exact checkRangeAll_sound m5iR_meta_chk_64 (by omega) h64
  by_cases h65 : cid < 5280
  · exact checkRangeAll_sound m5iR_meta_chk_65 (by omega) h65
  by_cases h66 : cid < 5360
  · exact checkRangeAll_sound m5iR_meta_chk_66 (by omega) h66
  by_cases h67 : cid < 5440
  · exact checkRangeAll_sound m5iR_meta_chk_67 (by omega) h67
  by_cases h68 : cid < 5520
  · exact checkRangeAll_sound m5iR_meta_chk_68 (by omega) h68
  by_cases h69 : cid < 5600
  · exact checkRangeAll_sound m5iR_meta_chk_69 (by omega) h69
  by_cases h70 : cid < 5680
  · exact checkRangeAll_sound m5iR_meta_chk_70 (by omega) h70
  by_cases h71 : cid < 5760
  · exact checkRangeAll_sound m5iR_meta_chk_71 (by omega) h71
  by_cases h72 : cid < 5840
  · exact checkRangeAll_sound m5iR_meta_chk_72 (by omega) h72
  by_cases h73 : cid < 5920
  · exact checkRangeAll_sound m5iR_meta_chk_73 (by omega) h73
  by_cases h74 : cid < 6000
  · exact checkRangeAll_sound m5iR_meta_chk_74 (by omega) h74
  by_cases h75 : cid < 6080
  · exact checkRangeAll_sound m5iR_meta_chk_75 (by omega) h75
  by_cases h76 : cid < 6160
  · exact checkRangeAll_sound m5iR_meta_chk_76 (by omega) h76
  by_cases h77 : cid < 6240
  · exact checkRangeAll_sound m5iR_meta_chk_77 (by omega) h77
  by_cases h78 : cid < 6320
  · exact checkRangeAll_sound m5iR_meta_chk_78 (by omega) h78
  by_cases h79 : cid < 6400
  · exact checkRangeAll_sound m5iR_meta_chk_79 (by omega) h79
  by_cases h80 : cid < 6480
  · exact checkRangeAll_sound m5iR_meta_chk_80 (by omega) h80
  by_cases h81 : cid < 6560
  · exact checkRangeAll_sound m5iR_meta_chk_81 (by omega) h81
  by_cases h82 : cid < 6640
  · exact checkRangeAll_sound m5iR_meta_chk_82 (by omega) h82
  by_cases h83 : cid < 6720
  · exact checkRangeAll_sound m5iR_meta_chk_83 (by omega) h83
  by_cases h84 : cid < 6800
  · exact checkRangeAll_sound m5iR_meta_chk_84 (by omega) h84
  by_cases h85 : cid < 6880
  · exact checkRangeAll_sound m5iR_meta_chk_85 (by omega) h85
  by_cases h86 : cid < 6960
  · exact checkRangeAll_sound m5iR_meta_chk_86 (by omega) h86
  by_cases h87 : cid < 7040
  · exact checkRangeAll_sound m5iR_meta_chk_87 (by omega) h87
  by_cases h88 : cid < 7120
  · exact checkRangeAll_sound m5iR_meta_chk_88 (by omega) h88
  by_cases h89 : cid < 7200
  · exact checkRangeAll_sound m5iR_meta_chk_89 (by omega) h89
  by_cases h90 : cid < 7280
  · exact checkRangeAll_sound m5iR_meta_chk_90 (by omega) h90
  by_cases h91 : cid < 7360
  · exact checkRangeAll_sound m5iR_meta_chk_91 (by omega) h91
  by_cases h92 : cid < 7440
  · exact checkRangeAll_sound m5iR_meta_chk_92 (by omega) h92
  by_cases h93 : cid < 7520
  · exact checkRangeAll_sound m5iR_meta_chk_93 (by omega) h93
  by_cases h94 : cid < 7600
  · exact checkRangeAll_sound m5iR_meta_chk_94 (by omega) h94
  by_cases h95 : cid < 7680
  · exact checkRangeAll_sound m5iR_meta_chk_95 (by omega) h95
  by_cases h96 : cid < 7760
  · exact checkRangeAll_sound m5iR_meta_chk_96 (by omega) h96
  by_cases h97 : cid < 7840
  · exact checkRangeAll_sound m5iR_meta_chk_97 (by omega) h97
  by_cases h98 : cid < 7920
  · exact checkRangeAll_sound m5iR_meta_chk_98 (by omega) h98
  by_cases h99 : cid < 8000
  · exact checkRangeAll_sound m5iR_meta_chk_99 (by omega) h99
  by_cases h100 : cid < 8080
  · exact checkRangeAll_sound m5iR_meta_chk_100 (by omega) h100
  by_cases h101 : cid < 8160
  · exact checkRangeAll_sound m5iR_meta_chk_101 (by omega) h101
  by_cases h102 : cid < 8240
  · exact checkRangeAll_sound m5iR_meta_chk_102 (by omega) h102
  by_cases h103 : cid < 8320
  · exact checkRangeAll_sound m5iR_meta_chk_103 (by omega) h103
  by_cases h104 : cid < 8400
  · exact checkRangeAll_sound m5iR_meta_chk_104 (by omega) h104
  by_cases h105 : cid < 8480
  · exact checkRangeAll_sound m5iR_meta_chk_105 (by omega) h105
  by_cases h106 : cid < 8560
  · exact checkRangeAll_sound m5iR_meta_chk_106 (by omega) h106
  by_cases h107 : cid < 8640
  · exact checkRangeAll_sound m5iR_meta_chk_107 (by omega) h107
  by_cases h108 : cid < 8720
  · exact checkRangeAll_sound m5iR_meta_chk_108 (by omega) h108
  by_cases h109 : cid < 8800
  · exact checkRangeAll_sound m5iR_meta_chk_109 (by omega) h109
  by_cases h110 : cid < 8880
  · exact checkRangeAll_sound m5iR_meta_chk_110 (by omega) h110
  by_cases h111 : cid < 8960
  · exact checkRangeAll_sound m5iR_meta_chk_111 (by omega) h111
  by_cases h112 : cid < 9040
  · exact checkRangeAll_sound m5iR_meta_chk_112 (by omega) h112
  by_cases h113 : cid < 9120
  · exact checkRangeAll_sound m5iR_meta_chk_113 (by omega) h113
  by_cases h114 : cid < 9200
  · exact checkRangeAll_sound m5iR_meta_chk_114 (by omega) h114
  by_cases h115 : cid < 9280
  · exact checkRangeAll_sound m5iR_meta_chk_115 (by omega) h115
  by_cases h116 : cid < 9360
  · exact checkRangeAll_sound m5iR_meta_chk_116 (by omega) h116
  by_cases h117 : cid < 9440
  · exact checkRangeAll_sound m5iR_meta_chk_117 (by omega) h117
  by_cases h118 : cid < 9520
  · exact checkRangeAll_sound m5iR_meta_chk_118 (by omega) h118
  by_cases h119 : cid < 9600
  · exact checkRangeAll_sound m5iR_meta_chk_119 (by omega) h119
  by_cases h120 : cid < 9680
  · exact checkRangeAll_sound m5iR_meta_chk_120 (by omega) h120
  by_cases h121 : cid < 9760
  · exact checkRangeAll_sound m5iR_meta_chk_121 (by omega) h121
  by_cases h122 : cid < 9840
  · exact checkRangeAll_sound m5iR_meta_chk_122 (by omega) h122
  by_cases h123 : cid < 9920
  · exact checkRangeAll_sound m5iR_meta_chk_123 (by omega) h123
  by_cases h124 : cid < 10000
  · exact checkRangeAll_sound m5iR_meta_chk_124 (by omega) h124
  by_cases h125 : cid < 10080
  · exact checkRangeAll_sound m5iR_meta_chk_125 (by omega) h125
  by_cases h126 : cid < 10160
  · exact checkRangeAll_sound m5iR_meta_chk_126 (by omega) h126
  by_cases h127 : cid < 10240
  · exact checkRangeAll_sound m5iR_meta_chk_127 (by omega) h127
  by_cases h128 : cid < 10320
  · exact checkRangeAll_sound m5iR_meta_chk_128 (by omega) h128
  by_cases h129 : cid < 10400
  · exact checkRangeAll_sound m5iR_meta_chk_129 (by omega) h129
  by_cases h130 : cid < 10480
  · exact checkRangeAll_sound m5iR_meta_chk_130 (by omega) h130
  by_cases h131 : cid < 10560
  · exact checkRangeAll_sound m5iR_meta_chk_131 (by omega) h131
  by_cases h132 : cid < 10640
  · exact checkRangeAll_sound m5iR_meta_chk_132 (by omega) h132
  by_cases h133 : cid < 10720
  · exact checkRangeAll_sound m5iR_meta_chk_133 (by omega) h133
  by_cases h134 : cid < 10800
  · exact checkRangeAll_sound m5iR_meta_chk_134 (by omega) h134
  by_cases h135 : cid < 10880
  · exact checkRangeAll_sound m5iR_meta_chk_135 (by omega) h135
  by_cases h136 : cid < 10960
  · exact checkRangeAll_sound m5iR_meta_chk_136 (by omega) h136
  by_cases h137 : cid < 11040
  · exact checkRangeAll_sound m5iR_meta_chk_137 (by omega) h137
  by_cases h138 : cid < 11120
  · exact checkRangeAll_sound m5iR_meta_chk_138 (by omega) h138
  by_cases h139 : cid < 11200
  · exact checkRangeAll_sound m5iR_meta_chk_139 (by omega) h139
  by_cases h140 : cid < 11280
  · exact checkRangeAll_sound m5iR_meta_chk_140 (by omega) h140
  by_cases h141 : cid < 11360
  · exact checkRangeAll_sound m5iR_meta_chk_141 (by omega) h141
  by_cases h142 : cid < 11440
  · exact checkRangeAll_sound m5iR_meta_chk_142 (by omega) h142
  by_cases h143 : cid < 11520
  · exact checkRangeAll_sound m5iR_meta_chk_143 (by omega) h143
  by_cases h144 : cid < 11600
  · exact checkRangeAll_sound m5iR_meta_chk_144 (by omega) h144
  by_cases h145 : cid < 11680
  · exact checkRangeAll_sound m5iR_meta_chk_145 (by omega) h145
  by_cases h146 : cid < 11760
  · exact checkRangeAll_sound m5iR_meta_chk_146 (by omega) h146
  by_cases h147 : cid < 11840
  · exact checkRangeAll_sound m5iR_meta_chk_147 (by omega) h147
  by_cases h148 : cid < 11920
  · exact checkRangeAll_sound m5iR_meta_chk_148 (by omega) h148
  by_cases h149 : cid < 12000
  · exact checkRangeAll_sound m5iR_meta_chk_149 (by omega) h149
  by_cases h150 : cid < 12080
  · exact checkRangeAll_sound m5iR_meta_chk_150 (by omega) h150
  by_cases h151 : cid < 12160
  · exact checkRangeAll_sound m5iR_meta_chk_151 (by omega) h151
  by_cases h152 : cid < 12240
  · exact checkRangeAll_sound m5iR_meta_chk_152 (by omega) h152
  exact checkRangeAll_sound m5iR_meta_chk_153 (by omega) hc

private theorem m5iR_br_of_lt {bidx : Nat} (hb : bidx < m5iR_NB) : m5iR_checkBridge bidx = true := by
  by_cases h0 : bidx < 80
  · exact checkRangeAll_sound m5iR_br_chk_0 (by omega) h0
  by_cases h1 : bidx < 160
  · exact checkRangeAll_sound m5iR_br_chk_1 (by omega) h1
  by_cases h2 : bidx < 240
  · exact checkRangeAll_sound m5iR_br_chk_2 (by omega) h2
  by_cases h3 : bidx < 320
  · exact checkRangeAll_sound m5iR_br_chk_3 (by omega) h3
  by_cases h4 : bidx < 400
  · exact checkRangeAll_sound m5iR_br_chk_4 (by omega) h4
  by_cases h5 : bidx < 480
  · exact checkRangeAll_sound m5iR_br_chk_5 (by omega) h5
  by_cases h6 : bidx < 560
  · exact checkRangeAll_sound m5iR_br_chk_6 (by omega) h6
  by_cases h7 : bidx < 640
  · exact checkRangeAll_sound m5iR_br_chk_7 (by omega) h7
  by_cases h8 : bidx < 720
  · exact checkRangeAll_sound m5iR_br_chk_8 (by omega) h8
  by_cases h9 : bidx < 800
  · exact checkRangeAll_sound m5iR_br_chk_9 (by omega) h9
  by_cases h10 : bidx < 880
  · exact checkRangeAll_sound m5iR_br_chk_10 (by omega) h10
  by_cases h11 : bidx < 960
  · exact checkRangeAll_sound m5iR_br_chk_11 (by omega) h11
  by_cases h12 : bidx < 1040
  · exact checkRangeAll_sound m5iR_br_chk_12 (by omega) h12
  by_cases h13 : bidx < 1120
  · exact checkRangeAll_sound m5iR_br_chk_13 (by omega) h13
  by_cases h14 : bidx < 1200
  · exact checkRangeAll_sound m5iR_br_chk_14 (by omega) h14
  by_cases h15 : bidx < 1280
  · exact checkRangeAll_sound m5iR_br_chk_15 (by omega) h15
  by_cases h16 : bidx < 1360
  · exact checkRangeAll_sound m5iR_br_chk_16 (by omega) h16
  by_cases h17 : bidx < 1440
  · exact checkRangeAll_sound m5iR_br_chk_17 (by omega) h17
  by_cases h18 : bidx < 1520
  · exact checkRangeAll_sound m5iR_br_chk_18 (by omega) h18
  by_cases h19 : bidx < 1600
  · exact checkRangeAll_sound m5iR_br_chk_19 (by omega) h19
  by_cases h20 : bidx < 1680
  · exact checkRangeAll_sound m5iR_br_chk_20 (by omega) h20
  by_cases h21 : bidx < 1760
  · exact checkRangeAll_sound m5iR_br_chk_21 (by omega) h21
  by_cases h22 : bidx < 1840
  · exact checkRangeAll_sound m5iR_br_chk_22 (by omega) h22
  by_cases h23 : bidx < 1920
  · exact checkRangeAll_sound m5iR_br_chk_23 (by omega) h23
  by_cases h24 : bidx < 2000
  · exact checkRangeAll_sound m5iR_br_chk_24 (by omega) h24
  by_cases h25 : bidx < 2080
  · exact checkRangeAll_sound m5iR_br_chk_25 (by omega) h25
  by_cases h26 : bidx < 2160
  · exact checkRangeAll_sound m5iR_br_chk_26 (by omega) h26
  exact checkRangeAll_sound m5iR_br_chk_27 (by omega) hb

private def m5iR_tail_o6_wits : Nat → Bool → List Nat
  | 3, false => [0]
  | 3, true => [0,1,2]
  | 4, false => [1]
  | 4, true => [3,4,5]
  | 5, false => [22]
  | 5, true => [6,65,79]
  | 6, false => [2]
  | 6, true => [7,8,9]
  | 7, false => [11]
  | 7, true => [10,54,71]
  | 8, false => [11]
  | 8, true => [19,54,71]
  | 9, false => [11]
  | 9, true => [14,0,54,71,2,71,71]
  | 10, false => [15,1,0]
  | 10, true => [27,3,0,0,0,58,4,1,72,5,2,90,102]
  | 11, false => [22,1,1,1,18]
  | 11, true => [44,3,3,3,45,6,35,36,65,4,4,4,61,65,5,76,91,3,79,5]
  | 12, false => [11,10,2,19,20,21,17]
  | 12, true => [14,6,24,7,37,38,0,6,39,40,6,0,6,54,53,8,62,63,64,60,54,9,77,78,76,15,92,71,104]
  | 13, false => [11,1,0,2,0,11,22]
  | 13, true => [14,41,3,0,3,7,0,10,42,43,0,14,44,0,45,54,4,1,8,1,54,65,54,71,79,19,15,71]
  | 14, false => [0,0,0,9,11,1,10,0,0]
  | 14, true => [0,0,15,0,10,14,14,3,24,0,0,0,0,0,0,1,1,1,52,54,4,53,1,1,1,71,54,54,2,2,0,19,15,2,71,71]
  | 15, false => [6,1,1,1,0,0,11]
  | 15, true => [14,14,6,14,3,3,3,3,0,0,0,0,0,0,14,0,0,0,49,4,4,4,1,1,54,60,4,2,2,71,6,3,71,5]
  | 16, false => [11,1,0,0,1,11,1,1,0,0,0]
  | 16, true => [14,14,0,0,0,3,0,0,3,14,3,3,0,0,0,0,0,0,0,0,54,4,1,1,4,54,4,4,1,1,1,71,54,2,5,1,54,2,2,2,2,0,3,19,2,5,71]
  | 17, false => [11,6,0,1,1,0,1,11,0]
  | 17, true => [14,3,6,6,0,3,3,3,0,0,0,3,0,3,6,0,0,0,54,49,1,4,4,1,4,54,1,60,60,5,5,2,71,2,19,6,71,71]
  | 18, false => [3,1,1,2,1,1,1,0,0,0]
  | 18, true => [6,6,3,3,7,3,3,3,0,0,0,0,0,0,0,0,46,4,4,8,4,4,4,1,1,1,47,5,9,5,2,2,2,9,6,6,7,3,71,9,9,5]
  | 19, false => [2,9,1,1,1,1,1,0,2,11,17]
  | 19, true => [7,7,10,6,3,3,3,3,3,3,0,6,0,6,0,3,0,0,7,10,6,0,0,6,8,52,4,4,4,4,4,1,8,54,60,9,9,54,5,5,2,9,71,76,7,10,3,9,71,5]
  | 20, false => [0,0,0,0,0,0,2,8,2,1,2,0,0,0,0]
  | 20, true => [0,0,0,0,7,0,0,3,6,3,9,14,7,3,7,0,6,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,8,51,8,4,8,1,1,1,1,1,2,9,9,52,9,2,2,2,2,0,0,0,9,15,7,2,2,9,71,9]
  | 21, false => [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,11]
  | 21, true => [0,10,6,7,0,0,10,0,7,0,0,3,3,3,3,3,3,3,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,1,1,1,1,1,1,4,4,4,4,1,1,1,1,1,54,1,1,5,4,2,1,2,2,2,71,0,0,0,3,3,2,2,2,5]
  | 22, false => [0,2,9,0,11,0,1,0,0,1,1,9,1,1,0,0,0,0,0]
  | 22, true => [0,14,7,10,0,0,10,0,0,0,3,0,0,0,3,3,14,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,52,1,54,1,4,1,1,4,4,52,4,4,1,1,1,1,1,1,54,9,54,1,1,54,1,5,1,4,54,1,2,1,2,2,2,2,0,0,0,0,3,3,15,1,1,2,5,5,71]
  | 23, false => [9,9,1,0,0,1,1,0,0,0,0]
  | 23, true => [10,6,14,3,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,52,4,1,1,4,4,1,1,1,1,54,49,54,5,1,5,1,2,2,2,10,6,15,0,71,71,71,2]
  | 24, false => [3,4,5,6,7,0,1,8,9,1,10,0,0,0,0,0,0,11,12,13,14,1,1,15,16,0,0,17,1,18,2,19,20,21,22]
  | 24, true => [11,12,13,14,15,16,17,18,19,0,20,21,3,3,22,23,3,24,0,0,0,0,0,0,0,0,0,25,26,27,28,29,30,3,3,3,31,3,0,0,0,32,0,0,33,34,3,6,35,36,7,37,38,39,40,41,10,42,43,44,45,46,47,48,49,50,1,4,51,52,4,53,1,1,1,1,1,1,54,55,56,57,4,4,58,59,1,1,60,4,61,8,62,63,64,65,66,67,68,5,69,70,5,2,2,2,2,2,2,71,72,5,73,74,2,2,75,5,76,77,78,79,80,81,82,83,84,85,86,3,87,88,89,3,3,90,91,92,93,94,95,96,97,98,99,5,100,101,102,103,104]
  | _, _ => []

private def m5iR_tail_o6_all : Bool :=
  (List.range 22).all fun i =>
    [false, true].all fun has_sL =>
      checkPoolLeDP6 (m5iR_open6Of 25 has_sL) (cornerL_open6.get (cornerL_open6Slot (i + 3) false has_sL)) (m5iR_tail_o6_wits (i + 3) has_sL)

private theorem m5iR_tail_o6_chk : m5iR_tail_o6_all = true := Eq.refl true

theorem m5iR_open6_dom (l4 : Nat) (hl4 : 1 ≤ l4) (lf has_sL : Bool) :
    let l4e := min l4 24
    let lfe := if 24 ≤ l4 then false else lf
    poolLeBool DP6.leBool (m5iR_open6Of (m5iR_lIdx l4 lf) has_sL)
      (cornerL_open6.get (cornerL_open6Slot l4e lfe has_sL)) = true := by
  by_cases htail : 24 ≤ l4 ∨ (!lf && decide (3 ≤ l4)) = true
  · have hi : m5iR_lIdx l4 lf = 25 := by unfold m5iR_lIdx; simp only [htail, ↓reduceIte]
    dsimp only; rw [hi]
    have hlf_f : (if 24 ≤ l4 then false else lf) = false := by
      rcases htail with h24 | h3; · simp [h24]
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3; split_ifs <;> simp [h3.1]
    have hge3 : 3 ≤ min l4 24 ∧ min l4 24 ≤ 24 := by
      rcases htail with h24 | h3; · omega
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3; omega
    rw [hlf_f]
    have h1 := List.all_eq_true.mp m5iR_tail_o6_chk (min l4 24 - 3) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
    rw [show min l4 24 - 3 + 3 = min l4 24 by omega] at h2
    exact poolLeBool_dp6_of_wits h2
  · have hlt24 : ¬ 24 ≤ l4 := fun h => htail (Or.inl h)
    have hlt3 : lf = false → l4 < 3 := fun hf => by
      by_contra h3; exact htail (Or.inr (by simp [hf, show 3 ≤ l4 by omega]))
    have hi : m5iR_lIdx l4 lf ≠ 25 := by
      unfold m5iR_lIdx; rw [if_neg htail]; cases lf
      · have := hlt3 rfl; simp; omega
      · simp; omega
    have hl4e : m5iR_l4OfIdx (m5iR_lIdx l4 lf) = min l4 24 := by
      unfold m5iR_l4OfIdx m5iR_lIdx; rw [if_neg htail]; cases lf
      · have := hlt3 rfl; simp only [Bool.not_false, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    have hlfe : m5iR_lfOfIdx (m5iR_lIdx l4 lf) = (if 24 ≤ l4 then false else lf) := by
      unfold m5iR_lfOfIdx m5iR_lIdx; rw [if_neg htail, if_neg hlt24]; cases lf
      · have := hlt3 rfl; simp only [Bool.not_false, ↓reduceIte, decide_eq_false_iff_not]; omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
    dsimp only; unfold m5iR_open6Of; simp only [hi, ↓reduceIte, hl4e, hlfe]
    unfold poolLeBool; rw [List.all_eq_true]; intro d hd; rw [List.any_eq_true]
    refine ⟨d, hd, ?_⟩
    unfold DP6.leBool AssocDP.leBool; rw [List.all_eq_true]; intro p hp
    rw [Bool.or_eq_true]; right; rw [List.any_eq_true]; exact ⟨p, hp, by simp⟩

private def m5iR_checkAllBridgeKeys : Bool :=
  (List.range 26).all fun lIdx =>
    [false, true].all fun has_sL =>
      allCols5.all fun st1 =>
        [false, true].all fun adjL =>
          [false, true].all fun adjR =>
            [false, true].all fun sAdj =>
              [false, true].all fun rAdj =>
                [false, true].all fun deg6 =>
                  if (sAdj && !has_sL) || (rAdj && !st1.hasL) ||
                     (deg6 && !(has_sL && st1.hasL && adjL && adjR && sAdj && rAdj)) then true
                  else if (m5iR_open6Of lIdx has_sL).isEmpty then true
                  else
                    let bidx := m5iR_bIdxMap.get (m5iR_bKey lIdx has_sL st1 adjL adjR sAdj rAdj deg6)
                    let extU5 := if deg6 then 1 else 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
                    let c := m5iR_bCfg.get bidx
                    decide (bidx < m5iR_NB) && Nat.beq c.1 lIdx && (c.2.1 == has_sL) && (c.2.2.1 == st1) &&
                    (c.2.2.2.1 == adjL) && (c.2.2.2.2.1 == adjR) && (c.2.2.2.2.2.1 == sAdj) &&
                    (c.2.2.2.2.2.2.1 == rAdj) && Nat.beq c.2.2.2.2.2.2.2.1 extU5

private theorem m5iR_allBridgeKeys_ok : m5iR_checkAllBridgeKeys = true := Eq.refl true

theorem m5iR_bridge_dom {l4 : Nat} {lf has_sL : Bool} {st1 : V10ColState} (h3 : st1 ≠ .st3)
    {adjL adjR sAdj rAdj deg6 : Bool}
    (hsA : sAdj = true → has_sL = true) (hrA : rAdj = true → st1.hasL = true)
    (hd6 : deg6 = true → has_sL = true ∧ st1.hasL = true ∧ adjL = true ∧ adjR = true ∧ sAdj = true ∧ rAdj = true)
    (hne : (m5iR_open6Of (m5iR_lIdx l4 lf) has_sL) ≠ []) :
    let lIdx := m5iR_lIdx l4 lf
    let extU5 := if deg6 then 1 else 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
    m5iR_ctrl lIdx 1 (frozenInit st1) < m5iR_N ∧
    ((frozenInit st1).rClosed = 0 ∧ (frozenInit st1).rTele = 0 ∧ (frozenInit st1).has60 = false ∧ (frozenInit st1).age = 0 ∧ (frozenInit st1).atR.val = 0) ∧
    poolLeBool DP10.leBool (m5iR_table.poolAt (m5iR_ctrl lIdx 1 (frozenInit st1)))
      (poolBridgeMid5ToRun has_sL st1.hasL adjL adjR sAdj rAdj extU5 st1.qExt (m5iR_open6Of lIdx has_sL)) = true := by
  set lIdx := m5iR_lIdx l4 lf
  have hlIdx : lIdx < 26 := by unfold lIdx m5iR_lIdx; split_ifs <;> omega
  have hguard : ((sAdj && !has_sL) || (rAdj && !st1.hasL) || (deg6 && !(has_sL && st1.hasL && adjL && adjR && sAdj && rAdj))) = false := by
    cases sAdj <;> cases has_sL <;> cases rAdj <;> cases hst : st1.hasL <;> cases deg6 <;> cases adjL <;> cases adjR <;> simp_all
  have hne_b : (m5iR_open6Of lIdx has_sL).isEmpty = false := by cases h : m5iR_open6Of lIdx has_sL <;> simp_all
  have hk := m5iR_allBridgeKeys_ok
  unfold m5iR_checkAllBridgeKeys at hk
  have h1 := List.all_eq_true.mp hk lIdx (List.mem_range.mpr hlIdx)
  have h2 := List.all_eq_true.mp h1 has_sL (by cases has_sL <;> simp)
  have h3' := List.all_eq_true.mp h2 st1 (mem_allCols5 h3)
  have h4 := List.all_eq_true.mp h3' adjL (by cases adjL <;> simp)
  have h5 := List.all_eq_true.mp h4 adjR (by cases adjR <;> simp)
  have h6 := List.all_eq_true.mp h5 sAdj (by cases sAdj <;> simp)
  have h7 := List.all_eq_true.mp h6 rAdj (by cases rAdj <;> simp)
  have h8 := List.all_eq_true.mp h7 deg6 (by cases deg6 <;> simp)
  simp only [hguard, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h8
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb_lt, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := h8
  set bidx := m5iR_bIdxMap.get (m5iR_bKey lIdx has_sL st1 adjL adjR sAdj rAdj deg6)
  have hbr := m5iR_br_of_lt hb_lt
  unfold m5iR_checkBridge at hbr
  rcases hcfg : m5iR_bCfg.get bidx with ⟨c1, c2, c3, c4, c5, c6, c7, c8, cid1⟩
  rw [hcfg] at e1 e2 e3 e4 e5 e6 e7 e8 hbr; dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 hbr
  have hc1 : c1 = lIdx := Nat.eq_of_beq_eq_true e1
  have hc2 : c2 = has_sL := eq_of_beq e2
  have hc3 : c3 = st1 := eq_of_beq e3
  have hc4 : c4 = adjL := eq_of_beq e4
  have hc5 : c5 = adjR := eq_of_beq e5
  have hc6 : c6 = sAdj := eq_of_beq e6
  have hc7 : c7 = rAdj := eq_of_beq e7
  have hc8 : c8 = _ := Nat.eq_of_beq_eq_true e8
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at hbr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
  have hcid : cid1 = m5iR_ctrl lIdx 1 (frozenInit st1) := Nat.eq_of_beq_eq_true hbr.1.2
  rw [hcid] at hbr
  refine ⟨hbr.1.1, by cases st1 with | st3 => exact absurd rfl h3 | _ => decide, ?_⟩
  rw [m5iR_table, mkFixTableAdj_poolAt hbr.1.1]
  exact poolLeBool_bridgeMid5_of_wits hbr.2

private lemma m5iR_rawCode_inj {l1 l2 r1 r2 : Nat} {s1 s2 : FrozenState}
    (hr1 : r1 < 25) (hr2 : r2 < 25)
    (h31 : s1.prevPrev ≠ .st3 ∧ s1.prev ≠ .st3) (h32 : s2.prevPrev ≠ .st3 ∧ s2.prev ≠ .st3)
    (hz1 : s1.rClosed = 0 ∧ s1.rTele = 0 ∧ s1.has60 = false ∧ s1.leftBusy = false ∧ s1.age = 0 ∧ s1.atR.val = 0)
    (hz2 : s2.rClosed = 0 ∧ s2.rTele = 0 ∧ s2.has60 = false ∧ s2.leftBusy = false ∧ s2.age = 0 ∧ s2.atR.val = 0)
    (heq : m5iR_rawCode l1 r1 s1 = m5iR_rawCode l2 r2 s2) : l1 = l2 ∧ r1 = r2 ∧ s1 = s2 := by
  unfold m5iR_rawCode at heq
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

private lemma m5iR_decode {lIdx r4 : Nat} {s : FrozenState}
    (hlt : m5iR_ctrl lIdx r4 s < m5iR_N) (_hl : lIdx ≤ 25)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let cid := m5iR_ctrl lIdx r4 s
    lIdx = m5iR_lIdxOf.get cid ∧ min r4 (m5iR_rLim lIdx) = m5iR_r4Of.get cid ∧ stripLB s = m5iR_fsOf.get cid := by
  set cid := m5iR_ctrl lIdx r4 s
  have hinv : m5iR_codeOf.get cid = m5iR_code lIdx r4 s := bsearchT16_sound hlt
  have hmeta := m5iR_meta_of_lt hlt
  unfold m5iR_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨hbounds', h3'⟩, hz'⟩, hceq'⟩, _⟩, _⟩ := hmeta
  have hrlim' : m5iR_rLim (m5iR_lIdxOf.get cid) ≤ 24 := by unfold m5iR_rLim; split_ifs <;> omega
  have hno3 : ¬ (s.prevPrev = .st3 ∨ s.prev = .st3) := by
    intro h3; unfold m5iR_code at hinv; simp only [h3, ↓reduceIte] at hinv
    have hraw := Nat.eq_of_beq_eq_true hceq'; rw [hinv] at hraw
    unfold m5iR_rawCode at hraw
    have := colIdx5_lt h3'.1; have := colIdx5_lt h3'.2; have := (m5iR_fsOf.get cid).inOneX.isLt
    split_ifs at hraw <;> omega
  have h3s : (stripLB s).prevPrev ≠ .st3 ∧ (stripLB s).prev ≠ .st3 := ⟨fun h => hno3 (Or.inl h), fun h => hno3 (Or.inr h)⟩
  have hcd_eq : m5iR_rawCode lIdx (min r4 (m5iR_rLim lIdx)) (stripLB s) = m5iR_rawCode (m5iR_lIdxOf.get cid) (m5iR_r4Of.get cid) (m5iR_fsOf.get cid) := by
    rw [Nat.eq_of_beq_eq_true hceq', hinv]; unfold m5iR_code; simp [hno3]
  have hr1 : min r4 (m5iR_rLim lIdx) < 25 := by unfold m5iR_rLim; split_ifs <;> omega
  have hsnz : (stripLB s).rClosed = 0 ∧ (stripLB s).rTele = 0 ∧ (stripLB s).has60 = false ∧ (stripLB s).leftBusy = false ∧ (stripLB s).age = 0 ∧ (stripLB s).atR.val = 0 := by
    simp [stripLB, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
  exact m5iR_rawCode_inj hr1 (by omega) h3s h3' hsnz hz' hcd_eq

theorem m5iR_step_mem {lIdx r4 : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : m5iR_ctrl lIdx r4 s < m5iR_N) (hl : lIdx ≤ 25) (hr4 : 1 ≤ r4) (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (r4 + 1) c) :
    m5iR_ctrl lIdx (r4 + 1) s' < m5iR_N ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (m5iR_ctrl lIdx r4 s, m5iR_ctrl lIdx (r4 + 1) s', b.params s c) ∈ m5iR_table.edges := by
  obtain ⟨hl_eq, hr_eq, hs_eq⟩ := m5iR_decode hlt hl hz
  set cid := m5iR_ctrl lIdx r4 s
  have hmeta := m5iR_meta_of_lt hlt
  unfold m5iR_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.2
  have hz' := frozenTransitions0_inv hz htr
  obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 0 (m5iR_fsOf.get cid) (m5iR_r4Of.get cid + 1) c := by
    rw [← hs_eq, ← hr_eq]
    by_cases hltR : r4 < m5iR_rLim lIdx
    · rw [show min r4 (m5iR_rLim lIdx) = r4 by omega]; exact htr_sl
    · have hge4 : 4 ≤ m5iR_rLim lIdx := by unfold m5iR_rLim; split_ifs <;> omega
      rw [frozenTransitions_ge5 0 (stripLB s) (r4 + 1) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 0 (stripLB s) (min r4 (m5iR_rLim lIdx) + 1) (by omega) c]; exact htr_sl
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hctrl_eq : m5iR_ctrl lIdx (r4 + 1) s' = m5iR_ctrl (m5iR_lIdxOf.get cid) (m5iR_r4Of.get cid + 1) s'' := by
    rw [← hl_eq, ← hr_eq]; unfold m5iR_ctrl m5iR_code
    have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
      have h1' : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
      have h2' : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
      rw [h1', h2']
    by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
    · simp [h3, hpp3.mp h3]
    · simp only [h3, hpp3.not.mp h3, ↓reduceIte]
      have hmin : min (r4 + 1) (m5iR_rLim lIdx) = min (min r4 (m5iR_rLim lIdx) + 1) (m5iR_rLim lIdx) := by omega
      rw [hmin, hsl_eq]
  refine ⟨by rw [hctrl_eq]; exact h2.1, hz', ?_⟩
  rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hs_eq, hpar_eq] using h2.2)

theorem m5iR_close {l4 r4 : Nat} {lf rf : Bool} {s : FrozenState}
    (hlt : m5iR_ctrl (m5iR_lIdx l4 lf) r4 s < m5iR_N) (hl4 : 1 ≤ l4) (hr4 : 1 ≤ r4)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (hrf : rf = decide (s.prev = .st2))
    (hmiss : m5iCanon lf rf l4 r4 = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
      (m5iR_table.poolAt (m5iR_ctrl (m5iR_lIdx l4 lf) r4 s)))) true 0 = true := by
  set lIdx := m5iR_lIdx l4 lf
  have hl : lIdx ≤ 25 := by unfold lIdx m5iR_lIdx; split_ifs <;> omega
  obtain ⟨hl_eq, hr_eq, hs_eq⟩ := m5iR_decode hlt hl hz
  set cid := m5iR_ctrl lIdx r4 s
  have hmeta := m5iR_meta_of_lt hlt
  unfold m5iR_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.2
  have hcond : m5iR_lIdxOf.get cid = 25 ∨ m5iR_r4Of.get cid = m5iR_rLim (m5iR_lIdxOf.get cid) ∨
      m5iCanon (m5iR_lfOfIdx (m5iR_lIdxOf.get cid)) (decide ((m5iR_fsOf.get cid).prev = .st2)) (m5iR_l4OfIdx (m5iR_lIdxOf.get cid)) (m5iR_r4Of.get cid) = none := by
    rw [← hl_eq, ← hr_eq, ← hs_eq]
    by_cases h25 : lIdx = 25
    · exact Or.inl h25
    · by_cases hrlim : m5iR_rLim lIdx ≤ r4
      · exact Or.inr (Or.inl (by omega))
      · right; right
        have hlt_r : min r4 (m5iR_rLim lIdx) = r4 := by omega
        have hl4_e : m5iR_l4OfIdx lIdx = l4 := by unfold m5iR_l4OfIdx; unfold lIdx m5iR_lIdx at h25 ⊢; split_ifs at h25 ⊢ <;> (simp_all; try omega)
        have hlf_e : m5iR_lfOfIdx lIdx = lf := by unfold m5iR_lfOfIdx; unfold lIdx m5iR_lIdx at h25 ⊢; split_ifs at h25 ⊢ <;> (simp_all; try omega)
        have hrf' : decide ((stripLB s).prev = .st2) = rf := hrf.symm
        rw [hlt_r, hl4_e, hlf_e, hrf']; exact hmiss
  simp only [hcond, ↓reduceIte] at hcl
  rw [m5iR_table, mkFixTableAdj_poolAt hlt]
  have h2 : decide (2 ≤ m5iR_r4Of.get cid) = decide (2 ≤ r4) := by
    rw [← hr_eq]; apply decide_eq_decide.mpr; unfold m5iR_rLim; split_ifs <;> omega
  have hpp : (m5iR_fsOf.get cid).prevPrev.hasR = s.prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : (m5iR_fsOf.get cid).prev.hasR = s.prev.hasR := by rw [← hs_eq]; rfl
  have hpL : (m5iR_fsOf.get cid).prev.hasL = s.prev.hasL := by rw [← hs_eq]; rfl
  have hm : (m5iR_fsOf.get cid).merged = s.merged := by rw [← hs_eq]; rfl
  rw [h2, hpp, hpR, hpL, hm] at hcl
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

#print axioms m5iR_closedOK
#print axioms m5iR_open6_dom
#print axioms m5iR_bridge_dom
#print axioms m5iR_step_mem
#print axioms m5iR_close

end Erdos1066.Lower19_72.CertRuleTails
