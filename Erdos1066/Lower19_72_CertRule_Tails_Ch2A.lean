module

public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk2
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk3
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk4
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk5
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk6
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_Chk7

@[expose] public section

/-!
# Pure-Kernel Single-Interval Tail Certificate: `Ch2A` (`CleanStrip`, no `.st3`, `total ≤ 2`)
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

theorem ch2A_closedOK : ch2A_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 584
  · exact checkAdjChunk_sound ch2A_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 1066
  · exact checkAdjChunk_sound ch2A_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 1467
  · exact checkAdjChunk_sound ch2A_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 1774
  · exact checkAdjChunk_sound ch2A_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 2075
  · exact checkAdjChunk_sound ch2A_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 2303
  · exact checkAdjChunk_sound ch2A_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 2564
  · exact checkAdjChunk_sound ch2A_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 2804
  · exact checkAdjChunk_sound ch2A_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 2969
  · exact checkAdjChunk_sound ch2A_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 3159
  · exact checkAdjChunk_sound ch2A_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 3343
  · exact checkAdjChunk_sound ch2A_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 3477
  · exact checkAdjChunk_sound ch2A_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 3629
  · exact checkAdjChunk_sound ch2A_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 3842
  · exact checkAdjChunk_sound ch2A_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 3883
  · exact checkAdjChunk_sound ch2A_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 4036
  · exact checkAdjChunk_sound ch2A_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 4159
  · exact checkAdjChunk_sound ch2A_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 4363
  · exact checkAdjChunk_sound ch2A_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 4404
  · exact checkAdjChunk_sound ch2A_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 4507
  · exact checkAdjChunk_sound ch2A_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 4628
  · exact checkAdjChunk_sound ch2A_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 4733
  · exact checkAdjChunk_sound ch2A_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 4904
  · exact checkAdjChunk_sound ch2A_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 4936
  · exact checkAdjChunk_sound ch2A_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 5061
  · exact checkAdjChunk_sound ch2A_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 5164
  · exact checkAdjChunk_sound ch2A_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 5257
  · exact checkAdjChunk_sound ch2A_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 5428
  · exact checkAdjChunk_sound ch2A_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 5460
  · exact checkAdjChunk_sound ch2A_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 5572
  · exact checkAdjChunk_sound ch2A_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 5685
  · exact checkAdjChunk_sound ch2A_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 5782
  · exact checkAdjChunk_sound ch2A_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 5951
  · exact checkAdjChunk_sound ch2A_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 5982
  · exact checkAdjChunk_sound ch2A_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 6075
  · exact checkAdjChunk_sound ch2A_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 6182
  · exact checkAdjChunk_sound ch2A_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 6275
  · exact checkAdjChunk_sound ch2A_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 6413
  · exact checkAdjChunk_sound ch2A_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 6497
  · exact checkAdjChunk_sound ch2A_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 6521
  · exact checkAdjChunk_sound ch2A_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 6648
  · exact checkAdjChunk_sound ch2A_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 6754
  · exact checkAdjChunk_sound ch2A_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 6835
  · exact checkAdjChunk_sound ch2A_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 7002
  · exact checkAdjChunk_sound ch2A_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 7029
  · exact checkAdjChunk_sound ch2A_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 7058
  · exact checkAdjChunk_sound ch2A_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 7188
  · exact checkAdjChunk_sound ch2A_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 7286
  · exact checkAdjChunk_sound ch2A_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 7362
  · exact checkAdjChunk_sound ch2A_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 7530
  · exact checkAdjChunk_sound ch2A_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 7555
  · exact checkAdjChunk_sound ch2A_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 7577
  · exact checkAdjChunk_sound ch2A_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 7688
  · exact checkAdjChunk_sound ch2A_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 7770
  · exact checkAdjChunk_sound ch2A_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 7858
  · exact checkAdjChunk_sound ch2A_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 7978
  · exact checkAdjChunk_sound ch2A_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 8072
  · exact checkAdjChunk_sound ch2A_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 8093
  · exact checkAdjChunk_sound ch2A_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 8138
  · exact checkAdjChunk_sound ch2A_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 8244
  · exact checkAdjChunk_sound ch2A_chk_59 c1 (by omega) h59 hc1
  by_cases h60 : c1 < 8321
  · exact checkAdjChunk_sound ch2A_chk_60 c1 (by omega) h60 hc1
  by_cases h61 : c1 < 8384
  · exact checkAdjChunk_sound ch2A_chk_61 c1 (by omega) h61 hc1
  by_cases h62 : c1 < 8478
  · exact checkAdjChunk_sound ch2A_chk_62 c1 (by omega) h62 hc1
  by_cases h63 : c1 < 8592
  · exact checkAdjChunk_sound ch2A_chk_63 c1 (by omega) h63 hc1
  by_cases h64 : c1 < 8612
  · exact checkAdjChunk_sound ch2A_chk_64 c1 (by omega) h64 hc1
  by_cases h65 : c1 < 8629
  · exact checkAdjChunk_sound ch2A_chk_65 c1 (by omega) h65 hc1
  by_cases h66 : c1 < 8720
  · exact checkAdjChunk_sound ch2A_chk_66 c1 (by omega) h66 hc1
  by_cases h67 : c1 < 8801
  · exact checkAdjChunk_sound ch2A_chk_67 c1 (by omega) h67 hc1
  by_cases h68 : c1 < 8864
  · exact checkAdjChunk_sound ch2A_chk_68 c1 (by omega) h68 hc1
  by_cases h69 : c1 < 8912
  · exact checkAdjChunk_sound ch2A_chk_69 c1 (by omega) h69 hc1
  by_cases h70 : c1 < 8993
  · exact checkAdjChunk_sound ch2A_chk_70 c1 (by omega) h70 hc1
  by_cases h71 : c1 < 9116
  · exact checkAdjChunk_sound ch2A_chk_71 c1 (by omega) h71 hc1
  by_cases h72 : c1 < 9137
  · exact checkAdjChunk_sound ch2A_chk_72 c1 (by omega) h72 hc1
  by_cases h73 : c1 < 9153
  · exact checkAdjChunk_sound ch2A_chk_73 c1 (by omega) h73 hc1
  by_cases h74 : c1 < 9246
  · exact checkAdjChunk_sound ch2A_chk_74 c1 (by omega) h74 hc1
  by_cases h75 : c1 < 9325
  · exact checkAdjChunk_sound ch2A_chk_75 c1 (by omega) h75 hc1
  by_cases h76 : c1 < 9383
  · exact checkAdjChunk_sound ch2A_chk_76 c1 (by omega) h76 hc1
  by_cases h77 : c1 < 9434
  · exact checkAdjChunk_sound ch2A_chk_77 c1 (by omega) h77 hc1
  by_cases h78 : c1 < 9485
  · exact checkAdjChunk_sound ch2A_chk_78 c1 (by omega) h78 hc1
  by_cases h79 : c1 < 9619
  · exact checkAdjChunk_sound ch2A_chk_79 c1 (by omega) h79 hc1
  by_cases h80 : c1 < 9652
  · exact checkAdjChunk_sound ch2A_chk_80 c1 (by omega) h80 hc1
  by_cases h81 : c1 < 9699
  · exact checkAdjChunk_sound ch2A_chk_81 c1 (by omega) h81 hc1
  by_cases h82 : c1 < 9767
  · exact checkAdjChunk_sound ch2A_chk_82 c1 (by omega) h82 hc1
  by_cases h83 : c1 < 9830
  · exact checkAdjChunk_sound ch2A_chk_83 c1 (by omega) h83 hc1
  by_cases h84 : c1 < 9883
  · exact checkAdjChunk_sound ch2A_chk_84 c1 (by omega) h84 hc1
  by_cases h85 : c1 < 9937
  · exact checkAdjChunk_sound ch2A_chk_85 c1 (by omega) h85 hc1
  by_cases h86 : c1 < 10006
  · exact checkAdjChunk_sound ch2A_chk_86 c1 (by omega) h86 hc1
  by_cases h87 : c1 < 10085
  · exact checkAdjChunk_sound ch2A_chk_87 c1 (by omega) h87 hc1
  by_cases h88 : c1 < 10115
  · exact checkAdjChunk_sound ch2A_chk_88 c1 (by omega) h88 hc1
  by_cases h89 : c1 < 10182
  · exact checkAdjChunk_sound ch2A_chk_89 c1 (by omega) h89 hc1
  by_cases h90 : c1 < 10243
  · exact checkAdjChunk_sound ch2A_chk_90 c1 (by omega) h90 hc1
  by_cases h91 : c1 < 10331
  · exact checkAdjChunk_sound ch2A_chk_91 c1 (by omega) h91 hc1
  by_cases h92 : c1 < 10346
  · exact checkAdjChunk_sound ch2A_chk_92 c1 (by omega) h92 hc1
  by_cases h93 : c1 < 10406
  · exact checkAdjChunk_sound ch2A_chk_93 c1 (by omega) h93 hc1
  by_cases h94 : c1 < 10471
  · exact checkAdjChunk_sound ch2A_chk_94 c1 (by omega) h94 hc1
  by_cases h95 : c1 < 10562
  · exact checkAdjChunk_sound ch2A_chk_95 c1 (by omega) h95 hc1
  by_cases h96 : c1 < 10577
  · exact checkAdjChunk_sound ch2A_chk_96 c1 (by omega) h96 hc1
  by_cases h97 : c1 < 10634
  · exact checkAdjChunk_sound ch2A_chk_97 c1 (by omega) h97 hc1
  by_cases h98 : c1 < 10696
  · exact checkAdjChunk_sound ch2A_chk_98 c1 (by omega) h98 hc1
  by_cases h99 : c1 < 10746
  · exact checkAdjChunk_sound ch2A_chk_99 c1 (by omega) h99 hc1
  by_cases h100 : c1 < 10802
  · exact checkAdjChunk_sound ch2A_chk_100 c1 (by omega) h100 hc1
  by_cases h101 : c1 < 10827
  · exact checkAdjChunk_sound ch2A_chk_101 c1 (by omega) h101 hc1
  by_cases h102 : c1 < 10898
  · exact checkAdjChunk_sound ch2A_chk_102 c1 (by omega) h102 hc1
  by_cases h103 : c1 < 10951
  · exact checkAdjChunk_sound ch2A_chk_103 c1 (by omega) h103 hc1
  by_cases h104 : c1 < 11031
  · exact checkAdjChunk_sound ch2A_chk_104 c1 (by omega) h104 hc1
  by_cases h105 : c1 < 11043
  · exact checkAdjChunk_sound ch2A_chk_105 c1 (by omega) h105 hc1
  by_cases h106 : c1 < 11119
  · exact checkAdjChunk_sound ch2A_chk_106 c1 (by omega) h106 hc1
  by_cases h107 : c1 < 11166
  · exact checkAdjChunk_sound ch2A_chk_107 c1 (by omega) h107 hc1
  by_cases h108 : c1 < 11236
  · exact checkAdjChunk_sound ch2A_chk_108 c1 (by omega) h108 hc1
  by_cases h109 : c1 < 11269
  · exact checkAdjChunk_sound ch2A_chk_109 c1 (by omega) h109 hc1
  by_cases h110 : c1 < 11313
  · exact checkAdjChunk_sound ch2A_chk_110 c1 (by omega) h110 hc1
  by_cases h111 : c1 < 11372
  · exact checkAdjChunk_sound ch2A_chk_111 c1 (by omega) h111 hc1
  by_cases h112 : c1 < 11419
  · exact checkAdjChunk_sound ch2A_chk_112 c1 (by omega) h112 hc1
  by_cases h113 : c1 < 11493
  · exact checkAdjChunk_sound ch2A_chk_113 c1 (by omega) h113 hc1
  by_cases h114 : c1 < 11505
  · exact checkAdjChunk_sound ch2A_chk_114 c1 (by omega) h114 hc1
  by_cases h115 : c1 < 11582
  · exact checkAdjChunk_sound ch2A_chk_115 c1 (by omega) h115 hc1
  by_cases h116 : c1 < 11629
  · exact checkAdjChunk_sound ch2A_chk_116 c1 (by omega) h116 hc1
  by_cases h117 : c1 < 11704
  · exact checkAdjChunk_sound ch2A_chk_117 c1 (by omega) h117 hc1
  by_cases h118 : c1 < 11731
  · exact checkAdjChunk_sound ch2A_chk_118 c1 (by omega) h118 hc1
  by_cases h119 : c1 < 11778
  · exact checkAdjChunk_sound ch2A_chk_119 c1 (by omega) h119 hc1
  by_cases h120 : c1 < 11838
  · exact checkAdjChunk_sound ch2A_chk_120 c1 (by omega) h120 hc1
  by_cases h121 : c1 < 11886
  · exact checkAdjChunk_sound ch2A_chk_121 c1 (by omega) h121 hc1
  by_cases h122 : c1 < 11956
  · exact checkAdjChunk_sound ch2A_chk_122 c1 (by omega) h122 hc1
  by_cases h123 : c1 < 11976
  · exact checkAdjChunk_sound ch2A_chk_123 c1 (by omega) h123 hc1
  by_cases h124 : c1 < 12049
  · exact checkAdjChunk_sound ch2A_chk_124 c1 (by omega) h124 hc1
  by_cases h125 : c1 < 12096
  · exact checkAdjChunk_sound ch2A_chk_125 c1 (by omega) h125 hc1
  by_cases h126 : c1 < 12180
  · exact checkAdjChunk_sound ch2A_chk_126 c1 (by omega) h126 hc1
  by_cases h127 : c1 < 12194
  · exact checkAdjChunk_sound ch2A_chk_127 c1 (by omega) h127 hc1
  by_cases h128 : c1 < 12248
  · exact checkAdjChunk_sound ch2A_chk_128 c1 (by omega) h128 hc1
  by_cases h129 : c1 < 12305
  · exact checkAdjChunk_sound ch2A_chk_129 c1 (by omega) h129 hc1
  by_cases h130 : c1 < 12347
  · exact checkAdjChunk_sound ch2A_chk_130 c1 (by omega) h130 hc1
  by_cases h131 : c1 < 12418
  · exact checkAdjChunk_sound ch2A_chk_131 c1 (by omega) h131 hc1
  by_cases h132 : c1 < 12435
  · exact checkAdjChunk_sound ch2A_chk_132 c1 (by omega) h132 hc1
  by_cases h133 : c1 < 12508
  · exact checkAdjChunk_sound ch2A_chk_133 c1 (by omega) h133 hc1
  by_cases h134 : c1 < 12553
  · exact checkAdjChunk_sound ch2A_chk_134 c1 (by omega) h134 hc1
  by_cases h135 : c1 < 12632
  · exact checkAdjChunk_sound ch2A_chk_135 c1 (by omega) h135 hc1
  by_cases h136 : c1 < 12656
  · exact checkAdjChunk_sound ch2A_chk_136 c1 (by omega) h136 hc1
  by_cases h137 : c1 < 12714
  · exact checkAdjChunk_sound ch2A_chk_137 c1 (by omega) h137 hc1
  by_cases h138 : c1 < 12771
  · exact checkAdjChunk_sound ch2A_chk_138 c1 (by omega) h138 hc1
  by_cases h139 : c1 < 12821
  · exact checkAdjChunk_sound ch2A_chk_139 c1 (by omega) h139 hc1
  by_cases h140 : c1 < 12882
  · exact checkAdjChunk_sound ch2A_chk_140 c1 (by omega) h140 hc1
  by_cases h141 : c1 < 12947
  · exact checkAdjChunk_sound ch2A_chk_141 c1 (by omega) h141 hc1
  by_cases h142 : c1 < 13005
  · exact checkAdjChunk_sound ch2A_chk_142 c1 (by omega) h142 hc1
  by_cases h143 : c1 < 13046
  · exact checkAdjChunk_sound ch2A_chk_143 c1 (by omega) h143 hc1
  by_cases h144 : c1 < 13115
  · exact checkAdjChunk_sound ch2A_chk_144 c1 (by omega) h144 hc1
  by_cases h145 : c1 < 13187
  · exact checkAdjChunk_sound ch2A_chk_145 c1 (by omega) h145 hc1
  by_cases h146 : c1 < 13233
  · exact checkAdjChunk_sound ch2A_chk_146 c1 (by omega) h146 hc1
  by_cases h147 : c1 < 13289
  · exact checkAdjChunk_sound ch2A_chk_147 c1 (by omega) h147 hc1
  by_cases h148 : c1 < 13348
  · exact checkAdjChunk_sound ch2A_chk_148 c1 (by omega) h148 hc1
  by_cases h149 : c1 < 13391
  · exact checkAdjChunk_sound ch2A_chk_149 c1 (by omega) h149 hc1
  by_cases h150 : c1 < 13436
  · exact checkAdjChunk_sound ch2A_chk_150 c1 (by omega) h150 hc1
  by_cases h151 : c1 < 13484
  · exact checkAdjChunk_sound ch2A_chk_151 c1 (by omega) h151 hc1
  exact checkAdjChunk_sound ch2A_chk_152 c1 (by omega) hc1 hc1

private lemma ch2A_meta_of_lt {cid : Nat} (hc : cid < ch2A_N) : ch2A_checkNodeMeta cid = true := by
  by_cases h0 : cid < 60
  · exact checkRangeAll_sound ch2A_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 120
  · exact checkRangeAll_sound ch2A_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 180
  · exact checkRangeAll_sound ch2A_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 240
  · exact checkRangeAll_sound ch2A_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 300
  · exact checkRangeAll_sound ch2A_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 360
  · exact checkRangeAll_sound ch2A_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 420
  · exact checkRangeAll_sound ch2A_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 480
  · exact checkRangeAll_sound ch2A_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 540
  · exact checkRangeAll_sound ch2A_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 600
  · exact checkRangeAll_sound ch2A_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 660
  · exact checkRangeAll_sound ch2A_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 720
  · exact checkRangeAll_sound ch2A_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 780
  · exact checkRangeAll_sound ch2A_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 840
  · exact checkRangeAll_sound ch2A_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 900
  · exact checkRangeAll_sound ch2A_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 960
  · exact checkRangeAll_sound ch2A_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1020
  · exact checkRangeAll_sound ch2A_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1080
  · exact checkRangeAll_sound ch2A_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1140
  · exact checkRangeAll_sound ch2A_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1200
  · exact checkRangeAll_sound ch2A_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1260
  · exact checkRangeAll_sound ch2A_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1320
  · exact checkRangeAll_sound ch2A_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1380
  · exact checkRangeAll_sound ch2A_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1440
  · exact checkRangeAll_sound ch2A_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 1500
  · exact checkRangeAll_sound ch2A_meta_chk_24 (by omega) h24
  by_cases h25 : cid < 1560
  · exact checkRangeAll_sound ch2A_meta_chk_25 (by omega) h25
  by_cases h26 : cid < 1620
  · exact checkRangeAll_sound ch2A_meta_chk_26 (by omega) h26
  by_cases h27 : cid < 1680
  · exact checkRangeAll_sound ch2A_meta_chk_27 (by omega) h27
  by_cases h28 : cid < 1740
  · exact checkRangeAll_sound ch2A_meta_chk_28 (by omega) h28
  by_cases h29 : cid < 1800
  · exact checkRangeAll_sound ch2A_meta_chk_29 (by omega) h29
  by_cases h30 : cid < 1860
  · exact checkRangeAll_sound ch2A_meta_chk_30 (by omega) h30
  by_cases h31 : cid < 1920
  · exact checkRangeAll_sound ch2A_meta_chk_31 (by omega) h31
  by_cases h32 : cid < 1980
  · exact checkRangeAll_sound ch2A_meta_chk_32 (by omega) h32
  by_cases h33 : cid < 2040
  · exact checkRangeAll_sound ch2A_meta_chk_33 (by omega) h33
  by_cases h34 : cid < 2100
  · exact checkRangeAll_sound ch2A_meta_chk_34 (by omega) h34
  by_cases h35 : cid < 2160
  · exact checkRangeAll_sound ch2A_meta_chk_35 (by omega) h35
  by_cases h36 : cid < 2220
  · exact checkRangeAll_sound ch2A_meta_chk_36 (by omega) h36
  by_cases h37 : cid < 2280
  · exact checkRangeAll_sound ch2A_meta_chk_37 (by omega) h37
  by_cases h38 : cid < 2340
  · exact checkRangeAll_sound ch2A_meta_chk_38 (by omega) h38
  by_cases h39 : cid < 2400
  · exact checkRangeAll_sound ch2A_meta_chk_39 (by omega) h39
  by_cases h40 : cid < 2460
  · exact checkRangeAll_sound ch2A_meta_chk_40 (by omega) h40
  by_cases h41 : cid < 2520
  · exact checkRangeAll_sound ch2A_meta_chk_41 (by omega) h41
  by_cases h42 : cid < 2580
  · exact checkRangeAll_sound ch2A_meta_chk_42 (by omega) h42
  by_cases h43 : cid < 2640
  · exact checkRangeAll_sound ch2A_meta_chk_43 (by omega) h43
  by_cases h44 : cid < 2700
  · exact checkRangeAll_sound ch2A_meta_chk_44 (by omega) h44
  by_cases h45 : cid < 2760
  · exact checkRangeAll_sound ch2A_meta_chk_45 (by omega) h45
  by_cases h46 : cid < 2820
  · exact checkRangeAll_sound ch2A_meta_chk_46 (by omega) h46
  by_cases h47 : cid < 2880
  · exact checkRangeAll_sound ch2A_meta_chk_47 (by omega) h47
  by_cases h48 : cid < 2940
  · exact checkRangeAll_sound ch2A_meta_chk_48 (by omega) h48
  by_cases h49 : cid < 3000
  · exact checkRangeAll_sound ch2A_meta_chk_49 (by omega) h49
  by_cases h50 : cid < 3060
  · exact checkRangeAll_sound ch2A_meta_chk_50 (by omega) h50
  by_cases h51 : cid < 3120
  · exact checkRangeAll_sound ch2A_meta_chk_51 (by omega) h51
  by_cases h52 : cid < 3180
  · exact checkRangeAll_sound ch2A_meta_chk_52 (by omega) h52
  by_cases h53 : cid < 3240
  · exact checkRangeAll_sound ch2A_meta_chk_53 (by omega) h53
  by_cases h54 : cid < 3300
  · exact checkRangeAll_sound ch2A_meta_chk_54 (by omega) h54
  by_cases h55 : cid < 3360
  · exact checkRangeAll_sound ch2A_meta_chk_55 (by omega) h55
  by_cases h56 : cid < 3420
  · exact checkRangeAll_sound ch2A_meta_chk_56 (by omega) h56
  by_cases h57 : cid < 3480
  · exact checkRangeAll_sound ch2A_meta_chk_57 (by omega) h57
  by_cases h58 : cid < 3540
  · exact checkRangeAll_sound ch2A_meta_chk_58 (by omega) h58
  by_cases h59 : cid < 3600
  · exact checkRangeAll_sound ch2A_meta_chk_59 (by omega) h59
  by_cases h60 : cid < 3660
  · exact checkRangeAll_sound ch2A_meta_chk_60 (by omega) h60
  by_cases h61 : cid < 3720
  · exact checkRangeAll_sound ch2A_meta_chk_61 (by omega) h61
  by_cases h62 : cid < 3780
  · exact checkRangeAll_sound ch2A_meta_chk_62 (by omega) h62
  by_cases h63 : cid < 3840
  · exact checkRangeAll_sound ch2A_meta_chk_63 (by omega) h63
  by_cases h64 : cid < 3900
  · exact checkRangeAll_sound ch2A_meta_chk_64 (by omega) h64
  by_cases h65 : cid < 3960
  · exact checkRangeAll_sound ch2A_meta_chk_65 (by omega) h65
  by_cases h66 : cid < 4020
  · exact checkRangeAll_sound ch2A_meta_chk_66 (by omega) h66
  by_cases h67 : cid < 4080
  · exact checkRangeAll_sound ch2A_meta_chk_67 (by omega) h67
  by_cases h68 : cid < 4140
  · exact checkRangeAll_sound ch2A_meta_chk_68 (by omega) h68
  by_cases h69 : cid < 4200
  · exact checkRangeAll_sound ch2A_meta_chk_69 (by omega) h69
  by_cases h70 : cid < 4260
  · exact checkRangeAll_sound ch2A_meta_chk_70 (by omega) h70
  by_cases h71 : cid < 4320
  · exact checkRangeAll_sound ch2A_meta_chk_71 (by omega) h71
  by_cases h72 : cid < 4380
  · exact checkRangeAll_sound ch2A_meta_chk_72 (by omega) h72
  by_cases h73 : cid < 4440
  · exact checkRangeAll_sound ch2A_meta_chk_73 (by omega) h73
  by_cases h74 : cid < 4500
  · exact checkRangeAll_sound ch2A_meta_chk_74 (by omega) h74
  by_cases h75 : cid < 4560
  · exact checkRangeAll_sound ch2A_meta_chk_75 (by omega) h75
  by_cases h76 : cid < 4620
  · exact checkRangeAll_sound ch2A_meta_chk_76 (by omega) h76
  by_cases h77 : cid < 4680
  · exact checkRangeAll_sound ch2A_meta_chk_77 (by omega) h77
  by_cases h78 : cid < 4740
  · exact checkRangeAll_sound ch2A_meta_chk_78 (by omega) h78
  by_cases h79 : cid < 4800
  · exact checkRangeAll_sound ch2A_meta_chk_79 (by omega) h79
  by_cases h80 : cid < 4860
  · exact checkRangeAll_sound ch2A_meta_chk_80 (by omega) h80
  by_cases h81 : cid < 4920
  · exact checkRangeAll_sound ch2A_meta_chk_81 (by omega) h81
  by_cases h82 : cid < 4980
  · exact checkRangeAll_sound ch2A_meta_chk_82 (by omega) h82
  by_cases h83 : cid < 5040
  · exact checkRangeAll_sound ch2A_meta_chk_83 (by omega) h83
  by_cases h84 : cid < 5100
  · exact checkRangeAll_sound ch2A_meta_chk_84 (by omega) h84
  by_cases h85 : cid < 5160
  · exact checkRangeAll_sound ch2A_meta_chk_85 (by omega) h85
  by_cases h86 : cid < 5220
  · exact checkRangeAll_sound ch2A_meta_chk_86 (by omega) h86
  by_cases h87 : cid < 5280
  · exact checkRangeAll_sound ch2A_meta_chk_87 (by omega) h87
  by_cases h88 : cid < 5340
  · exact checkRangeAll_sound ch2A_meta_chk_88 (by omega) h88
  by_cases h89 : cid < 5400
  · exact checkRangeAll_sound ch2A_meta_chk_89 (by omega) h89
  by_cases h90 : cid < 5460
  · exact checkRangeAll_sound ch2A_meta_chk_90 (by omega) h90
  by_cases h91 : cid < 5520
  · exact checkRangeAll_sound ch2A_meta_chk_91 (by omega) h91
  by_cases h92 : cid < 5580
  · exact checkRangeAll_sound ch2A_meta_chk_92 (by omega) h92
  by_cases h93 : cid < 5640
  · exact checkRangeAll_sound ch2A_meta_chk_93 (by omega) h93
  by_cases h94 : cid < 5700
  · exact checkRangeAll_sound ch2A_meta_chk_94 (by omega) h94
  by_cases h95 : cid < 5760
  · exact checkRangeAll_sound ch2A_meta_chk_95 (by omega) h95
  by_cases h96 : cid < 5820
  · exact checkRangeAll_sound ch2A_meta_chk_96 (by omega) h96
  by_cases h97 : cid < 5880
  · exact checkRangeAll_sound ch2A_meta_chk_97 (by omega) h97
  by_cases h98 : cid < 5940
  · exact checkRangeAll_sound ch2A_meta_chk_98 (by omega) h98
  by_cases h99 : cid < 6000
  · exact checkRangeAll_sound ch2A_meta_chk_99 (by omega) h99
  by_cases h100 : cid < 6060
  · exact checkRangeAll_sound ch2A_meta_chk_100 (by omega) h100
  by_cases h101 : cid < 6120
  · exact checkRangeAll_sound ch2A_meta_chk_101 (by omega) h101
  by_cases h102 : cid < 6180
  · exact checkRangeAll_sound ch2A_meta_chk_102 (by omega) h102
  by_cases h103 : cid < 6240
  · exact checkRangeAll_sound ch2A_meta_chk_103 (by omega) h103
  by_cases h104 : cid < 6300
  · exact checkRangeAll_sound ch2A_meta_chk_104 (by omega) h104
  by_cases h105 : cid < 6360
  · exact checkRangeAll_sound ch2A_meta_chk_105 (by omega) h105
  by_cases h106 : cid < 6420
  · exact checkRangeAll_sound ch2A_meta_chk_106 (by omega) h106
  by_cases h107 : cid < 6480
  · exact checkRangeAll_sound ch2A_meta_chk_107 (by omega) h107
  by_cases h108 : cid < 6540
  · exact checkRangeAll_sound ch2A_meta_chk_108 (by omega) h108
  by_cases h109 : cid < 6600
  · exact checkRangeAll_sound ch2A_meta_chk_109 (by omega) h109
  by_cases h110 : cid < 6660
  · exact checkRangeAll_sound ch2A_meta_chk_110 (by omega) h110
  by_cases h111 : cid < 6720
  · exact checkRangeAll_sound ch2A_meta_chk_111 (by omega) h111
  by_cases h112 : cid < 6780
  · exact checkRangeAll_sound ch2A_meta_chk_112 (by omega) h112
  by_cases h113 : cid < 6840
  · exact checkRangeAll_sound ch2A_meta_chk_113 (by omega) h113
  by_cases h114 : cid < 6900
  · exact checkRangeAll_sound ch2A_meta_chk_114 (by omega) h114
  by_cases h115 : cid < 6960
  · exact checkRangeAll_sound ch2A_meta_chk_115 (by omega) h115
  by_cases h116 : cid < 7020
  · exact checkRangeAll_sound ch2A_meta_chk_116 (by omega) h116
  by_cases h117 : cid < 7080
  · exact checkRangeAll_sound ch2A_meta_chk_117 (by omega) h117
  by_cases h118 : cid < 7140
  · exact checkRangeAll_sound ch2A_meta_chk_118 (by omega) h118
  by_cases h119 : cid < 7200
  · exact checkRangeAll_sound ch2A_meta_chk_119 (by omega) h119
  by_cases h120 : cid < 7260
  · exact checkRangeAll_sound ch2A_meta_chk_120 (by omega) h120
  by_cases h121 : cid < 7320
  · exact checkRangeAll_sound ch2A_meta_chk_121 (by omega) h121
  by_cases h122 : cid < 7380
  · exact checkRangeAll_sound ch2A_meta_chk_122 (by omega) h122
  by_cases h123 : cid < 7440
  · exact checkRangeAll_sound ch2A_meta_chk_123 (by omega) h123
  by_cases h124 : cid < 7500
  · exact checkRangeAll_sound ch2A_meta_chk_124 (by omega) h124
  by_cases h125 : cid < 7560
  · exact checkRangeAll_sound ch2A_meta_chk_125 (by omega) h125
  by_cases h126 : cid < 7620
  · exact checkRangeAll_sound ch2A_meta_chk_126 (by omega) h126
  by_cases h127 : cid < 7680
  · exact checkRangeAll_sound ch2A_meta_chk_127 (by omega) h127
  by_cases h128 : cid < 7740
  · exact checkRangeAll_sound ch2A_meta_chk_128 (by omega) h128
  by_cases h129 : cid < 7800
  · exact checkRangeAll_sound ch2A_meta_chk_129 (by omega) h129
  by_cases h130 : cid < 7860
  · exact checkRangeAll_sound ch2A_meta_chk_130 (by omega) h130
  by_cases h131 : cid < 7920
  · exact checkRangeAll_sound ch2A_meta_chk_131 (by omega) h131
  by_cases h132 : cid < 7980
  · exact checkRangeAll_sound ch2A_meta_chk_132 (by omega) h132
  by_cases h133 : cid < 8040
  · exact checkRangeAll_sound ch2A_meta_chk_133 (by omega) h133
  by_cases h134 : cid < 8100
  · exact checkRangeAll_sound ch2A_meta_chk_134 (by omega) h134
  by_cases h135 : cid < 8160
  · exact checkRangeAll_sound ch2A_meta_chk_135 (by omega) h135
  by_cases h136 : cid < 8220
  · exact checkRangeAll_sound ch2A_meta_chk_136 (by omega) h136
  by_cases h137 : cid < 8280
  · exact checkRangeAll_sound ch2A_meta_chk_137 (by omega) h137
  by_cases h138 : cid < 8340
  · exact checkRangeAll_sound ch2A_meta_chk_138 (by omega) h138
  by_cases h139 : cid < 8400
  · exact checkRangeAll_sound ch2A_meta_chk_139 (by omega) h139
  by_cases h140 : cid < 8460
  · exact checkRangeAll_sound ch2A_meta_chk_140 (by omega) h140
  by_cases h141 : cid < 8520
  · exact checkRangeAll_sound ch2A_meta_chk_141 (by omega) h141
  by_cases h142 : cid < 8580
  · exact checkRangeAll_sound ch2A_meta_chk_142 (by omega) h142
  by_cases h143 : cid < 8640
  · exact checkRangeAll_sound ch2A_meta_chk_143 (by omega) h143
  by_cases h144 : cid < 8700
  · exact checkRangeAll_sound ch2A_meta_chk_144 (by omega) h144
  by_cases h145 : cid < 8760
  · exact checkRangeAll_sound ch2A_meta_chk_145 (by omega) h145
  by_cases h146 : cid < 8820
  · exact checkRangeAll_sound ch2A_meta_chk_146 (by omega) h146
  by_cases h147 : cid < 8880
  · exact checkRangeAll_sound ch2A_meta_chk_147 (by omega) h147
  by_cases h148 : cid < 8940
  · exact checkRangeAll_sound ch2A_meta_chk_148 (by omega) h148
  by_cases h149 : cid < 9000
  · exact checkRangeAll_sound ch2A_meta_chk_149 (by omega) h149
  by_cases h150 : cid < 9060
  · exact checkRangeAll_sound ch2A_meta_chk_150 (by omega) h150
  by_cases h151 : cid < 9120
  · exact checkRangeAll_sound ch2A_meta_chk_151 (by omega) h151
  by_cases h152 : cid < 9180
  · exact checkRangeAll_sound ch2A_meta_chk_152 (by omega) h152
  by_cases h153 : cid < 9240
  · exact checkRangeAll_sound ch2A_meta_chk_153 (by omega) h153
  by_cases h154 : cid < 9300
  · exact checkRangeAll_sound ch2A_meta_chk_154 (by omega) h154
  by_cases h155 : cid < 9360
  · exact checkRangeAll_sound ch2A_meta_chk_155 (by omega) h155
  by_cases h156 : cid < 9420
  · exact checkRangeAll_sound ch2A_meta_chk_156 (by omega) h156
  by_cases h157 : cid < 9480
  · exact checkRangeAll_sound ch2A_meta_chk_157 (by omega) h157
  by_cases h158 : cid < 9540
  · exact checkRangeAll_sound ch2A_meta_chk_158 (by omega) h158
  by_cases h159 : cid < 9600
  · exact checkRangeAll_sound ch2A_meta_chk_159 (by omega) h159
  by_cases h160 : cid < 9660
  · exact checkRangeAll_sound ch2A_meta_chk_160 (by omega) h160
  by_cases h161 : cid < 9720
  · exact checkRangeAll_sound ch2A_meta_chk_161 (by omega) h161
  by_cases h162 : cid < 9780
  · exact checkRangeAll_sound ch2A_meta_chk_162 (by omega) h162
  by_cases h163 : cid < 9840
  · exact checkRangeAll_sound ch2A_meta_chk_163 (by omega) h163
  by_cases h164 : cid < 9900
  · exact checkRangeAll_sound ch2A_meta_chk_164 (by omega) h164
  by_cases h165 : cid < 9960
  · exact checkRangeAll_sound ch2A_meta_chk_165 (by omega) h165
  by_cases h166 : cid < 10020
  · exact checkRangeAll_sound ch2A_meta_chk_166 (by omega) h166
  by_cases h167 : cid < 10080
  · exact checkRangeAll_sound ch2A_meta_chk_167 (by omega) h167
  by_cases h168 : cid < 10140
  · exact checkRangeAll_sound ch2A_meta_chk_168 (by omega) h168
  by_cases h169 : cid < 10200
  · exact checkRangeAll_sound ch2A_meta_chk_169 (by omega) h169
  by_cases h170 : cid < 10260
  · exact checkRangeAll_sound ch2A_meta_chk_170 (by omega) h170
  by_cases h171 : cid < 10320
  · exact checkRangeAll_sound ch2A_meta_chk_171 (by omega) h171
  by_cases h172 : cid < 10380
  · exact checkRangeAll_sound ch2A_meta_chk_172 (by omega) h172
  by_cases h173 : cid < 10440
  · exact checkRangeAll_sound ch2A_meta_chk_173 (by omega) h173
  by_cases h174 : cid < 10500
  · exact checkRangeAll_sound ch2A_meta_chk_174 (by omega) h174
  by_cases h175 : cid < 10560
  · exact checkRangeAll_sound ch2A_meta_chk_175 (by omega) h175
  by_cases h176 : cid < 10620
  · exact checkRangeAll_sound ch2A_meta_chk_176 (by omega) h176
  by_cases h177 : cid < 10680
  · exact checkRangeAll_sound ch2A_meta_chk_177 (by omega) h177
  by_cases h178 : cid < 10740
  · exact checkRangeAll_sound ch2A_meta_chk_178 (by omega) h178
  by_cases h179 : cid < 10800
  · exact checkRangeAll_sound ch2A_meta_chk_179 (by omega) h179
  by_cases h180 : cid < 10860
  · exact checkRangeAll_sound ch2A_meta_chk_180 (by omega) h180
  by_cases h181 : cid < 10920
  · exact checkRangeAll_sound ch2A_meta_chk_181 (by omega) h181
  by_cases h182 : cid < 10980
  · exact checkRangeAll_sound ch2A_meta_chk_182 (by omega) h182
  by_cases h183 : cid < 11040
  · exact checkRangeAll_sound ch2A_meta_chk_183 (by omega) h183
  by_cases h184 : cid < 11100
  · exact checkRangeAll_sound ch2A_meta_chk_184 (by omega) h184
  by_cases h185 : cid < 11160
  · exact checkRangeAll_sound ch2A_meta_chk_185 (by omega) h185
  by_cases h186 : cid < 11220
  · exact checkRangeAll_sound ch2A_meta_chk_186 (by omega) h186
  by_cases h187 : cid < 11280
  · exact checkRangeAll_sound ch2A_meta_chk_187 (by omega) h187
  by_cases h188 : cid < 11340
  · exact checkRangeAll_sound ch2A_meta_chk_188 (by omega) h188
  by_cases h189 : cid < 11400
  · exact checkRangeAll_sound ch2A_meta_chk_189 (by omega) h189
  by_cases h190 : cid < 11460
  · exact checkRangeAll_sound ch2A_meta_chk_190 (by omega) h190
  by_cases h191 : cid < 11520
  · exact checkRangeAll_sound ch2A_meta_chk_191 (by omega) h191
  by_cases h192 : cid < 11580
  · exact checkRangeAll_sound ch2A_meta_chk_192 (by omega) h192
  by_cases h193 : cid < 11640
  · exact checkRangeAll_sound ch2A_meta_chk_193 (by omega) h193
  by_cases h194 : cid < 11700
  · exact checkRangeAll_sound ch2A_meta_chk_194 (by omega) h194
  by_cases h195 : cid < 11760
  · exact checkRangeAll_sound ch2A_meta_chk_195 (by omega) h195
  by_cases h196 : cid < 11820
  · exact checkRangeAll_sound ch2A_meta_chk_196 (by omega) h196
  by_cases h197 : cid < 11880
  · exact checkRangeAll_sound ch2A_meta_chk_197 (by omega) h197
  by_cases h198 : cid < 11940
  · exact checkRangeAll_sound ch2A_meta_chk_198 (by omega) h198
  by_cases h199 : cid < 12000
  · exact checkRangeAll_sound ch2A_meta_chk_199 (by omega) h199
  by_cases h200 : cid < 12060
  · exact checkRangeAll_sound ch2A_meta_chk_200 (by omega) h200
  by_cases h201 : cid < 12120
  · exact checkRangeAll_sound ch2A_meta_chk_201 (by omega) h201
  by_cases h202 : cid < 12180
  · exact checkRangeAll_sound ch2A_meta_chk_202 (by omega) h202
  by_cases h203 : cid < 12240
  · exact checkRangeAll_sound ch2A_meta_chk_203 (by omega) h203
  by_cases h204 : cid < 12300
  · exact checkRangeAll_sound ch2A_meta_chk_204 (by omega) h204
  by_cases h205 : cid < 12360
  · exact checkRangeAll_sound ch2A_meta_chk_205 (by omega) h205
  by_cases h206 : cid < 12420
  · exact checkRangeAll_sound ch2A_meta_chk_206 (by omega) h206
  by_cases h207 : cid < 12480
  · exact checkRangeAll_sound ch2A_meta_chk_207 (by omega) h207
  by_cases h208 : cid < 12540
  · exact checkRangeAll_sound ch2A_meta_chk_208 (by omega) h208
  by_cases h209 : cid < 12600
  · exact checkRangeAll_sound ch2A_meta_chk_209 (by omega) h209
  by_cases h210 : cid < 12660
  · exact checkRangeAll_sound ch2A_meta_chk_210 (by omega) h210
  by_cases h211 : cid < 12720
  · exact checkRangeAll_sound ch2A_meta_chk_211 (by omega) h211
  by_cases h212 : cid < 12780
  · exact checkRangeAll_sound ch2A_meta_chk_212 (by omega) h212
  by_cases h213 : cid < 12840
  · exact checkRangeAll_sound ch2A_meta_chk_213 (by omega) h213
  by_cases h214 : cid < 12900
  · exact checkRangeAll_sound ch2A_meta_chk_214 (by omega) h214
  by_cases h215 : cid < 12960
  · exact checkRangeAll_sound ch2A_meta_chk_215 (by omega) h215
  by_cases h216 : cid < 13020
  · exact checkRangeAll_sound ch2A_meta_chk_216 (by omega) h216
  by_cases h217 : cid < 13080
  · exact checkRangeAll_sound ch2A_meta_chk_217 (by omega) h217
  by_cases h218 : cid < 13140
  · exact checkRangeAll_sound ch2A_meta_chk_218 (by omega) h218
  by_cases h219 : cid < 13200
  · exact checkRangeAll_sound ch2A_meta_chk_219 (by omega) h219
  by_cases h220 : cid < 13260
  · exact checkRangeAll_sound ch2A_meta_chk_220 (by omega) h220
  by_cases h221 : cid < 13320
  · exact checkRangeAll_sound ch2A_meta_chk_221 (by omega) h221
  by_cases h222 : cid < 13380
  · exact checkRangeAll_sound ch2A_meta_chk_222 (by omega) h222
  by_cases h223 : cid < 13440
  · exact checkRangeAll_sound ch2A_meta_chk_223 (by omega) h223
  exact checkRangeAll_sound ch2A_meta_chk_224 (by omega) hc

private lemma ch2A_rawCode_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {a1 a2 : Nat}
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hc1 : Cap2CntInv s1) (hc2 : Cap2CntInv s2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (ha1 : a1 < 3) (ha2 : a2 < 3)
    (heq : ch2A_rawCode k1 s1 a1 = ch2A_rawCode k2 s2 a2) : k1 = k2 ∧ s1 = s2 ∧ a1 = a2 := by
  unfold ch2A_rawCode at heq; dsimp only at heq
  have h1 := colIdx6_lt5 hpp1; have h2 := colIdx6_lt5 hpp2
  have h3 := colIdx6_lt5 hp1; have h4 := colIdx6_lt5 hp2
  have hcnt1 := cap2CntIdx_lt s1; have hcnt2 := cap2CntIdx_lt s2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  have har1 := s1.atR.isLt; have har2 := s2.atR.isLt
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  set bl1 : Nat := if s1.leftBusy then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases s1.leftBusy <;> decide
  set bl2 : Nat := if s2.leftBusy then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases s2.leftBusy <;> decide
  set ba1 : Nat := (min s1.age 2 + 1).toNat; have hba1 : ba1 < 4 := by omega
  set ba2 : Nat := (min s2.age 2 + 1).toNat; have hba2 : ba2 < 4 := by omega
  have hk : k1 = k2 := by omega
  have hpp_eq := colIdx6_inj (show colIdx6 s1.prevPrev = colIdx6 s2.prevPrev by omega)
  have hp_eq := colIdx6_inj (show colIdx6 s1.prev = colIdx6 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hcnt : cap2CntIdx s1 = cap2CntIdx s2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  have ha : a1 = a2 := by omega
  obtain ⟨hrc, hrt, hh6⟩ := cap2CntIdx_inj hc1 hc2 hcnt
  have hm : s1.merged = s2.merged := by cases hm1 : s1.merged <;> cases hm2 : s2.merged <;> simp_all [bm1, bm2]
  have hrn : s1.reqNext = s2.reqNext := by cases hr1 : s1.reqNext <;> cases hr2 : s2.reqNext <;> simp_all [br1, br2]
  have hlb : s1.leftBusy = s2.leftBusy := by cases hl1 : s1.leftBusy <;> cases hl2 : s2.leftBusy <;> simp_all [bl1, bl2]
  rcases s1 with ⟨a1',b1',c1',d1',e1',f1',g1',h1',i1',j1',k1'⟩
  rcases s2 with ⟨a2',b2',c2',d2',e2',f2',g2',h2',i2',j2',k2'⟩
  dsimp only at hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  subst hk ha hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl⟩

private lemma ch2A_decode_state {k : Nat} {s : FrozenState} {aux : Nat}
    (hlt : ch2A_ctrl k s aux < ch2A_N) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) :
    let cid := ch2A_ctrl k s aux
    ch2A_normKe k s aux = ch2A_keffOf.get cid ∧
    ch2A_normState k s aux = ch2A_fsOf.get cid ∧
    ch2A_normAux k s aux = ch2A_auxOf.get cid := by
  unfold ch2A_ctrl at hlt
  by_cases h3 : s.prevPrev = .st3 ∨ s.prev = .st3
  · simp [h3] at hlt
  · simp only [h3, ↓reduceIte] at hlt
    have hpp : s.prevPrev ≠ .st3 := fun h => h3 (Or.inl h)
    have hq : s.prev ≠ .st3 := fun h => h3 (Or.inr h)
    set cid := bsearchT16 ch2A_codeOf ch2A_N (ch2A_code k s aux)
    have hcid_eq : ch2A_ctrl k s aux = cid := by unfold ch2A_ctrl; simp [h3, cid]
    dsimp only; rw [hcid_eq]
    have hinv := bsearchT16_sound hlt
    have hmeta := ch2A_meta_of_lt hlt
    unfold ch2A_checkNodeMeta at hmeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmeta
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_le, hpp'⟩, hp'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, hax'⟩, _⟩, _⟩, _⟩, _⟩, hceq'⟩, _⟩, _⟩ := hmeta
    have hcnt' := cap2CntInv_of_bool hcntb'
    have hcd_eq : ch2A_rawCode (ch2A_normKe k s aux) (ch2A_normState k s aux) (ch2A_normAux k s aux) =
        ch2A_rawCode (ch2A_keffOf.get cid) (ch2A_fsOf.get cid) (ch2A_auxOf.get cid) := by
      rw [Nat.eq_of_beq_eq_true hceq', hinv]; rfl
    have hsn_pp : (ch2A_normState k s aux).prevPrev ≠ .st3 := by unfold ch2A_normState; split_ifs <;> exact hpp
    have hsn_p : (ch2A_normState k s aux).prev ≠ .st3 := by unfold ch2A_normState; split_ifs <;> exact hq
    have hsn_cnt : Cap2CntInv (ch2A_normState k s aux) := by unfold ch2A_normState; split_ifs <;> exact hcnt
    have hsn_ag : -1 ≤ (ch2A_normState k s aux).age ∧ (ch2A_normState k s aux).age ≤ 2 := by
      unfold ch2A_normState; split_ifs <;> simp [stripLB, capAge] <;> omega
    have hsn_ax : ch2A_normAux k s aux < 3 := by unfold ch2A_normAux; split_ifs <;> omega
    exact ch2A_rawCode_inj hsn_pp hpp' hsn_p hp' hsn_cnt hcnt' hsn_ag ⟨haglo', haghi'⟩ hsn_ax hax' hcd_eq

theorem ch2A_init_dom (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    ch2A_ctrl 0 (frozenInit c1) 0 < ch2A_N ∧
    poolLeBool DP10.leBool (ch2A_table.poolAt (ch2A_ctrl 0 (frozenInit c1) 0))
      (poolInitRunFromFrontier false false c1.hasL c1.qExt
        (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
  cases c1 with
  | st1L => exact absurd rfl h1
  | st3 => exact absurd rfl h3
  | st2 =>
    refine ⟨by decide, ?_⟩; rw [ch2A_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1R =>
    refine ⟨by decide, ?_⟩; rw [ch2A_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1X =>
    refine ⟨by decide, ?_⟩; rw [ch2A_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st0 =>
    refine ⟨by decide, ?_⟩; rw [ch2A_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)

private lemma frozenTransitions2_total_mono {s s' : FrozenState} {k : Nat} {c : V10ColState} {b : FrozenBranch}
    (htr : (b, s') ∈ frozenTransitions 2 s k c) : s.total ≤ s'.total := by
  unfold frozenTransitions at htr; split_ifs at htr
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
    obtain ⟨b0, ⟨_, hbud⟩, hpair⟩ := htr
    have hs' : s' = frozenNormalize 2 (frozenAdvance s k c b0) := (Prod.mk.inj hpair).2.symm
    rw [hs', frozenNormalize_total 2 _ (by omega)]
    unfold frozenAdvance FrozenState.total
    by_cases hc0 : c = .st0
    · simp [hc0, runDefect]
    · simp only [hc0, ↓reduceIte]
      have hmono : runDefect s.rTele s.has60 ≤ runDefect (s.rTele + b0.addTele) (s.has60 || b0.set60) := by
        unfold runDefect; cases s.has60 <;> cases b0.set60 <;> simp <;> omega
      omega
  · simp at htr

private lemma frozenTransitions2_busy_mono {s s' : FrozenState} {k : Nat} {c : V10ColState} {b : FrozenBranch}
    (hb : s.leftBusy = true) (htr : (b, s') ∈ frozenTransitions 2 s k c) : s'.leftBusy = true := by
  unfold frozenTransitions at htr; split_ifs at htr
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
    obtain ⟨b0, ⟨hmem, _⟩, hpair⟩ := htr
    have hs' : s' = frozenNormalize 2 (frozenAdvance s k c b0) := (Prod.mk.inj hpair).2.symm
    rw [hs', frozenNormalize_busy]; unfold frozenAdvance; dsimp
    have he : (frozenEntry s k c).busy = true := frozenEntry_busy k c hb
    unfold frozenBranches at hmem; dsimp only at hmem
    split_ifs at hmem <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    all_goals rcases hmem with rfl | rfl | rfl <;> simp [he]
  · simp at htr

theorem ch2A_step_mem {k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} {aux : Nat}
    (hlt : ch2A_ctrl k s aux < ch2A_N) (hc : c ≠ .st3)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3)
    (htr : (b, s') ∈ frozenTransitions 2 s (k + 2) c) :
    let aux' := ch2A_nextAux k s s' c b aux
    ch2A_ctrl (k + 1) s' aux' < ch2A_N ∧
    (Cap2CntInv s' ∧ -1 ≤ s'.age ∧ aux' < 3) ∧
    (ch2A_ctrl k s aux, ch2A_ctrl (k + 1) s' aux', b.params s c) ∈ ch2A_table.edges := by
  obtain ⟨hk_eq, hs_eq, hax_eq⟩ := ch2A_decode_state hlt hcnt hag haux
  set cid := ch2A_ctrl k s aux
  have hmeta := ch2A_meta_of_lt hlt
  unfold ch2A_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.2
  obtain ⟨hcnt', htot'⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  have haux' : ch2A_nextAux k s s' c b aux < 3 := by unfold ch2A_nextAux; dsimp only; split_ifs <;> omega
  by_cases hcyc : ch2A_goCyc k s aux = true
  · -- Cyclic step (`goCyc = true`): use `stripLB_lift`!
    have hke : ch2A_keffOf.get cid = 40 := by rw [← hk_eq]; unfold ch2A_normKe; simp [hcyc]
    have hsn_eq : stripLB s = ch2A_fsOf.get cid := by rw [← hs_eq]; unfold ch2A_normState; simp [hcyc]
    have hge23 : 23 ≤ k := by
      unfold ch2A_goCyc at hcyc; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcyc
      rcases hcyc with (h | h) | h <;> omega
    have hcyc' : ch2A_goCyc (k + 1) s' (ch2A_nextAux k s s' c b aux) = true := by
      unfold ch2A_goCyc at hcyc ⊢; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcyc ⊢
      rcases hcyc with (h40 | ⟨h23, hlb⟩) | ⟨⟨h37, ht2⟩, ha0⟩
      · left; left; omega
      · left; right; exact ⟨by omega, frozenTransitions2_busy_mono hlb htr⟩
      · right; have hmono := frozenTransitions2_total_mono htr
        have ht2' : s'.total = 2 := by omega
        refine ⟨⟨by omega, ht2'⟩, ?_⟩; unfold ch2A_nextAux; dsimp only; simp [ht2', ht2, ha0]
    obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 2 (ch2A_fsOf.get cid) (ch2A_keffOf.get cid + 2) c := by
      rw [hke, ← hsn_eq]
      rw [frozenTransitions_ge5 2 (stripLB s) (k + 2) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 2 (stripLB s) 42 (by omega) c]; exact htr_sl
    have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : ch2A_ctrl (k + 1) s' (ch2A_nextAux k s s' c b aux) =
        ch2A_ctrl (ch2A_keffOf.get cid + 1) s'' (ch2A_nextAux (ch2A_keffOf.get cid) (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) := by
      rw [hke]; unfold ch2A_ctrl ch2A_code ch2A_normKe ch2A_normState ch2A_normAux
      have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
        have h1' : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
        have h2' : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
        rw [h1', h2']
      have hcyc'' : ch2A_goCyc (40 + 1) s'' (ch2A_nextAux 40 (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) = true := by
        unfold ch2A_goCyc; simp
      by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
      · simp [h3, hpp3.mp h3]
      · simp only [h3, hpp3.not.mp h3, ↓reduceIte, hcyc', hcyc'', hsl_eq]
    have hlt2 := hctrl_eq ▸ h2.1
    refine ⟨hlt2, ⟨hcnt', hage', haux'⟩, ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa only [← hsn_eq, hpar_eq] using h2.2)
  · -- Non-cyclic prefix step (`goCyc = false`): use `capAge_lift`!
    have hke : ch2A_keffOf.get cid = k := by rw [← hk_eq]; unfold ch2A_normKe; simp [hcyc]
    have hsn_eq : capAge s = ch2A_fsOf.get cid := by rw [← hs_eq]; unfold ch2A_normState; simp [hcyc]
    obtain ⟨b', s'', htr_ca, hpar_eq, hbud_eq, hca_eq⟩ := frozenTransitions_capAge_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 2 (ch2A_fsOf.get cid) (ch2A_keffOf.get cid + 2) c := by
      rw [hke, ← hsn_eq]; exact htr_ca
    have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have htot'' : s''.total = s'.total := by
      have := congrArg FrozenState.total hca_eq; simpa only [capAge_total] using this
    have hlb'' : s''.leftBusy = s'.leftBusy := by
      simpa [capAge] using congrArg FrozenState.leftBusy hca_eq
    have hsl_eq : stripLB s'' = stripLB s' := by
      rcases s' with ⟨a1,b1,c1,d1,e1,f1,g1,h1',ox1,ag1,ar1⟩
      rcases s'' with ⟨a2,b2,c2,d2,e2,f2,g2,h2',ox2,ag2,ar2⟩
      unfold capAge at hca_eq; injection hca_eq with e1' e2' e3' e4' e5' e6' e7' e8' e9' e10' e11'
      subst e1' e2' e3' e4' e5' e6' e7' e8' e9' e11'; unfold stripLB; simp [e10']
    have hax_eq_step : ch2A_normAux (k + 1) s' (ch2A_nextAux k s s' c b aux) =
        ch2A_normAux (k + 1) s'' (ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) ∧
        ch2A_goCyc (k + 1) s' (ch2A_nextAux k s s' c b aux) =
        ch2A_goCyc (k + 1) s'' (ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) := by
      have hage2 : (2 ≤ min s.age 2) ↔ (2 ≤ s.age) := by omega
      have hax_in : ch2A_auxOf.get cid = (if s.total = 0 then 0 else if 23 ≤ k ∧ aux = 2 then 1 else aux) := by
        rw [← hax_eq]; unfold ch2A_normAux; simp [hcyc]
      have hnext_eq_lt23 : k < 23 → ch2A_nextAux k s s' c b aux = ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid) := by
        intro hk23; rw [← hsn_eq, hax_in]; unfold ch2A_nextAux; dsimp only; rw [htot'', hbud_eq, capAge_total]
        simp only [show ¬ 23 ≤ k by omega, false_and, ↓reduceIte, capAge, hage2]
        by_cases hsp : s.prev = .st2 <;> simp only [hsp, decide_true, decide_false]
        all_goals (rcases hs_tot : s.total with _ | _ | _ | _ <;> rcases hs'_tot : s'.total with _ | _ | _ <;> simp)
      have hnext_zero_ge23 : 23 ≤ k → ((ch2A_nextAux k s s' c b aux = 0) ↔ (ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid) = 0)) ∧
          (ch2A_nextAux k s s' c b aux ≠ 0 → (if ch2A_nextAux k s s' c b aux = 2 then 1 else ch2A_nextAux k s s' c b aux) = (if ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid) = 2 then 1 else ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid))) := by
        intro hk23; rw [← hsn_eq, hax_in]; unfold ch2A_nextAux; dsimp only; rw [htot'', hbud_eq, capAge_total]
        simp only [hk23, true_and, capAge, hage2]
        have hne1 : k ≠ 1 := by omega
        by_cases hsp : s.prev = .st2 <;> simp only [hsp, decide_true, decide_false]
        all_goals (rcases hs_tot : s.total with _ | _ | _ | _ <;> rcases hs'_tot : s'.total with _ | _ | _ <;> simp only [hne1, false_and, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff])
        all_goals (rcases hax_c : aux with _ | _ | _ | _ <;> simp <;> try (split_ifs <;> simp_all <;> omega))
      have hgo : ch2A_goCyc (k + 1) s' (ch2A_nextAux k s s' c b aux) = ch2A_goCyc (k + 1) s'' (ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) := by
        unfold ch2A_goCyc; rw [hlb'', htot'']
        by_cases hk23 : k < 23
        · rw [hnext_eq_lt23 hk23]
        · have h0 := (hnext_zero_ge23 (by omega)).1; rw [decide_eq_decide.mpr h0]
      refine ⟨?_, hgo⟩
      unfold ch2A_normAux; rw [hgo, htot'']
      by_cases hk23 : k < 23
      · rw [hnext_eq_lt23 hk23]
      · have ⟨h0, h2⟩ := hnext_zero_ge23 (by omega)
        simp only [show 23 ≤ k + 1 by omega, true_and]
        by_cases hg : ch2A_goCyc (k + 1) s'' (ch2A_nextAux k (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) = true
        · simp [hg]
        · simp only [hg, Bool.false_eq_true, ↓reduceIte]
          by_cases ht0' : s'.total = 0
          · simp [ht0']
          · simp only [ht0', ↓reduceIte]
            by_cases hz : ch2A_nextAux k s s' c b aux = 0
            · rw [hz, h0.mp hz]
            · exact h2 hz
    have hctrl_eq : ch2A_ctrl (k + 1) s' (ch2A_nextAux k s s' c b aux) =
        ch2A_ctrl (ch2A_keffOf.get cid + 1) s'' (ch2A_nextAux (ch2A_keffOf.get cid) (ch2A_fsOf.get cid) s'' c b' (ch2A_auxOf.get cid)) := by
      rw [hke]; unfold ch2A_ctrl ch2A_code ch2A_normKe ch2A_normState
      have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
        have h1' : s''.prevPrev = s'.prevPrev := by simpa [capAge] using congrArg FrozenState.prevPrev hca_eq
        have h2' : s''.prev = s'.prev := by simpa [capAge] using congrArg FrozenState.prev hca_eq
        rw [h1', h2']
      by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
      · simp [h3, hpp3.mp h3]
      · simp only [h3, hpp3.not.mp h3, ↓reduceIte]
        rw [hax_eq_step.1, hax_eq_step.2]
        congr 1; split_ifs
        · rw [hsl_eq]
        · rw [hca_eq]
    have hlt2 := hctrl_eq ▸ h2.1
    refine ⟨hlt2, ⟨hcnt', hage', haux'⟩, ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa only [← hsn_eq, hpar_eq] using h2.2)

/-- 1-witness `ra = 0` closure for `SingleIntervalRefuted.ch2A` (all 14 `Ch2ACls` subclasses, all holes + infinite tail). -/
theorem ch2A_close {k : Nat} {s : FrozenState} {cls : Ch2ACls} {aux : Nat}
    (hlt : ch2A_ctrl k s aux < ch2A_N) (hk : 1 ≤ k)
    (hcnt : Cap2CntInv s) (htot_nz : s.total ≠ 0) (hag : -1 ≤ s.age) (haux : aux < 3)
    (hcls : cls = ch2A_clsOf k s aux)
    (hmiss : ch2ACanon cls (k + 3) = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (ch2A_table.poolAt (ch2A_ctrl k s aux)))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, hax_eq⟩ := ch2A_decode_state hlt hcnt hag haux
  set cid := ch2A_ctrl k s aux
  have hmeta := ch2A_meta_of_lt hlt
  unfold ch2A_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.2
  have htot_eq : (ch2A_fsOf.get cid).total = s.total := by
    rw [← hs_eq]; unfold ch2A_normState; split_ifs <;> simp [stripLB_total, capAge_total]
  have hcond : 1 ≤ ch2A_keffOf.get cid ∧ (ch2A_fsOf.get cid).total ≠ 0 ∧
      (ch2A_keffOf.get cid = 40 ∨ ch2ACanon (ch2A_clsOf (ch2A_keffOf.get cid) (ch2A_fsOf.get cid) (ch2A_auxOf.get cid)) (ch2A_keffOf.get cid + 3) = none) := by
    by_cases hcyc : ch2A_goCyc k s aux = true
    · have hke : ch2A_keffOf.get cid = 40 := by rw [← hk_eq]; unfold ch2A_normKe; simp [hcyc]
      exact ⟨by omega, htot_eq ▸ htot_nz, Or.inl hke⟩
    · have hke : ch2A_keffOf.get cid = k := by rw [← hk_eq]; unfold ch2A_normKe; simp [hcyc]
      have hsn : ch2A_fsOf.get cid = capAge s := by rw [← hs_eq]; unfold ch2A_normState; simp [hcyc]
      have hax : ch2A_auxOf.get cid = (if 23 ≤ k ∧ aux = 2 then 1 else aux) := by
        rw [← hax_eq]; unfold ch2A_normAux; simp [hcyc, htot_nz]
      refine ⟨by omega, htot_eq ▸ htot_nz, Or.inr ?_⟩
      rw [hke, hsn, hax]
      have hcls_eq : ch2A_clsOf k (capAge s) (if 23 ≤ k ∧ aux = 2 then 1 else aux) = cls := by
        rw [hcls]; unfold ch2A_clsOf
        have htot_ca : (capAge s).total = s.total := capAge_total s
        have hd2 : decide (2 ≤ (capAge s).age) = decide (2 ≤ s.age) := decide_eq_decide.mpr (by unfold capAge; dsimp; omega)
        have hd1 : decide ((capAge s).age = 1) = decide (s.age = 1) := decide_eq_decide.mpr (by unfold capAge; dsimp; omega)
        by_cases hk23 : 23 ≤ k
        · -- For 23 ≤ k and ¬goCyc, s.leftBusy = false (so lf = true, isL1 is NOT used in lf = true branches!)
          have hlb_f : s.leftBusy = false := by
            unfold ch2A_goCyc at hcyc; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at hcyc
            cases h : s.leftBusy <;> simp_all
          rw [htot_ca, hd2, hd1]; simp only [capAge, hlb_f, Bool.not_false, Bool.true_and, ↓reduceIte]
          split_ifs <;> simp_all
        · rw [htot_ca, hd2, hd1]; simp only [hk23, false_and, ↓reduceIte, capAge]; rfl
      rw [hcls_eq]; exact hmiss
  split_ifs at hcl
  rw [ch2A_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (ch2A_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; unfold ch2A_normState; split_ifs <;> rfl
  have hpR : s.prev.hasR = (ch2A_fsOf.get cid).prev.hasR := by rw [← hs_eq]; unfold ch2A_normState; split_ifs <;> rfl
  have hpL : s.prev.hasL = (ch2A_fsOf.get cid).prev.hasL := by rw [← hs_eq]; unfold ch2A_normState; split_ifs <;> rfl
  have hm : s.merged = (ch2A_fsOf.get cid).merged := by rw [← hs_eq]; unfold ch2A_normState; split_ifs <;> rfl
  have h3 : s.prev.is3 = (ch2A_fsOf.get cid).prev.is3 := by rw [← hs_eq]; unfold ch2A_normState; split_ifs <;> rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

#print axioms ch2A_closedOK
#print axioms ch2A_init_dom
#print axioms ch2A_step_mem
#print axioms ch2A_close

end Erdos1066.Lower19_72.CertRuleTails
