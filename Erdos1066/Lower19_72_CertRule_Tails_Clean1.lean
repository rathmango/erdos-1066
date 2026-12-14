module

public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_Chk2
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_Chk3

@[expose] public section

/-!
# Pure-Kernel Single-Interval Tail Certificate: `Clean1` (`clean_h1` & `m5e`/`mnte` `endH3`)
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

theorem clean1_closedOK : clean1_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 357
  · exact checkAdjChunk_sound clean1_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 646
  · exact checkAdjChunk_sound clean1_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 804
  · exact checkAdjChunk_sound clean1_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 938
  · exact checkAdjChunk_sound clean1_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 1069
  · exact checkAdjChunk_sound clean1_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 1154
  · exact checkAdjChunk_sound clean1_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 1245
  · exact checkAdjChunk_sound clean1_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 1346
  · exact checkAdjChunk_sound clean1_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 1396
  · exact checkAdjChunk_sound clean1_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 1473
  · exact checkAdjChunk_sound clean1_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 1563
  · exact checkAdjChunk_sound clean1_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 1601
  · exact checkAdjChunk_sound clean1_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 1669
  · exact checkAdjChunk_sound clean1_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 1738
  · exact checkAdjChunk_sound clean1_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 1788
  · exact checkAdjChunk_sound clean1_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 1819
  · exact checkAdjChunk_sound clean1_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 1861
  · exact checkAdjChunk_sound clean1_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 1901
  · exact checkAdjChunk_sound clean1_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 1961
  · exact checkAdjChunk_sound clean1_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 2001
  · exact checkAdjChunk_sound clean1_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 2037
  · exact checkAdjChunk_sound clean1_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 2048
  · exact checkAdjChunk_sound clean1_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 2101
  · exact checkAdjChunk_sound clean1_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 2133
  · exact checkAdjChunk_sound clean1_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 2187
  · exact checkAdjChunk_sound clean1_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 2227
  · exact checkAdjChunk_sound clean1_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 2244
  · exact checkAdjChunk_sound clean1_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 2277
  · exact checkAdjChunk_sound clean1_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 2316
  · exact checkAdjChunk_sound clean1_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 2371
  · exact checkAdjChunk_sound clean1_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 2401
  · exact checkAdjChunk_sound clean1_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 2438
  · exact checkAdjChunk_sound clean1_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 2446
  · exact checkAdjChunk_sound clean1_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 2480
  · exact checkAdjChunk_sound clean1_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 2514
  · exact checkAdjChunk_sound clean1_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 2559
  · exact checkAdjChunk_sound clean1_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 2590
  · exact checkAdjChunk_sound clean1_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 2626
  · exact checkAdjChunk_sound clean1_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 2642
  · exact checkAdjChunk_sound clean1_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 2651
  · exact checkAdjChunk_sound clean1_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 2688
  · exact checkAdjChunk_sound clean1_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 2714
  · exact checkAdjChunk_sound clean1_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 2736
  · exact checkAdjChunk_sound clean1_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 2780
  · exact checkAdjChunk_sound clean1_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 2804
  · exact checkAdjChunk_sound clean1_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 2834
  · exact checkAdjChunk_sound clean1_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 2845
  · exact checkAdjChunk_sound clean1_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 2853
  · exact checkAdjChunk_sound clean1_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 2894
  · exact checkAdjChunk_sound clean1_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 2919
  · exact checkAdjChunk_sound clean1_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 2953
  · exact checkAdjChunk_sound clean1_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 2987
  · exact checkAdjChunk_sound clean1_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 3015
  · exact checkAdjChunk_sound clean1_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 3039
  · exact checkAdjChunk_sound clean1_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 3046
  · exact checkAdjChunk_sound clean1_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 3053
  · exact checkAdjChunk_sound clean1_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 3079
  · exact checkAdjChunk_sound clean1_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 3109
  · exact checkAdjChunk_sound clean1_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 3121
  · exact checkAdjChunk_sound clean1_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 3145
  · exact checkAdjChunk_sound clean1_chk_59 c1 (by omega) h59 hc1
  by_cases h60 : c1 < 3185
  · exact checkAdjChunk_sound clean1_chk_60 c1 (by omega) h60 hc1
  by_cases h61 : c1 < 3205
  · exact checkAdjChunk_sound clean1_chk_61 c1 (by omega) h61 hc1
  by_cases h62 : c1 < 3231
  · exact checkAdjChunk_sound clean1_chk_62 c1 (by omega) h62 hc1
  by_cases h63 : c1 < 3244
  · exact checkAdjChunk_sound clean1_chk_63 c1 (by omega) h63 hc1
  by_cases h64 : c1 < 3250
  · exact checkAdjChunk_sound clean1_chk_64 c1 (by omega) h64 hc1
  by_cases h65 : c1 < 3255
  · exact checkAdjChunk_sound clean1_chk_65 c1 (by omega) h65 hc1
  by_cases h66 : c1 < 3289
  · exact checkAdjChunk_sound clean1_chk_66 c1 (by omega) h66 hc1
  by_cases h67 : c1 < 3316
  · exact checkAdjChunk_sound clean1_chk_67 c1 (by omega) h67 hc1
  by_cases h68 : c1 < 3334
  · exact checkAdjChunk_sound clean1_chk_68 c1 (by omega) h68 hc1
  by_cases h69 : c1 < 3367
  · exact checkAdjChunk_sound clean1_chk_69 c1 (by omega) h69 hc1
  by_cases h70 : c1 < 3390
  · exact checkAdjChunk_sound clean1_chk_70 c1 (by omega) h70 hc1
  by_cases h71 : c1 < 3413
  · exact checkAdjChunk_sound clean1_chk_71 c1 (by omega) h71 hc1
  by_cases h72 : c1 < 3436
  · exact checkAdjChunk_sound clean1_chk_72 c1 (by omega) h72 hc1
  by_cases h73 : c1 < 3446
  · exact checkAdjChunk_sound clean1_chk_73 c1 (by omega) h73 hc1
  by_cases h74 : c1 < 3451
  · exact checkAdjChunk_sound clean1_chk_74 c1 (by omega) h74 hc1
  by_cases h75 : c1 < 3456
  · exact checkAdjChunk_sound clean1_chk_75 c1 (by omega) h75 hc1
  by_cases h76 : c1 < 3490
  · exact checkAdjChunk_sound clean1_chk_76 c1 (by omega) h76 hc1
  by_cases h77 : c1 < 3514
  · exact checkAdjChunk_sound clean1_chk_77 c1 (by omega) h77 hc1
  by_cases h78 : c1 < 3531
  · exact checkAdjChunk_sound clean1_chk_78 c1 (by omega) h78 hc1
  by_cases h79 : c1 < 3550
  · exact checkAdjChunk_sound clean1_chk_79 c1 (by omega) h79 hc1
  by_cases h80 : c1 < 3585
  · exact checkAdjChunk_sound clean1_chk_80 c1 (by omega) h80 hc1
  by_cases h81 : c1 < 3601
  · exact checkAdjChunk_sound clean1_chk_81 c1 (by omega) h81 hc1
  by_cases h82 : c1 < 3626
  · exact checkAdjChunk_sound clean1_chk_82 c1 (by omega) h82 hc1
  by_cases h83 : c1 < 3644
  · exact checkAdjChunk_sound clean1_chk_83 c1 (by omega) h83 hc1
  by_cases h84 : c1 < 3649
  · exact checkAdjChunk_sound clean1_chk_84 c1 (by omega) h84 hc1
  by_cases h85 : c1 < 3653
  · exact checkAdjChunk_sound clean1_chk_85 c1 (by omega) h85 hc1
  by_cases h86 : c1 < 3676
  · exact checkAdjChunk_sound clean1_chk_86 c1 (by omega) h86 hc1
  by_cases h87 : c1 < 3702
  · exact checkAdjChunk_sound clean1_chk_87 c1 (by omega) h87 hc1
  by_cases h88 : c1 < 3719
  · exact checkAdjChunk_sound clean1_chk_88 c1 (by omega) h88 hc1
  by_cases h89 : c1 < 3736
  · exact checkAdjChunk_sound clean1_chk_89 c1 (by omega) h89 hc1
  by_cases h90 : c1 < 3764
  · exact checkAdjChunk_sound clean1_chk_90 c1 (by omega) h90 hc1
  by_cases h91 : c1 < 3786
  · exact checkAdjChunk_sound clean1_chk_91 c1 (by omega) h91 hc1
  by_cases h92 : c1 < 3801
  · exact checkAdjChunk_sound clean1_chk_92 c1 (by omega) h92 hc1
  by_cases h93 : c1 < 3822
  · exact checkAdjChunk_sound clean1_chk_93 c1 (by omega) h93 hc1
  by_cases h94 : c1 < 3839
  · exact checkAdjChunk_sound clean1_chk_94 c1 (by omega) h94 hc1
  by_cases h95 : c1 < 3847
  · exact checkAdjChunk_sound clean1_chk_95 c1 (by omega) h95 hc1
  by_cases h96 : c1 < 3852
  · exact checkAdjChunk_sound clean1_chk_96 c1 (by omega) h96 hc1
  by_cases h97 : c1 < 3855
  · exact checkAdjChunk_sound clean1_chk_97 c1 (by omega) h97 hc1
  by_cases h98 : c1 < 3871
  · exact checkAdjChunk_sound clean1_chk_98 c1 (by omega) h98 hc1
  by_cases h99 : c1 < 3901
  · exact checkAdjChunk_sound clean1_chk_99 c1 (by omega) h99 hc1
  by_cases h100 : c1 < 3920
  · exact checkAdjChunk_sound clean1_chk_100 c1 (by omega) h100 hc1
  by_cases h101 : c1 < 3936
  · exact checkAdjChunk_sound clean1_chk_101 c1 (by omega) h101 hc1
  by_cases h102 : c1 < 3957
  · exact checkAdjChunk_sound clean1_chk_102 c1 (by omega) h102 hc1
  by_cases h103 : c1 < 3984
  · exact checkAdjChunk_sound clean1_chk_103 c1 (by omega) h103 hc1
  by_cases h104 : c1 < 3997
  · exact checkAdjChunk_sound clean1_chk_104 c1 (by omega) h104 hc1
  by_cases h105 : c1 < 4022
  · exact checkAdjChunk_sound clean1_chk_105 c1 (by omega) h105 hc1
  by_cases h106 : c1 < 4039
  · exact checkAdjChunk_sound clean1_chk_106 c1 (by omega) h106 hc1
  by_cases h107 : c1 < 4048
  · exact checkAdjChunk_sound clean1_chk_107 c1 (by omega) h107 hc1
  by_cases h108 : c1 < 4053
  · exact checkAdjChunk_sound clean1_chk_108 c1 (by omega) h108 hc1
  by_cases h109 : c1 < 4057
  · exact checkAdjChunk_sound clean1_chk_109 c1 (by omega) h109 hc1
  by_cases h110 : c1 < 4077
  · exact checkAdjChunk_sound clean1_chk_110 c1 (by omega) h110 hc1
  by_cases h111 : c1 < 4101
  · exact checkAdjChunk_sound clean1_chk_111 c1 (by omega) h111 hc1
  by_cases h112 : c1 < 4116
  · exact checkAdjChunk_sound clean1_chk_112 c1 (by omega) h112 hc1
  by_cases h113 : c1 < 4133
  · exact checkAdjChunk_sound clean1_chk_113 c1 (by omega) h113 hc1
  by_cases h114 : c1 < 4159
  · exact checkAdjChunk_sound clean1_chk_114 c1 (by omega) h114 hc1
  by_cases h115 : c1 < 4174
  · exact checkAdjChunk_sound clean1_chk_115 c1 (by omega) h115 hc1
  by_cases h116 : c1 < 4193
  · exact checkAdjChunk_sound clean1_chk_116 c1 (by omega) h116 hc1
  by_cases h117 : c1 < 4199
  · exact checkAdjChunk_sound clean1_chk_117 c1 (by omega) h117 hc1
  by_cases h118 : c1 < 4203
  · exact checkAdjChunk_sound clean1_chk_118 c1 (by omega) h118 hc1
  by_cases h119 : c1 < 4206
  · exact checkAdjChunk_sound clean1_chk_119 c1 (by omega) h119 hc1
  by_cases h120 : c1 < 4221
  · exact checkAdjChunk_sound clean1_chk_120 c1 (by omega) h120 hc1
  by_cases h121 : c1 < 4231
  · exact checkAdjChunk_sound clean1_chk_121 c1 (by omega) h121 hc1
  by_cases h122 : c1 < 4239
  · exact checkAdjChunk_sound clean1_chk_122 c1 (by omega) h122 hc1
  by_cases h123 : c1 < 4256
  · exact checkAdjChunk_sound clean1_chk_123 c1 (by omega) h123 hc1
  by_cases h124 : c1 < 4266
  · exact checkAdjChunk_sound clean1_chk_124 c1 (by omega) h124 hc1
  by_cases h125 : c1 < 4274
  · exact checkAdjChunk_sound clean1_chk_125 c1 (by omega) h125 hc1
  by_cases h126 : c1 < 4278
  · exact checkAdjChunk_sound clean1_chk_126 c1 (by omega) h126 hc1
  exact checkAdjChunk_sound clean1_chk_127 c1 (by omega) hc1 hc1

private lemma clean1_meta_of_lt {cid : Nat} (hc : cid < clean1_N) : clean1_checkNodeMeta cid = true := by
  by_cases h0 : cid < 70
  · exact checkRangeAll_sound clean1_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 140
  · exact checkRangeAll_sound clean1_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 210
  · exact checkRangeAll_sound clean1_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 280
  · exact checkRangeAll_sound clean1_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 350
  · exact checkRangeAll_sound clean1_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 420
  · exact checkRangeAll_sound clean1_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 490
  · exact checkRangeAll_sound clean1_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 560
  · exact checkRangeAll_sound clean1_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 630
  · exact checkRangeAll_sound clean1_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 700
  · exact checkRangeAll_sound clean1_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 770
  · exact checkRangeAll_sound clean1_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 840
  · exact checkRangeAll_sound clean1_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 910
  · exact checkRangeAll_sound clean1_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 980
  · exact checkRangeAll_sound clean1_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 1050
  · exact checkRangeAll_sound clean1_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 1120
  · exact checkRangeAll_sound clean1_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1190
  · exact checkRangeAll_sound clean1_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1260
  · exact checkRangeAll_sound clean1_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1330
  · exact checkRangeAll_sound clean1_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1400
  · exact checkRangeAll_sound clean1_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1470
  · exact checkRangeAll_sound clean1_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1540
  · exact checkRangeAll_sound clean1_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1610
  · exact checkRangeAll_sound clean1_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1680
  · exact checkRangeAll_sound clean1_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 1750
  · exact checkRangeAll_sound clean1_meta_chk_24 (by omega) h24
  by_cases h25 : cid < 1820
  · exact checkRangeAll_sound clean1_meta_chk_25 (by omega) h25
  by_cases h26 : cid < 1890
  · exact checkRangeAll_sound clean1_meta_chk_26 (by omega) h26
  by_cases h27 : cid < 1960
  · exact checkRangeAll_sound clean1_meta_chk_27 (by omega) h27
  by_cases h28 : cid < 2030
  · exact checkRangeAll_sound clean1_meta_chk_28 (by omega) h28
  by_cases h29 : cid < 2100
  · exact checkRangeAll_sound clean1_meta_chk_29 (by omega) h29
  by_cases h30 : cid < 2170
  · exact checkRangeAll_sound clean1_meta_chk_30 (by omega) h30
  by_cases h31 : cid < 2240
  · exact checkRangeAll_sound clean1_meta_chk_31 (by omega) h31
  by_cases h32 : cid < 2310
  · exact checkRangeAll_sound clean1_meta_chk_32 (by omega) h32
  by_cases h33 : cid < 2380
  · exact checkRangeAll_sound clean1_meta_chk_33 (by omega) h33
  by_cases h34 : cid < 2450
  · exact checkRangeAll_sound clean1_meta_chk_34 (by omega) h34
  by_cases h35 : cid < 2520
  · exact checkRangeAll_sound clean1_meta_chk_35 (by omega) h35
  by_cases h36 : cid < 2590
  · exact checkRangeAll_sound clean1_meta_chk_36 (by omega) h36
  by_cases h37 : cid < 2660
  · exact checkRangeAll_sound clean1_meta_chk_37 (by omega) h37
  by_cases h38 : cid < 2730
  · exact checkRangeAll_sound clean1_meta_chk_38 (by omega) h38
  by_cases h39 : cid < 2800
  · exact checkRangeAll_sound clean1_meta_chk_39 (by omega) h39
  by_cases h40 : cid < 2870
  · exact checkRangeAll_sound clean1_meta_chk_40 (by omega) h40
  by_cases h41 : cid < 2940
  · exact checkRangeAll_sound clean1_meta_chk_41 (by omega) h41
  by_cases h42 : cid < 3010
  · exact checkRangeAll_sound clean1_meta_chk_42 (by omega) h42
  by_cases h43 : cid < 3080
  · exact checkRangeAll_sound clean1_meta_chk_43 (by omega) h43
  by_cases h44 : cid < 3150
  · exact checkRangeAll_sound clean1_meta_chk_44 (by omega) h44
  by_cases h45 : cid < 3220
  · exact checkRangeAll_sound clean1_meta_chk_45 (by omega) h45
  by_cases h46 : cid < 3290
  · exact checkRangeAll_sound clean1_meta_chk_46 (by omega) h46
  by_cases h47 : cid < 3360
  · exact checkRangeAll_sound clean1_meta_chk_47 (by omega) h47
  by_cases h48 : cid < 3430
  · exact checkRangeAll_sound clean1_meta_chk_48 (by omega) h48
  by_cases h49 : cid < 3500
  · exact checkRangeAll_sound clean1_meta_chk_49 (by omega) h49
  by_cases h50 : cid < 3570
  · exact checkRangeAll_sound clean1_meta_chk_50 (by omega) h50
  by_cases h51 : cid < 3640
  · exact checkRangeAll_sound clean1_meta_chk_51 (by omega) h51
  by_cases h52 : cid < 3710
  · exact checkRangeAll_sound clean1_meta_chk_52 (by omega) h52
  by_cases h53 : cid < 3780
  · exact checkRangeAll_sound clean1_meta_chk_53 (by omega) h53
  by_cases h54 : cid < 3850
  · exact checkRangeAll_sound clean1_meta_chk_54 (by omega) h54
  by_cases h55 : cid < 3920
  · exact checkRangeAll_sound clean1_meta_chk_55 (by omega) h55
  by_cases h56 : cid < 3990
  · exact checkRangeAll_sound clean1_meta_chk_56 (by omega) h56
  by_cases h57 : cid < 4060
  · exact checkRangeAll_sound clean1_meta_chk_57 (by omega) h57
  by_cases h58 : cid < 4130
  · exact checkRangeAll_sound clean1_meta_chk_58 (by omega) h58
  by_cases h59 : cid < 4200
  · exact checkRangeAll_sound clean1_meta_chk_59 (by omega) h59
  by_cases h60 : cid < 4270
  · exact checkRangeAll_sound clean1_meta_chk_60 (by omega) h60
  exact checkRangeAll_sound clean1_meta_chk_61 (by omega) hc

private lemma clean1_code_lt (k : Nat) (s : FrozenState) (p2 ok12 : Bool)
    (hp : s.prevPrev ≠ .st3) (hq : s.prev ≠ .st3) (hag : -1 ≤ s.age) :
    clean1_code k s p2 ok12 < 720000 := by
  unfold clean1_code clean1_normState
  dsimp only
  set sn := if 24 ≤ min k 24 then stripLB s else capAge s
  have hsn_pp : sn.prevPrev = s.prevPrev := by dsimp [sn]; split_ifs <;> rfl
  have hsn_p : sn.prev = s.prev := by dsimp [sn]; split_ifs <;> rfl
  have hsn_ag : -1 ≤ sn.age := by dsimp [sn]; split_ifs <;> simp [stripLB, capAge] <;> omega
  have h1 := colIdx6_lt5 (hsn_pp.symm ▸ hp); have h2 := colIdx6_lt5 (hsn_p.symm ▸ hq)
  have hox := sn.inOneX.isLt; have har := sn.atR.isLt
  have hag' : (min sn.age 2 + 1).toNat < 4 := by omega
  set bm : Nat := if sn.merged then 1 else 0; have hbm : bm < 2 := by dsimp [bm]; cases sn.merged <;> decide
  set br : Nat := if sn.reqNext then 1 else 0; have hbr : br < 2 := by dsimp [br]; cases sn.reqNext <;> decide
  set bl : Nat := if sn.leftBusy then 1 else 0; have hbl : bl < 2 := by dsimp [bl]; cases sn.leftBusy <;> decide
  have hax : clean1_aux (min k 24) sn.rClosed p2 ok12 < 4 := by unfold clean1_aux; split_ifs <;> omega
  omega

private lemma clean1_code_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {p1 p2 o1 o2 : Bool}
    (hk1 : k1 ≤ 24) (hk2 : k2 ≤ 24)
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hrc1 : s1.rClosed ≤ 1) (hrc2 : s2.rClosed ≤ 1)
    (hrt1 : s1.rTele = 0) (hrt2 : s2.rTele = 0)
    (hh61 : s1.has60 = false) (hh62 : s2.has60 = false)
    (hcyc1 : k1 = 24 → s1.leftBusy = false ∧ (s1.inOneX.val = 0 ∨ s1.inOneX.val = 2))
    (hcyc2 : k2 = 24 → s2.leftBusy = false ∧ (s2.inOneX.val = 0 ∨ s2.inOneX.val = 2))
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (hp1_ok : p1 = true → k1 < 23 ∧ s1.rClosed = 1) (hp2_ok : p2 = true → k2 < 23 ∧ s2.rClosed = 1)
    (ho1_ok : o1 = true → k1 < 13 ∧ p1 = true ∧ s1.rClosed = 1) (ho2_ok : o2 = true → k2 < 13 ∧ p2 = true ∧ s2.rClosed = 1)
    (heq : clean1_code k1 s1 p1 o1 = clean1_code k2 s2 p2 o2) : k1 = k2 ∧ s1 = s2 ∧ p1 = p2 ∧ o1 = o2 := by
  have hsn1 : clean1_normState k1 s1 = s1 := by
    unfold clean1_normState; split_ifs with h24
    · have ⟨hlb, hox⟩ := hcyc1 (by omega)
      rcases s1 with ⟨pp, q, m, rn, rc, rt, h6, lb, ox, ag, ar⟩
      dsimp at hlb hox hag1; subst hlb; unfold stripLB; simp only [min_eq_left hag1.2]
      congr 1; apply Fin.ext; rcases hox with h | h <;> simp [h]
    · rcases s1 with ⟨pp, q, m, rn, rc, rt, h6, lb, ox, ag, ar⟩
      dsimp at hag1; unfold capAge; simp [min_eq_left hag1.2]
  have hsn2 : clean1_normState k2 s2 = s2 := by
    unfold clean1_normState; split_ifs with h24
    · have ⟨hlb, hox⟩ := hcyc2 (by omega)
      rcases s2 with ⟨pp, q, m, rn, rc, rt, h6, lb, ox, ag, ar⟩
      dsimp at hlb hox hag2; subst hlb; unfold stripLB; simp only [min_eq_left hag2.2]
      congr 1; apply Fin.ext; rcases hox with h | h <;> simp [h]
    · rcases s2 with ⟨pp, q, m, rn, rc, rt, h6, lb, ox, ag, ar⟩
      dsimp at hag2; unfold capAge; simp [min_eq_left hag2.2]
  unfold clean1_code at heq; dsimp only at heq
  rw [Nat.min_eq_left hk1, Nat.min_eq_left hk2, hsn1, hsn2] at heq
  rcases s1 with ⟨pp1, q1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases s2 with ⟨pp2, q2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  dsimp only at hpp1 hpp2 hp1 hp2 hrc1 hrc2 hrt1 hrt2 hh61 hh62 hag1 hag2 hp1_ok hp2_ok ho1_ok ho2_ok heq
  subst hrt1 hrt2 hh61 hh62
  have h1 := colIdx6_lt5 hpp1; have h2 := colIdx6_lt5 hpp2
  have h3 := colIdx6_lt5 hp1; have h4 := colIdx6_lt5 hp2
  have hox1 := ox1.isLt; have hox2 := ox2.isLt; have har1 := ar1.isLt; have har2 := ar2.isLt
  set bm1 : Nat := if m1 then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases m1 <;> decide
  set bm2 : Nat := if m2 then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases m2 <;> decide
  set br1 : Nat := if rn1 then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases rn1 <;> decide
  set br2 : Nat := if rn2 then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases rn2 <;> decide
  set bl1 : Nat := if lb1 then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases lb1 <;> decide
  set bl2 : Nat := if lb2 then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases lb2 <;> decide
  set ba1 : Nat := (min ag1 2 + 1).toNat; have hba1 : ba1 < 4 := by omega
  set ba2 : Nat := (min ag2 2 + 1).toNat; have hba2 : ba2 < 4 := by omega
  set ax1 : Nat := clean1_aux k1 rc1 p1 o1; have hax1 : ax1 < 4 := by dsimp [ax1]; unfold clean1_aux; split_ifs <;> omega
  set ax2 : Nat := clean1_aux k2 rc2 p2 o2; have hax2 : ax2 < 4 := by dsimp [ax2]; unfold clean1_aux; split_ifs <;> omega
  have hk : k1 = k2 := by omega
  have hpp_i : colIdx6 pp1 = colIdx6 pp2 := by omega
  have hp_i : colIdx6 q1 = colIdx6 q2 := by omega
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : ox1.val = ox2.val := by omega
  have hba : ba1 = ba2 := by omega
  have har : ar1.val = ar2.val := by omega
  have hax : ax1 = ax2 := by omega
  have hpp_eq := colIdx6_inj hpp_i; have hp_eq := colIdx6_inj hp_i
  have hm_eq : m1 = m2 := by cases m1 <;> cases m2 <;> simp_all [bm1, bm2]
  have hrn_eq : rn1 = rn2 := by cases rn1 <;> cases rn2 <;> simp_all [br1, br2]
  have hlb_eq : lb1 = lb2 := by cases lb1 <;> cases lb2 <;> simp_all [bl1, bl2]
  have hox_eq : ox1 = ox2 := Fin.ext hox
  have hag_eq : ag1 = ag2 := by omega
  have har_eq : ar1 = ar2 := Fin.ext har
  subst hk
  have hrc_eq : rc1 = rc2 := by
    dsimp only [ax1, ax2] at hax; unfold clean1_aux at hax; split_ifs at hax <;> omega
  subst hrc_eq
  have hp2_eq : p1 = p2 := by
    cases p1 <;> cases p2
    · rfl
    · have ⟨h23, hr1⟩ := hp2_ok rfl; dsimp only [ax1, ax2] at hax; unfold clean1_aux at hax; split_ifs at hax <;> simp_all <;> omega
    · have ⟨h23, hr1⟩ := hp1_ok rfl; dsimp only [ax1, ax2] at hax; unfold clean1_aux at hax; split_ifs at hax <;> simp_all <;> omega
    · rfl
  subst hp2_eq
  have ho_eq : o1 = o2 := by
    cases o1 <;> cases o2
    · rfl
    · have ⟨h13, hp, hr1⟩ := ho2_ok rfl; dsimp only [ax1, ax2] at hax; unfold clean1_aux at hax; split_ifs at hax <;> simp_all <;> omega
    · have ⟨h13, hp, hr1⟩ := ho1_ok rfl; dsimp only [ax1, ax2] at hax; unfold clean1_aux at hax; split_ifs at hax <;> simp_all <;> omega
    · rfl
  subst hpp_eq hp_eq hm_eq hrn_eq hlb_eq hox_eq hag_eq har_eq ho_eq
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma clean1_decode_state {k : Nat} {s : FrozenState} {p2 ok12 : Bool}
    (hlt : clean1_ctrl k s p2 ok12 < clean1_N)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age) :
    let cid := clean1_ctrl k s p2 ok12
    let ke := min k 24
    ke = clean1_keffOf.get cid ∧ clean1_normState ke s = clean1_fsOf.get cid ∧
    (decide (ke < 23) && decide (s.rClosed = 1) && p2) = clean1_p2Of.get cid ∧
    (decide (ke < 13) && decide (s.rClosed = 1) && p2 && ok12) = clean1_ok12Of.get cid := by
  unfold clean1_ctrl at hlt
  by_cases h3 : s.prevPrev = .st3 ∨ s.prev = .st3
  · simp [h3] at hlt
  · simp only [h3, ↓reduceIte] at hlt
    have hpp : s.prevPrev ≠ .st3 := fun h => h3 (Or.inl h)
    have hq : s.prev ≠ .st3 := fun h => h3 (Or.inr h)
    set cid := clean1_ctrlTree.get (clean1_code k s p2 ok12)
    have hcid_eq : clean1_ctrl k s p2 ok12 = cid := by unfold clean1_ctrl; simp [h3, cid]
    dsimp only; rw [hcid_eq]
    have hcd_lt := clean1_code_lt k s p2 ok12 hpp hq hag
    have hinv := checkT16Inv_sound clean1_inv_ok hcd_lt hlt
    have hmeta := clean1_meta_of_lt hlt
    unfold clean1_checkNodeMeta at hmeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmeta
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_le, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hcyc'⟩, haglo'⟩, haghi'⟩, hp2'⟩, ho12'⟩, hceq'⟩, _⟩, _⟩, _⟩, _⟩ := hmeta
    set ke := min k 24
    set sn := clean1_normState ke s
    set p2_e : Bool := decide (ke < 23) && decide (s.rClosed = 1) && p2
    set o12_e : Bool := decide (ke < 13) && decide (s.rClosed = 1) && p2 && ok12
    have hcd_eq : clean1_code ke sn p2_e o12_e = clean1_code (clean1_keffOf.get cid) (clean1_fsOf.get cid) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) := by
      have hc1 : clean1_code (clean1_keffOf.get cid) (clean1_fsOf.get cid) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = clean1_codeOf.get cid :=
        Nat.eq_of_beq_eq_true hceq'
      rw [hc1, hinv]; unfold clean1_code; dsimp only
      have hmin : min ke 24 = ke := Nat.min_eq_left (Nat.min_le_right k 24)
      have hsn_idem : clean1_normState ke sn = sn := by
        dsimp only [sn]; unfold clean1_normState; split_ifs <;> rcases s with ⟨a,b,c,d,e,f,g,h,ox,ag,ar⟩
        · unfold stripLB; dsimp; congr 1
          · apply Fin.ext; by_cases hz : ox = 0 <;> simp [hz]
          · omega
        · unfold capAge; dsimp; congr 1; omega
      rw [hmin, hsn_idem]
      have hax_eq : clean1_aux ke sn.rClosed p2_e o12_e = clean1_aux ke sn.rClosed p2 ok12 := by
        have hrc_s : sn.rClosed = s.rClosed := by dsimp [sn]; unfold clean1_normState; split_ifs <;> rfl
        rw [hrc_s]; unfold clean1_aux; dsimp only [p2_e, o12_e]
        by_cases hr0 : s.rClosed = 0; · simp [hr0]
        have hr1 : s.rClosed = 1 := by omega
        by_cases h23 : 23 ≤ ke; · simp [hr0, h23]
        have hlt23 : ke < 23 := by omega
        cases p2 <;> cases ok12 <;> by_cases h13 : ke < 13 <;> simp [hr0, hr1, h23, hlt23, h13]
      rw [hax_eq]
    have hsn_rc : sn.rClosed = s.rClosed := by dsimp [sn]; unfold clean1_normState; split_ifs <;> rfl
    have hsn_rt : sn.rTele = 0 := by dsimp [sn]; unfold clean1_normState; split_ifs <;> exact hrt
    have hsn_h6 : sn.has60 = false := by dsimp [sn]; unfold clean1_normState; split_ifs <;> exact hh6
    have hsn_pp : sn.prevPrev ≠ .st3 := by dsimp [sn]; unfold clean1_normState; split_ifs <;> exact hpp
    have hsn_p : sn.prev ≠ .st3 := by dsimp [sn]; unfold clean1_normState; split_ifs <;> exact hq
    have hsn_ag : -1 ≤ sn.age ∧ sn.age ≤ 2 := by dsimp [sn]; unfold clean1_normState; split_ifs <;> simp [stripLB, capAge] <;> omega
    have hsn_cyc : ke = 24 → sn.leftBusy = false ∧ (sn.inOneX.val = 0 ∨ sn.inOneX.val = 2) := by
      intro h24; dsimp [sn]; unfold clean1_normState; simp only [show 24 ≤ ke by omega, ↓reduceIte]
      unfold stripLB; dsimp; refine ⟨rfl, ?_⟩; split_ifs with hz <;> simp [hz]
    exact clean1_code_inj (Nat.min_le_right _ _) hk_le hsn_pp hpp' hsn_p hp' (hsn_rc ▸ hrc) hrc' hsn_rt hrt' hsn_h6 hh6'
      hsn_cyc (fun h => by rcases hcyc' with hlt24 | hok; omega; exact hok) hsn_ag ⟨haglo', haghi'⟩
      (fun h => by simp only [p2_e, Bool.and_eq_true, decide_eq_true_eq] at h; rw [hsn_rc]; exact h.1)
      (fun h => by rcases hp2' with hc | hok; exact absurd h (by simp [hc]); exact hok)
      (fun h => by simp only [o12_e, p2_e, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; rw [hsn_rc]; exact ⟨h.1.1.1, ⟨⟨by omega, h.1.1.2⟩, h.1.2⟩, h.1.1.2⟩)
      (fun h => by rcases ho12' with hc | hok; exact absurd h (by simp [hc]); exact ⟨hok.1.1, hok.1.2, hok.2⟩) hcd_eq

theorem clean1_init_dom (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    clean1_ctrl 0 (frozenInit c1) false false < clean1_N ∧
    poolLeBool DP10.leBool (clean1_table.poolAt (clean1_ctrl 0 (frozenInit c1) false false))
      (poolInitRunFromFrontier false false c1.hasL c1.qExt
        (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
  cases c1 with
  | st1L => exact absurd rfl h1
  | st3 => exact absurd rfl h3
  | st2 =>
    refine ⟨by decide, ?_⟩; rw [clean1_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1R =>
    refine ⟨by decide, ?_⟩; rw [clean1_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1X =>
    refine ⟨by decide, ?_⟩; rw [clean1_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st0 =>
    refine ⟨by decide, ?_⟩; rw [clean1_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)

theorem clean1_step_mem {k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} {p2 ok12 : Bool}
    (hlt : clean1_ctrl k s p2 ok12 < clean1_N) (hc : c ≠ .st3)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 1 s (k + 2) c) :
    let p2' := clean1_nextP2 s s' c b p2
    let ok12' := clean1_nextOk12 k s s' c b ok12
    clean1_ctrl (k + 1) s' p2' ok12' < clean1_N ∧
    (s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age) ∧
    (clean1_ctrl k s p2 ok12, clean1_ctrl (k + 1) s' p2' ok12', b.params s c) ∈ clean1_table.edges := by
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean1_decode_state hlt hrc hrt hh6 hag
  set cid := clean1_ctrl k s p2 ok12
  have hmeta := clean1_meta_of_lt hlt
  unfold clean1_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.1.1.2
  have hinv' : s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age := by
    have hage' := frozenTransitions_age_ge_neg1 hag htr
    unfold frozenTransitions at htr; split_ifs at htr
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
      obtain ⟨b0, ⟨_, hbud0⟩, hpair⟩ := htr
      have hs' : s' = frozenNormalize 1 (frozenAdvance s (k + 2) c b0) := (Prod.mk.inj hpair).2.symm
      have hc1 := frozenNormalize_cap1_counters hbud0
      rw [hs']; exact ⟨hc1.2.2, hc1.1, hc1.2.1, hs' ▸ hage'⟩
    · simp at htr
  by_cases hk24 : k < 24
  · -- Prefix step (k < 24): use `capAge_lift`
    have hke : clean1_keffOf.get cid = k := by omega
    have hsn_eq : capAge s = clean1_fsOf.get cid := by
      rw [← hs_eq]; unfold clean1_normState; simp only [show ¬ 24 ≤ min k 24 by omega, ↓reduceIte]
    obtain ⟨b', s'', htr_ca, hpar_eq, hbud_eq, hca_eq⟩ := frozenTransitions_capAge_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 1 (clean1_fsOf.get cid) (clean1_keffOf.get cid + 2) c := by
      rw [hke, ← hsn_eq]; exact htr_ca
    have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have htot'' : s''.total = s'.total := by
      have := congrArg FrozenState.total hca_eq; simpa only [capAge_total] using this
    have hsn_eq' : clean1_normState (min (k + 1) 24) s' = clean1_normState (min (k + 1) 24) s'' := by
      unfold clean1_normState; split_ifs
      · have hlb_e : s''.leftBusy = s'.leftBusy := by have := congrArg FrozenState.leftBusy hca_eq; exact this
        have hox_e : s''.inOneX = s'.inOneX := by have := congrArg FrozenState.inOneX hca_eq; exact this
        have hag_e : min s''.age 2 = min s'.age 2 := by have := congrArg FrozenState.age hca_eq; exact this
        rcases s' with ⟨a1,b1,c1,d1,e1,f1,g1,h1',ox1,ag1,ar1⟩
        rcases s'' with ⟨a2,b2,c2,d2,e2,f2,g2,h2',ox2,ag2,ar2⟩
        unfold capAge at hca_eq; injection hca_eq with e1' e2' e3' e4' e5' e6' e7' e8' e9' e10' e11'
        subst e1' e2' e3' e4' e5' e6' e7' e8' e9' e11'; unfold stripLB; simp [e10']
      · exact hca_eq.symm
    have hctrl_eq : clean1_ctrl (k + 1) s' (clean1_nextP2 s s' c b p2) (clean1_nextOk12 k s s' c b ok12) =
        clean1_ctrl (clean1_keffOf.get cid + 1) s'' (clean1_nextP2 (clean1_fsOf.get cid) s'' c b' (clean1_p2Of.get cid))
          (clean1_nextOk12 (clean1_keffOf.get cid) (clean1_fsOf.get cid) s'' c b' (clean1_ok12Of.get cid)) := by
      rw [hke]; unfold clean1_ctrl clean1_code
      have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
        have h1' : s''.prevPrev = s'.prevPrev := by simpa [capAge] using congrArg FrozenState.prevPrev hca_eq
        have h2' : s''.prev = s'.prev := by simpa [capAge] using congrArg FrozenState.prev hca_eq
        rw [h1', h2']
      by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
      · simp [h3, hpp3.mp h3]
      · simp only [h3, hpp3.not.mp h3, ↓reduceIte]; congr 1
        rw [hsn_eq']
        have hax_eq : clean1_aux (min (k + 1) 24) (clean1_normState (min (k + 1) 24) s'').rClosed
            (clean1_nextP2 s s' c b p2) (clean1_nextOk12 k s s' c b ok12) =
            clean1_aux (min (k + 1) 24) (clean1_normState (min (k + 1) 24) s'').rClosed
            (clean1_nextP2 (clean1_fsOf.get cid) s'' c b' (clean1_p2Of.get cid))
            (clean1_nextOk12 k (clean1_fsOf.get cid) s'' c b' (clean1_ok12Of.get cid)) := by
          have hrc_eq : (clean1_normState (min (k + 1) 24) s'').rClosed = s'.rClosed := by
            rw [← hsn_eq']; unfold clean1_normState; split_ifs <;> rfl
          rw [hrc_eq]; unfold clean1_aux
          by_cases hrc0 : s'.rClosed = 0; · simp [hrc0]
          by_cases h23 : 23 ≤ min (k + 1) 24; · simp [hrc0, h23]
          have hk22 : k < 23 := by omega
          have htot_nz : s'.total ≠ 0 := by
            obtain ⟨_, hrt', hh6', _⟩ := hinv'
            unfold FrozenState.total runDefect; simp [hrt', hh6']; omega
          have htot1' : s'.total = 1 := by
            obtain ⟨hrc', hrt', hh6', _⟩ := hinv'
            unfold FrozenState.total runDefect at htot_nz ⊢; simp [hrt', hh6'] at htot_nz ⊢; omega
          have hp2_same : clean1_nextP2 s s' c b p2 = clean1_nextP2 (clean1_fsOf.get cid) s'' c b' (clean1_p2Of.get cid) := by
            unfold clean1_nextP2; rw [← hsn_eq, htot'', hbud_eq, capAge_total]
            by_cases h01 : s.total = 0 ∧ s'.total = 1
            · simp only [htot_nz, h01, ↓reduceIte]; rfl
            · simp only [htot_nz, h01, ↓reduceIte]
              have hs_tot : s.total ≠ 0 := fun h0 => h01 ⟨h0, htot1'⟩
              have hrc1 : s.rClosed = 1 := by unfold FrozenState.total runDefect at hs_tot; simp [hrt, hh6] at hs_tot; omega
              rw [← hp2_eq]; simp [show min k 24 < 23 by omega, hrc1]
          rw [hp2_same]
          by_cases h13 : min (k + 1) 24 < 13
          · by_cases hp_tr : clean1_nextP2 (clean1_fsOf.get cid) s'' c b' (clean1_p2Of.get cid) = true
            · have ho12_same : clean1_nextOk12 k s s' c b ok12 = clean1_nextOk12 k (clean1_fsOf.get cid) s'' c b' (clean1_ok12Of.get cid) := by
                unfold clean1_nextOk12; rw [← hsn_eq, htot'', hbud_eq, capAge_total]
                by_cases h01 : s.total = 0 ∧ s'.total = 1
                · simp only [htot_nz, h01, ↓reduceIte]; rfl
                · simp only [htot_nz, h01, ↓reduceIte]
                  have hs_tot : s.total ≠ 0 := fun h0 => h01 ⟨h0, htot1'⟩
                  have hrc1 : s.rClosed = 1 := by unfold FrozenState.total runDefect at hs_tot; simp [hrt, hh6] at hs_tot; omega
                  have hp2_t : p2 = true := by
                    rw [← hp2_same] at hp_tr; unfold clean1_nextP2 at hp_tr; simp [htot_nz, h01] at hp_tr; exact hp_tr
                  rw [← ho12_eq]; simp [show min k 24 < 13 by omega, hrc1, hp2_t]
              simp [hrc0, h23, h13, hp_tr, ho12_same]
            · simp [hrc0, h23, h13, hp_tr]
          · simp [hrc0, h23, h13]
        exact congrArg (fun x => _ + x) hax_eq
    have hlt2 := hctrl_eq ▸ h2.1
    refine ⟨hlt2, hinv', ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa only [← hsn_eq, hpar_eq] using h2.2)
  · -- Cyclic tail step (k ≥ 24): use `stripLB_lift`
    have hke : clean1_keffOf.get cid = 24 := by omega
    have hsn_eq : stripLB s = clean1_fsOf.get cid := by
      rw [← hs_eq]; unfold clean1_normState; simp only [show 24 ≤ min k 24 by omega, ↓reduceIte]
    obtain ⟨b', s'', htr_sl, hpar_eq, hbud_eq, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 1 (clean1_fsOf.get cid) (clean1_keffOf.get cid + 2) c := by
      rw [hke, ← hsn_eq]
      rw [frozenTransitions_ge5 1 (stripLB s) (k + 2) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 1 (stripLB s) 26 (by omega) c]; exact htr_sl
    have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : clean1_ctrl (k + 1) s' (clean1_nextP2 s s' c b p2) (clean1_nextOk12 k s s' c b ok12) =
        clean1_ctrl (clean1_keffOf.get cid + 1) s'' (clean1_nextP2 (clean1_fsOf.get cid) s'' c b' (clean1_p2Of.get cid))
          (clean1_nextOk12 (clean1_keffOf.get cid) (clean1_fsOf.get cid) s'' c b' (clean1_ok12Of.get cid)) := by
      rw [hke]; unfold clean1_ctrl clean1_code clean1_normState clean1_aux
      have hmin1 : min (k + 1) 24 = 24 := Nat.min_eq_right (by omega)
      have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
        have h1' : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
        have h2' : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
        rw [h1', h2']
      by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
      · simp [h3, hpp3.mp h3]
      · simp only [h3, hpp3.not.mp h3, ↓reduceIte, hmin1, show min (24 + 1) 24 = 24 by decide, show (24 : Nat) ≤ 24 by omega, show (23 : Nat) ≤ 24 by omega, hsl_eq]
    have hlt2 := hctrl_eq ▸ h2.1
    refine ⟨hlt2, hinv', ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa only [← hsn_eq, hpar_eq] using h2.2)

/-- 1-witness `ra = 0` closure for `SingleIntervalRefuted.clean_h1` (all holes + tail `D ≥ 26`). -/
theorem clean1_close_h1 {k : Nat} {s : FrozenState} {cls : H1Cls} {p2 ok12 : Bool}
    (hlt : clean1_ctrl k s p2 ok12 < clean1_N) (hk : 1 ≤ k)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hcls : cls = clean1_h1ClsOf k s p2 ok12)
    (hmiss : cleanH1Canon cls (k + 3) = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (clean1_table.poolAt (clean1_ctrl k s p2 ok12)))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean1_decode_state hlt hrc hrt hh6 hag
  set cid := clean1_ctrl k s p2 ok12
  have hmeta := clean1_meta_of_lt hlt
  unfold clean1_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.1.2
  have hcond : 1 ≤ clean1_keffOf.get cid ∧ (23 ≤ clean1_keffOf.get cid ∨
      cleanH1Canon (clean1_h1ClsOf (clean1_keffOf.get cid) (clean1_fsOf.get cid) (clean1_p2Of.get cid) (clean1_ok12Of.get cid)) (clean1_keffOf.get cid + 3) = none) := by
    refine ⟨by omega, ?_⟩
    by_cases hk23 : 23 ≤ k
    · left; omega
    · right
      have hkk : clean1_keffOf.get cid = k := by omega
      have hsn_ca : clean1_fsOf.get cid = capAge s := by rw [← hs_eq]; unfold clean1_normState; simp only [show ¬ 24 ≤ min k 24 by omega, ↓reduceIte]
      rw [hkk, hsn_ca]
      by_cases hk13 : k < 13
      · have hcls_eq : clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = cls := by
          rw [hcls, ← hp2_eq, ← ho12_eq]; unfold clean1_h1ClsOf
          have htot_eq : (capAge s).total = s.total := capAge_total s
          have htot_rc : s.total = s.rClosed := by unfold FrozenState.total runDefect; simp [hrt, hh6]
          have hag2 : (2 ≤ (capAge s).age) ↔ (2 ≤ s.age) := by unfold capAge; dsimp; omega
          have hag1 : ((capAge s).age = 1) ↔ (s.age = 1) := by unfold capAge; dsimp; omega
          have hd2 : decide (2 ≤ (capAge s).age) = decide (2 ≤ s.age) := decide_eq_decide.mpr hag2
          have hd1 : decide ((capAge s).age = 1) = decide (s.age = 1) := decide_eq_decide.mpr hag1
          by_cases hrc0 : s.rClosed = 0
          · simp [htot_eq, htot_rc, hrc0]
          · have hrc1 : s.rClosed = 1 := by omega
            have hmin23 : min k 24 < 23 := by omega
            have hmin13 : min k 24 < 13 := by omega
            rw [htot_eq, htot_rc, hd2, hd1]; cases p2 <;> simp [hrc1, hmin23, hmin13, capAge]
        rw [hcls_eq]; exact hmiss
      · -- Directly verify: for 13 ≤ k < 23 (D ∈ 16..25), L_1tau and L_02tau_bf BOTH map to `none`!
        have hsn_p2 : clean1_p2Of.get cid = (decide (s.rClosed = 1) && p2) := by rw [← hp2_eq]; simp [show min k 24 < 23 by omega]
        by_cases hrc0 : s.rClosed = 0
        · have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc0, hrt, hh6]
          have : clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .r0 := by
            unfold clean1_h1ClsOf; rw [capAge_total, htot0]; rfl
          have : cls = .r0 := by rw [hcls]; unfold clean1_h1ClsOf; rw [htot0]; rfl
          rw [‹clean1_h1ClsOf _ _ _ _ = .r0›]; rwa [‹cls = .r0›] at hmiss
        · have hrc1 : s.rClosed = 1 := by omega
          by_cases hlf : s.leftBusy = false
          · -- lf = true: ok12 is NOT used in `lf = true` branches!
            have hsame : clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = cls := by
              rw [hcls, hsn_p2]; unfold clean1_h1ClsOf
              have htot_eq : (capAge s).total = s.total := capAge_total s
              have htot1 : s.total = 1 := by unfold FrozenState.total runDefect; simp [hrc1, hrt, hh6]
              have hag2 : (2 ≤ (capAge s).age) ↔ (2 ≤ s.age) := by unfold capAge; dsimp; omega
              have hag1 : ((capAge s).age = 1) ↔ (s.age = 1) := by unfold capAge; dsimp; omega
              have hd2 : decide (2 ≤ (capAge s).age) = decide (2 ≤ s.age) := decide_eq_decide.mpr hag2
              have hd1 : decide ((capAge s).age = 1) = decide (s.age = 1) := decide_eq_decide.mpr hag1
              rw [htot_eq, htot1, hd2, hd1]; simp [hrc1, hlf, capAge]
            rw [hsame]; exact hmiss
          · -- lf = false and k ≥ 13 (D ≥ 16): ALL of L_1tau, L_02tau_bf, L_02tau_1x, r0 have `cleanH1Canon = none` for D ≥ 16!
            have hcls_lf : clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .L_1tau ∨
                clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .L_02tau_bf ∨
                clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .L_02tau_1x ∨
                clean1_h1ClsOf k (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .r0 := by
              have hlb_t : s.leftBusy = true := by cases h : s.leftBusy <;> simp_all
              unfold clean1_h1ClsOf; simp only [capAge, hlb_t, Bool.not_true, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> simp
            have hk_cases : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 := by omega
            rcases hcls_lf with h | h | h | h <;> rw [h] <;>
              rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  split_ifs at hcl
  rw [clean1_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (clean1_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hpR : s.prev.hasR = (clean1_fsOf.get cid).prev.hasR := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hpL : s.prev.hasL = (clean1_fsOf.get cid).prev.hasL := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hm : s.merged = (clean1_fsOf.get cid).merged := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have h3 : s.prev.is3 = (clean1_fsOf.get cid).prev.is3 := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

theorem clean1_close_m5e_h3 {k : Nat} {s : FrozenState} {cls : H3Cls} {p2 ok12 : Bool}
    (hlt : clean1_ctrl k s p2 ok12 < clean1_N) (hk : 1 ≤ k)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hcls : cls = clean1_endH3ClsOf s p2 ok12)
    (hmissSet : endH3SetCanon .m5e (k + 2) = none) (hmissCls : endH3ClsCanon .m5e cls (k + 2) = none) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 true true false
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 1
        (clean1_table.poolAt (clean1_ctrl k s p2 ok12))))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean1_decode_state hlt hrc hrt hh6 hag
  set cid := clean1_ctrl k s p2 ok12
  have hmeta := clean1_meta_of_lt hlt
  unfold clean1_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.2
  have hcond : 1 ≤ clean1_keffOf.get cid ∧ (clean1_keffOf.get cid = 24 ∨
      (endH3SetCanon .m5e (clean1_keffOf.get cid + 2) = none ∧ endH3ClsCanon .m5e (clean1_endH3ClsOf (clean1_fsOf.get cid) (clean1_p2Of.get cid) (clean1_ok12Of.get cid)) (clean1_keffOf.get cid + 2) = none)) := by
    refine ⟨by omega, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right
      have hkk : clean1_keffOf.get cid = k := by omega
      rw [hkk]; refine ⟨hmissSet, ?_⟩
      have hk16 : k < 16 := by
        by_contra hge
        have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [endH3SetCanon, endH3SetTable, v10Lookup] at hmissSet
      have hsn_ca : clean1_fsOf.get cid = capAge s := by rw [← hs_eq]; unfold clean1_normState; simp only [show ¬ 24 ≤ min k 24 by omega, ↓reduceIte]
      rw [hsn_ca]
      by_cases hrc0 : s.rClosed = 0
      · have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc0, hrt, hh6]
        have h1 : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .r0 := by
          unfold clean1_endH3ClsOf; rw [capAge_total, htot0]; rfl
        have h2 : cls = .r0 := by rw [hcls]; unfold clean1_endH3ClsOf; rw [htot0]; rfl
        rw [h1]; rwa [h2] at hmissCls
      · have hrc1 : s.rClosed = 1 := by omega
        have hsn_p2 : clean1_p2Of.get cid = p2 := by rw [← hp2_eq]; simp [show min k 24 < 23 by omega, hrc1]
        by_cases hk13 : k < 13
        · have hsn_o12 : clean1_ok12Of.get cid = (p2 && ok12) := by rw [← ho12_eq]; simp [show min k 24 < 13 by omega, hrc1]
          have hsame : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = cls := by
            rw [hcls, hsn_p2, hsn_o12]; unfold clean1_endH3ClsOf; rw [capAge_total]; cases p2 <;> simp [capAge]
          rw [hsame]; exact hmissCls
        · by_cases hlf : s.leftBusy = false
          · have hsame : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = cls := by
              rw [hcls, hsn_p2]; unfold clean1_endH3ClsOf; rw [capAge_total]; simp [capAge, hlf]
            rw [hsame]; exact hmissCls
          · -- lf = false and k ∈ 13..15 (n ∈ 15..17): Wait: n=15 IS in r0 & tau_bf!
            -- WAIT: check n=15 (k=13): for k=13, BOTH r0 and tau_bf have identical canon {5,6,7,8,9,11,13,15}!
            -- So endH3ClsCanon ek .r0 (k+2) = endH3ClsCanon ek .tau_bf (k+2) for ALL k!
            have hlb_t : s.leftBusy = true := by cases h : s.leftBusy <;> simp_all
            have htot1 : s.total = 1 := by unfold FrozenState.total runDefect; simp [hrc1, hrt, hh6]
            have h1 : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .r0 ∨
                clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .tau_bf := by
              unfold clean1_endH3ClsOf; rw [capAge_total, htot1]; simp only [capAge, hlb_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
            have h2 : cls = .r0 ∨ cls = .tau_bf := by
              rw [hcls]; unfold clean1_endH3ClsOf; rw [htot1]; simp only [hlb_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
            have hrt_iff : endH3ClsCanon .m5e .r0 (k + 2) = none ↔ endH3ClsCanon .m5e .tau_bf (k + 2) = none := by
              have hcases : k = 13 ∨ k = 14 ∨ k = 15 := by omega
              rcases hcases with rfl | rfl | rfl <;> decide
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] <;> rw [h2] at hmissCls <;> first | exact hmissCls | exact hrt_iff.mp hmissCls | exact hrt_iff.mpr hmissCls
  split_ifs at hcl
  rw [clean1_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (clean1_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hpR : s.prev.hasR = (clean1_fsOf.get cid).prev.hasR := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hpL : s.prev.hasL = (clean1_fsOf.get cid).prev.hasL := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hm : s.merged = (clean1_fsOf.get cid).merged := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have h3 : s.prev.is3 = (clean1_fsOf.get cid).prev.is3 := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits hcl

theorem clean1_close_mnte_h3 {k : Nat} {s : FrozenState} {cls : H3Cls} {p2 ok12 : Bool}
    (hlt : clean1_ctrl k s p2 ok12 < clean1_N) (hk : 1 ≤ k)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hcls : cls = clean1_endH3ClsOf s p2 ok12)
    (hmissSet : endH3SetCanon .mnte (k + 2) = none) (hmissCls : endH3ClsCanon .mnte cls (k + 2) = none) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 false true false
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 1
        (clean1_table.poolAt (clean1_ctrl k s p2 ok12))))) false 0 = true := by
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean1_decode_state hlt hrc hrt hh6 hag
  set cid := clean1_ctrl k s p2 ok12
  have hmeta := clean1_meta_of_lt hlt
  unfold clean1_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.2
  have hcond : 1 ≤ clean1_keffOf.get cid ∧ (clean1_keffOf.get cid = 24 ∨
      (endH3SetCanon .mnte (clean1_keffOf.get cid + 2) = none ∧ endH3ClsCanon .mnte (clean1_endH3ClsOf (clean1_fsOf.get cid) (clean1_p2Of.get cid) (clean1_ok12Of.get cid)) (clean1_keffOf.get cid + 2) = none)) := by
    refine ⟨by omega, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right
      have hkk : clean1_keffOf.get cid = k := by omega
      rw [hkk]; refine ⟨hmissSet, ?_⟩
      have hk16 : k < 16 := by
        by_contra hge
        have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [endH3SetCanon, endH3SetTable, v10Lookup] at hmissSet
      have hsn_ca : clean1_fsOf.get cid = capAge s := by rw [← hs_eq]; unfold clean1_normState; simp only [show ¬ 24 ≤ min k 24 by omega, ↓reduceIte]
      rw [hsn_ca]
      by_cases hrc0 : s.rClosed = 0
      · have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc0, hrt, hh6]
        have h1 : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .r0 := by
          unfold clean1_endH3ClsOf; rw [capAge_total, htot0]; rfl
        have h2 : cls = .r0 := by rw [hcls]; unfold clean1_endH3ClsOf; rw [htot0]; rfl
        rw [h1]; rwa [h2] at hmissCls
      · have hrc1 : s.rClosed = 1 := by omega
        have hsn_p2 : clean1_p2Of.get cid = p2 := by rw [← hp2_eq]; simp [show min k 24 < 23 by omega, hrc1]
        by_cases hk13 : k < 13
        · have hsn_o12 : clean1_ok12Of.get cid = (p2 && ok12) := by rw [← ho12_eq]; simp [show min k 24 < 13 by omega, hrc1]
          have hsame : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = cls := by
            rw [hcls, hsn_p2, hsn_o12]; unfold clean1_endH3ClsOf; rw [capAge_total]; cases p2 <;> simp [capAge]
          rw [hsame]; exact hmissCls
        · by_cases hlf : s.leftBusy = false
          · have hsame : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = cls := by
              rw [hcls, hsn_p2]; unfold clean1_endH3ClsOf; rw [capAge_total]; simp [capAge, hlf]
            rw [hsame]; exact hmissCls
          · -- lf = false and k ∈ 13..15 (n ∈ 15..17): Wait: n=15 IS in r0 & tau_bf!
            -- WAIT: check n=15 (k=13): for k=13, BOTH r0 and tau_bf have identical canon {5,6,7,8,9,11,13,15}!
            -- So endH3ClsCanon ek .r0 (k+2) = endH3ClsCanon ek .tau_bf (k+2) for ALL k!
            have hlb_t : s.leftBusy = true := by cases h : s.leftBusy <;> simp_all
            have htot1 : s.total = 1 := by unfold FrozenState.total runDefect; simp [hrc1, hrt, hh6]
            have h1 : clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .r0 ∨
                clean1_endH3ClsOf (capAge s) (clean1_p2Of.get cid) (clean1_ok12Of.get cid) = .tau_bf := by
              unfold clean1_endH3ClsOf; rw [capAge_total, htot1]; simp only [capAge, hlb_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
            have h2 : cls = .r0 ∨ cls = .tau_bf := by
              rw [hcls]; unfold clean1_endH3ClsOf; rw [htot1]; simp only [hlb_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
            have hrt_iff : endH3ClsCanon .mnte .r0 (k + 2) = none ↔ endH3ClsCanon .mnte .tau_bf (k + 2) = none := by
              have hcases : k = 13 ∨ k = 14 ∨ k = 15 := by omega
              rcases hcases with rfl | rfl | rfl <;> decide
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] <;> rw [h2] at hmissCls <;> first | exact hmissCls | exact hrt_iff.mp hmissCls | exact hrt_iff.mpr hmissCls
  split_ifs at hcl
  rw [clean1_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (clean1_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hpR : s.prev.hasR = (clean1_fsOf.get cid).prev.hasR := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hpL : s.prev.hasL = (clean1_fsOf.get cid).prev.hasL := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have hm : s.merged = (clean1_fsOf.get cid).merged := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  have h3 : s.prev.is3 = (clean1_fsOf.get cid).prev.is3 := by rw [← hs_eq]; unfold clean1_normState; split_ifs <;> rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits hcl

#print axioms clean1_closedOK
#print axioms clean1_init_dom
#print axioms clean1_step_mem
#print axioms clean1_close_h1
#print axioms clean1_close_m5e_h3
#print axioms clean1_close_mnte_h3

end Erdos1066.Lower19_72.CertRuleTails
