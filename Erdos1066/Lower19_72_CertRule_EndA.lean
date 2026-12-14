module

public import Erdos1066.Lower19_72_CertRule_EndA_Chk0
public import Erdos1066.Lower19_72_CertRule_EndA_Chk1
public import Erdos1066.Lower19_72_CertRule_EndA_Chk2
public import Erdos1066.Lower19_72_CertRule_EndA_Chk3

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleEndA

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13 poolChargeXp13 poolStepPlain13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option maxRecDepth 200000

private theorem endA_gMeta_all : ∀ i < 2093, (endA_checkGMetaOne) i = true := fun i hi =>
  (if h : i < 838 then (if h : i < 419 then checkRangeFast_sound endA_gMeta_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_gMeta_chk_1 (by omega) (by omega)) else (if h : i < 1257 then checkRangeFast_sound endA_gMeta_chk_2 (by omega) (by omega) else (if h : i < 1675 then checkRangeFast_sound endA_gMeta_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_gMeta_chk_4 (by omega) (by omega))))

private theorem endA_gTrans_all : ∀ i < 2093, (endA_checkGTransOne) i = true := fun i hi =>
  (if h : i < 1047 then (if h : i < 349 then checkRangeFast_sound endA_gTrans_chk_0 (by omega) (by omega) else (if h : i < 698 then checkRangeFast_sound endA_gTrans_chk_1 (by omega) (by omega) else checkRangeFast_sound endA_gTrans_chk_2 (by omega) (by omega))) else (if h : i < 1396 then checkRangeFast_sound endA_gTrans_chk_3 (by omega) (by omega) else (if h : i < 1745 then checkRangeFast_sound endA_gTrans_chk_4 (by omega) (by omega) else checkRangeFast_sound endA_gTrans_chk_5 (by omega) (by omega))))

private theorem endA_tgt_all : ∀ i < 2093, (endA_checkTgtOne) i = true := fun i hi =>
  if h : i < 953 then
    (if h : i < 382 then (if h : i < 191 then checkRangeFast_sound endA_tgt_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_tgt_chk_1 (by omega) (by omega)) else (if h : i < 573 then checkRangeFast_sound endA_tgt_chk_2 (by omega) (by omega) else (if h : i < 763 then checkRangeFast_sound endA_tgt_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_tgt_chk_4 (by omega) (by omega))))
  else
    (if h : i < 1523 then (if h : i < 1143 then checkRangeFast_sound endA_tgt_chk_5 (by omega) (by omega) else (if h : i < 1333 then checkRangeFast_sound endA_tgt_chk_6 (by omega) (by omega) else checkRangeFast_sound endA_tgt_chk_7 (by omega) (by omega))) else (if h : i < 1713 then checkRangeFast_sound endA_tgt_chk_8 (by omega) (by omega) else (if h : i < 1903 then checkRangeFast_sound endA_tgt_chk_9 (by omega) (by omega) else checkRangeFast_sound endA_tgt_chk_10 (by omega) (by omega))))

private theorem endA_outPool_all : ∀ i < 2517, (endA_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1145 then
    (if h : i < 458 then (if h : i < 229 then checkRangeFast_sound endA_outPool_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_outPool_chk_1 (by omega) (by omega)) else (if h : i < 687 then checkRangeFast_sound endA_outPool_chk_2 (by omega) (by omega) else (if h : i < 916 then checkRangeFast_sound endA_outPool_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_outPool_chk_4 (by omega) (by omega))))
  else
    (if h : i < 1832 then (if h : i < 1374 then checkRangeFast_sound endA_outPool_chk_5 (by omega) (by omega) else (if h : i < 1603 then checkRangeFast_sound endA_outPool_chk_6 (by omega) (by omega) else checkRangeFast_sound endA_outPool_chk_7 (by omega) (by omega))) else (if h : i < 2061 then checkRangeFast_sound endA_outPool_chk_8 (by omega) (by omega) else (if h : i < 2289 then checkRangeFast_sound endA_outPool_chk_9 (by omega) (by omega) else checkRangeFast_sound endA_outPool_chk_10 (by omega) (by omega))))

private theorem endA_stbl_all : ∀ i < 29, (checkStepTblRow endA_stMap endA_rcps endA_stepTbl endA_Ns) i = true := fun i hi =>
  (if h : i < 15 then (if h : i < 8 then checkRangeFast_sound endA_stbl_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_stbl_chk_1 (by omega) (by omega)) else (if h : i < 22 then checkRangeFast_sound endA_stbl_chk_2 (by omega) (by omega) else checkRangeFast_sound endA_stbl_chk_3 (by omega) (by omega)))

private theorem endA_exttbl_all : ∀ i < 160, (endA_checkExtTblRow) i = true := fun i hi =>
  if h : i < 80 then
    (if h : i < 32 then (if h : i < 16 then checkRangeFast_sound endA_exttbl_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_exttbl_chk_1 (by omega) (by omega)) else (if h : i < 48 then checkRangeFast_sound endA_exttbl_chk_2 (by omega) (by omega) else (if h : i < 64 then checkRangeFast_sound endA_exttbl_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_exttbl_chk_4 (by omega) (by omega))))
  else
    (if h : i < 112 then (if h : i < 96 then checkRangeFast_sound endA_exttbl_chk_5 (by omega) (by omega) else checkRangeFast_sound endA_exttbl_chk_6 (by omega) (by omega)) else (if h : i < 128 then checkRangeFast_sound endA_exttbl_chk_7 (by omega) (by omega) else (if h : i < 144 then checkRangeFast_sound endA_exttbl_chk_8 (by omega) (by omega) else checkRangeFast_sound endA_exttbl_chk_9 (by omega) (by omega))))

private theorem endA_vst_all : ∀ i < 63975, (checkVStepAt endA_Ns endA_Nrcp endA_vecs endA_stepTbl endA_vStep) i = true := fun i hi =>
  if h : i < 28567 then
    if h : i < 12691 then
      if h : i < 6232 then
        if h : i < 3275 then
          if h : i < 1379 then
            if h : i < 577 then
              (if h : i < 267 then (if h : i < 86 then checkRangeFast_sound endA_vst_chk_0 (by omega) (by omega) else (if h : i < 169 then checkRangeFast_sound endA_vst_chk_1 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_2 (by omega) (by omega))) else (if h : i < 438 then (if h : i < 356 then checkRangeFast_sound endA_vst_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_4 (by omega) (by omega)) else (if h : i < 504 then checkRangeFast_sound endA_vst_chk_5 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_6 (by omega) (by omega))))
            else
              (if h : i < 975 then (if h : i < 787 then (if h : i < 663 then checkRangeFast_sound endA_vst_chk_7 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_8 (by omega) (by omega)) else (if h : i < 862 then checkRangeFast_sound endA_vst_chk_9 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_10 (by omega) (by omega))) else (if h : i < 1200 then (if h : i < 1057 then checkRangeFast_sound endA_vst_chk_11 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_12 (by omega) (by omega)) else (if h : i < 1299 then checkRangeFast_sound endA_vst_chk_13 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_14 (by omega) (by omega))))
          else
            if h : i < 2257 then
              (if h : i < 1817 then (if h : i < 1580 then (if h : i < 1480 then checkRangeFast_sound endA_vst_chk_15 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_16 (by omega) (by omega)) else (if h : i < 1664 then checkRangeFast_sound endA_vst_chk_17 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_18 (by omega) (by omega))) else (if h : i < 2033 then (if h : i < 1944 then checkRangeFast_sound endA_vst_chk_19 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_20 (by omega) (by omega)) else (if h : i < 2162 then checkRangeFast_sound endA_vst_chk_21 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_22 (by omega) (by omega))))
            else
              (if h : i < 2766 then (if h : i < 2476 then (if h : i < 2382 then checkRangeFast_sound endA_vst_chk_23 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_24 (by omega) (by omega)) else (if h : i < 2643 then checkRangeFast_sound endA_vst_chk_25 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_26 (by omega) (by omega))) else (if h : i < 3015 then (if h : i < 2872 then checkRangeFast_sound endA_vst_chk_27 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_28 (by omega) (by omega)) else (if h : i < 3156 then checkRangeFast_sound endA_vst_chk_29 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_30 (by omega) (by omega))))
        else
          if h : i < 5145 then
            if h : i < 4359 then
              (if h : i < 3774 then (if h : i < 3543 then (if h : i < 3381 then checkRangeFast_sound endA_vst_chk_31 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_32 (by omega) (by omega)) else (if h : i < 3688 then checkRangeFast_sound endA_vst_chk_33 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_34 (by omega) (by omega))) else (if h : i < 4084 then (if h : i < 3948 then checkRangeFast_sound endA_vst_chk_35 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_36 (by omega) (by omega)) else (if h : i < 4222 then checkRangeFast_sound endA_vst_chk_37 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_38 (by omega) (by omega))))
            else
              (if h : i < 4860 then (if h : i < 4611 then (if h : i < 4466 then checkRangeFast_sound endA_vst_chk_39 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_40 (by omega) (by omega)) else (if h : i < 4722 then checkRangeFast_sound endA_vst_chk_41 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_42 (by omega) (by omega))) else (if h : i < 5046 then (if h : i < 4969 then checkRangeFast_sound endA_vst_chk_43 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_44 (by omega) (by omega)) else (if h : i < 5104 then checkRangeFast_sound endA_vst_chk_45 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_46 (by omega) (by omega))))
          else
            if h : i < 5627 then
              (if h : i < 5387 then (if h : i < 5254 then (if h : i < 5206 then checkRangeFast_sound endA_vst_chk_47 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_48 (by omega) (by omega)) else (if h : i < 5318 then checkRangeFast_sound endA_vst_chk_49 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_50 (by omega) (by omega))) else (if h : i < 5526 then (if h : i < 5463 then checkRangeFast_sound endA_vst_chk_51 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_52 (by omega) (by omega)) else (if h : i < 5578 then checkRangeFast_sound endA_vst_chk_53 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_54 (by omega) (by omega))))
            else
              (if h : i < 5908 then (if h : i < 5767 then (if h : i < 5702 then checkRangeFast_sound endA_vst_chk_55 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_56 (by omega) (by omega)) else (if h : i < 5821 then checkRangeFast_sound endA_vst_chk_57 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_58 (by omega) (by omega))) else (if h : i < 6058 then (if h : i < 5990 then checkRangeFast_sound endA_vst_chk_59 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_60 (by omega) (by omega)) else (if h : i < 6146 then checkRangeFast_sound endA_vst_chk_61 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_62 (by omega) (by omega))))
      else
        if h : i < 9221 then
          if h : i < 7595 then
            if h : i < 6848 then
              (if h : i < 6510 then (if h : i < 6302 then checkRangeFast_sound endA_vst_chk_63 (by omega) (by omega) else (if h : i < 6377 then checkRangeFast_sound endA_vst_chk_64 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_65 (by omega) (by omega))) else (if h : i < 6678 then (if h : i < 6603 then checkRangeFast_sound endA_vst_chk_66 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_67 (by omega) (by omega)) else (if h : i < 6746 then checkRangeFast_sound endA_vst_chk_68 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_69 (by omega) (by omega))))
            else
              (if h : i < 7236 then (if h : i < 7018 then (if h : i < 6929 then checkRangeFast_sound endA_vst_chk_70 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_71 (by omega) (by omega)) else (if h : i < 7102 then checkRangeFast_sound endA_vst_chk_72 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_73 (by omega) (by omega))) else (if h : i < 7423 then (if h : i < 7332 then checkRangeFast_sound endA_vst_chk_74 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_75 (by omega) (by omega)) else (if h : i < 7520 then checkRangeFast_sound endA_vst_chk_76 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_77 (by omega) (by omega))))
          else
            if h : i < 8394 then
              (if h : i < 8013 then (if h : i < 7811 then (if h : i < 7725 then checkRangeFast_sound endA_vst_chk_78 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_79 (by omega) (by omega)) else (if h : i < 7939 then checkRangeFast_sound endA_vst_chk_80 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_81 (by omega) (by omega))) else (if h : i < 8226 then (if h : i < 8141 then checkRangeFast_sound endA_vst_chk_82 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_83 (by omega) (by omega)) else (if h : i < 8320 then checkRangeFast_sound endA_vst_chk_84 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_85 (by omega) (by omega))))
            else
              (if h : i < 8792 then (if h : i < 8617 then (if h : i < 8480 then checkRangeFast_sound endA_vst_chk_86 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_87 (by omega) (by omega)) else (if h : i < 8725 then checkRangeFast_sound endA_vst_chk_88 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_89 (by omega) (by omega))) else (if h : i < 9023 then (if h : i < 8918 then checkRangeFast_sound endA_vst_chk_90 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_91 (by omega) (by omega)) else (if h : i < 9118 then checkRangeFast_sound endA_vst_chk_92 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_93 (by omega) (by omega))))
        else
          if h : i < 10865 then
            if h : i < 10091 then
              (if h : i < 9688 then (if h : i < 9449 then (if h : i < 9345 then checkRangeFast_sound endA_vst_chk_94 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_95 (by omega) (by omega)) else (if h : i < 9586 then checkRangeFast_sound endA_vst_chk_96 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_97 (by omega) (by omega))) else (if h : i < 9885 then (if h : i < 9768 then checkRangeFast_sound endA_vst_chk_98 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_99 (by omega) (by omega)) else (if h : i < 9996 then checkRangeFast_sound endA_vst_chk_100 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_101 (by omega) (by omega))))
            else
              (if h : i < 10512 then (if h : i < 10338 then (if h : i < 10245 then checkRangeFast_sound endA_vst_chk_102 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_103 (by omega) (by omega)) else (if h : i < 10424 then checkRangeFast_sound endA_vst_chk_104 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_105 (by omega) (by omega))) else (if h : i < 10688 then (if h : i < 10627 then checkRangeFast_sound endA_vst_chk_106 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_107 (by omega) (by omega)) else (if h : i < 10782 then checkRangeFast_sound endA_vst_chk_108 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_109 (by omega) (by omega))))
          else
            if h : i < 11736 then
              (if h : i < 11254 then (if h : i < 11080 then (if h : i < 10942 then checkRangeFast_sound endA_vst_chk_110 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_111 (by omega) (by omega)) else (if h : i < 11168 then checkRangeFast_sound endA_vst_chk_112 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_113 (by omega) (by omega))) else (if h : i < 11484 then (if h : i < 11377 then checkRangeFast_sound endA_vst_chk_114 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_115 (by omega) (by omega)) else (if h : i < 11580 then checkRangeFast_sound endA_vst_chk_116 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_117 (by omega) (by omega))))
            else
              (if h : i < 12185 then (if h : i < 11973 then (if h : i < 11865 then checkRangeFast_sound endA_vst_chk_118 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_119 (by omega) (by omega)) else (if h : i < 12038 then checkRangeFast_sound endA_vst_chk_120 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_121 (by omega) (by omega))) else (if h : i < 12389 then (if h : i < 12282 then checkRangeFast_sound endA_vst_chk_122 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_123 (by omega) (by omega)) else (if h : i < 12487 then checkRangeFast_sound endA_vst_chk_124 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_125 (by omega) (by omega))))
    else
      if h : i < 20788 then
        if h : i < 16708 then
          if h : i < 14608 then
            if h : i < 13572 then
              (if h : i < 13055 then (if h : i < 12825 then checkRangeFast_sound endA_vst_chk_126 (by omega) (by omega) else (if h : i < 12961 then checkRangeFast_sound endA_vst_chk_127 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_128 (by omega) (by omega))) else (if h : i < 13331 then (if h : i < 13188 then checkRangeFast_sound endA_vst_chk_129 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_130 (by omega) (by omega)) else (if h : i < 13459 then checkRangeFast_sound endA_vst_chk_131 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_132 (by omega) (by omega))))
            else
              (if h : i < 14082 then (if h : i < 13853 then (if h : i < 13681 then checkRangeFast_sound endA_vst_chk_133 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_134 (by omega) (by omega)) else (if h : i < 13973 then checkRangeFast_sound endA_vst_chk_135 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_136 (by omega) (by omega))) else (if h : i < 14360 then (if h : i < 14174 then checkRangeFast_sound endA_vst_chk_137 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_138 (by omega) (by omega)) else (if h : i < 14486 then checkRangeFast_sound endA_vst_chk_139 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_140 (by omega) (by omega))))
          else
            if h : i < 15683 then
              (if h : i < 15121 then (if h : i < 14877 then (if h : i < 14716 then checkRangeFast_sound endA_vst_chk_141 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_142 (by omega) (by omega)) else (if h : i < 15008 then checkRangeFast_sound endA_vst_chk_143 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_144 (by omega) (by omega))) else (if h : i < 15438 then (if h : i < 15300 then checkRangeFast_sound endA_vst_chk_145 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_146 (by omega) (by omega)) else (if h : i < 15531 then checkRangeFast_sound endA_vst_chk_147 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_148 (by omega) (by omega))))
            else
              (if h : i < 16214 then (if h : i < 15964 then (if h : i < 15811 then checkRangeFast_sound endA_vst_chk_149 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_150 (by omega) (by omega)) else (if h : i < 16073 then checkRangeFast_sound endA_vst_chk_151 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_152 (by omega) (by omega))) else (if h : i < 16459 then (if h : i < 16342 then checkRangeFast_sound endA_vst_chk_153 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_154 (by omega) (by omega)) else (if h : i < 16594 then checkRangeFast_sound endA_vst_chk_155 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_156 (by omega) (by omega))))
        else
          if h : i < 18642 then
            if h : i < 17658 then
              (if h : i < 17167 then (if h : i < 16914 then (if h : i < 16823 then checkRangeFast_sound endA_vst_chk_157 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_158 (by omega) (by omega)) else (if h : i < 17056 then checkRangeFast_sound endA_vst_chk_159 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_160 (by omega) (by omega))) else (if h : i < 17409 then (if h : i < 17308 then checkRangeFast_sound endA_vst_chk_161 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_162 (by omega) (by omega)) else (if h : i < 17515 then checkRangeFast_sound endA_vst_chk_163 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_164 (by omega) (by omega))))
            else
              (if h : i < 18099 then (if h : i < 17855 then (if h : i < 17760 then checkRangeFast_sound endA_vst_chk_165 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_166 (by omega) (by omega)) else (if h : i < 17995 then checkRangeFast_sound endA_vst_chk_167 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_168 (by omega) (by omega))) else (if h : i < 18376 then (if h : i < 18202 then checkRangeFast_sound endA_vst_chk_169 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_170 (by omega) (by omega)) else (if h : i < 18495 then checkRangeFast_sound endA_vst_chk_171 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_172 (by omega) (by omega))))
          else
            if h : i < 19758 then
              (if h : i < 19189 then (if h : i < 18918 then (if h : i < 18783 then checkRangeFast_sound endA_vst_chk_173 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_174 (by omega) (by omega)) else (if h : i < 19017 then checkRangeFast_sound endA_vst_chk_175 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_176 (by omega) (by omega))) else (if h : i < 19456 then (if h : i < 19338 then checkRangeFast_sound endA_vst_chk_177 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_178 (by omega) (by omega)) else (if h : i < 19608 then checkRangeFast_sound endA_vst_chk_179 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_180 (by omega) (by omega))))
            else
              (if h : i < 20288 then (if h : i < 19990 then (if h : i < 19887 then checkRangeFast_sound endA_vst_chk_181 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_182 (by omega) (by omega)) else (if h : i < 20167 then checkRangeFast_sound endA_vst_chk_183 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_184 (by omega) (by omega))) else (if h : i < 20539 then (if h : i < 20410 then checkRangeFast_sound endA_vst_chk_185 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_186 (by omega) (by omega)) else (if h : i < 20644 then checkRangeFast_sound endA_vst_chk_187 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_188 (by omega) (by omega))))
      else
        if h : i < 24569 then
          if h : i < 22657 then
            if h : i < 21624 then
              (if h : i < 21224 then (if h : i < 21008 then (if h : i < 20910 then checkRangeFast_sound endA_vst_chk_189 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_190 (by omega) (by omega)) else (if h : i < 21109 then checkRangeFast_sound endA_vst_chk_191 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_192 (by omega) (by omega))) else (if h : i < 21428 then (if h : i < 21324 then checkRangeFast_sound endA_vst_chk_193 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_194 (by omega) (by omega)) else (if h : i < 21528 then checkRangeFast_sound endA_vst_chk_195 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_196 (by omega) (by omega))))
            else
              (if h : i < 22124 then (if h : i < 21856 then (if h : i < 21760 then checkRangeFast_sound endA_vst_chk_197 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_198 (by omega) (by omega)) else (if h : i < 21999 then checkRangeFast_sound endA_vst_chk_199 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_200 (by omega) (by omega))) else (if h : i < 22356 then (if h : i < 22256 then checkRangeFast_sound endA_vst_chk_201 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_202 (by omega) (by omega)) else (if h : i < 22461 then checkRangeFast_sound endA_vst_chk_203 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_204 (by omega) (by omega))))
          else
            if h : i < 23672 then
              (if h : i < 23251 then (if h : i < 22986 then (if h : i < 22822 then checkRangeFast_sound endA_vst_chk_205 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_206 (by omega) (by omega)) else (if h : i < 23124 then checkRangeFast_sound endA_vst_chk_207 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_208 (by omega) (by omega))) else (if h : i < 23481 then (if h : i < 23385 then checkRangeFast_sound endA_vst_chk_209 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_210 (by omega) (by omega)) else (if h : i < 23570 then checkRangeFast_sound endA_vst_chk_211 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_212 (by omega) (by omega))))
            else
              (if h : i < 24076 then (if h : i < 23872 then (if h : i < 23775 then checkRangeFast_sound endA_vst_chk_213 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_214 (by omega) (by omega)) else (if h : i < 23972 then checkRangeFast_sound endA_vst_chk_215 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_216 (by omega) (by omega))) else (if h : i < 24302 then (if h : i < 24207 then checkRangeFast_sound endA_vst_chk_217 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_218 (by omega) (by omega)) else (if h : i < 24430 then checkRangeFast_sound endA_vst_chk_219 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_220 (by omega) (by omega))))
        else
          if h : i < 26586 then
            if h : i < 25629 then
              (if h : i < 25181 then (if h : i < 24801 then (if h : i < 24669 then checkRangeFast_sound endA_vst_chk_221 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_222 (by omega) (by omega)) else (if h : i < 24985 then checkRangeFast_sound endA_vst_chk_223 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_224 (by omega) (by omega))) else (if h : i < 25395 then (if h : i < 25291 then checkRangeFast_sound endA_vst_chk_225 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_226 (by omega) (by omega)) else (if h : i < 25522 then checkRangeFast_sound endA_vst_chk_227 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_228 (by omega) (by omega))))
            else
              (if h : i < 26093 then (if h : i < 25875 then (if h : i < 25745 then checkRangeFast_sound endA_vst_chk_229 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_230 (by omega) (by omega)) else (if h : i < 25988 then checkRangeFast_sound endA_vst_chk_231 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_232 (by omega) (by omega))) else (if h : i < 26318 then (if h : i < 26225 then checkRangeFast_sound endA_vst_chk_233 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_234 (by omega) (by omega)) else (if h : i < 26467 then checkRangeFast_sound endA_vst_chk_235 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_236 (by omega) (by omega))))
          else
            if h : i < 27703 then
              (if h : i < 27203 then (if h : i < 26895 then (if h : i < 26695 then checkRangeFast_sound endA_vst_chk_237 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_238 (by omega) (by omega)) else (if h : i < 27051 then checkRangeFast_sound endA_vst_chk_239 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_240 (by omega) (by omega))) else (if h : i < 27489 then (if h : i < 27342 then checkRangeFast_sound endA_vst_chk_241 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_242 (by omega) (by omega)) else (if h : i < 27605 then checkRangeFast_sound endA_vst_chk_243 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_244 (by omega) (by omega))))
            else
              (if h : i < 28126 then (if h : i < 27912 then (if h : i < 27809 then checkRangeFast_sound endA_vst_chk_245 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_246 (by omega) (by omega)) else (if h : i < 28004 then checkRangeFast_sound endA_vst_chk_247 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_248 (by omega) (by omega))) else (if h : i < 28329 then (if h : i < 28220 then checkRangeFast_sound endA_vst_chk_249 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_250 (by omega) (by omega)) else (if h : i < 28452 then checkRangeFast_sound endA_vst_chk_251 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_252 (by omega) (by omega))))
  else
    if h : i < 45262 then
      if h : i < 36849 then
        if h : i < 32706 then
          if h : i < 30529 then
            if h : i < 29579 then
              (if h : i < 28966 then (if h : i < 28655 then checkRangeFast_sound endA_vst_chk_253 (by omega) (by omega) else (if h : i < 28766 then checkRangeFast_sound endA_vst_chk_254 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_255 (by omega) (by omega))) else (if h : i < 29306 then (if h : i < 29141 then checkRangeFast_sound endA_vst_chk_256 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_257 (by omega) (by omega)) else (if h : i < 29452 then checkRangeFast_sound endA_vst_chk_258 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_259 (by omega) (by omega))))
            else
              (if h : i < 30037 then (if h : i < 29801 then (if h : i < 29706 then checkRangeFast_sound endA_vst_chk_260 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_261 (by omega) (by omega)) else (if h : i < 29912 then checkRangeFast_sound endA_vst_chk_262 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_263 (by omega) (by omega))) else (if h : i < 30274 then (if h : i < 30177 then checkRangeFast_sound endA_vst_chk_264 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_265 (by omega) (by omega)) else (if h : i < 30401 then checkRangeFast_sound endA_vst_chk_266 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_267 (by omega) (by omega))))
          else
            if h : i < 31636 then
              (if h : i < 31031 then (if h : i < 30771 then (if h : i < 30649 then checkRangeFast_sound endA_vst_chk_268 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_269 (by omega) (by omega)) else (if h : i < 30876 then checkRangeFast_sound endA_vst_chk_270 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_271 (by omega) (by omega))) else (if h : i < 31270 then (if h : i < 31143 then checkRangeFast_sound endA_vst_chk_272 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_273 (by omega) (by omega)) else (if h : i < 31462 then checkRangeFast_sound endA_vst_chk_274 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_275 (by omega) (by omega))))
            else
              (if h : i < 32167 then (if h : i < 31922 then (if h : i < 31804 then checkRangeFast_sound endA_vst_chk_276 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_277 (by omega) (by omega)) else (if h : i < 32045 then checkRangeFast_sound endA_vst_chk_278 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_279 (by omega) (by omega))) else (if h : i < 32441 then (if h : i < 32306 then checkRangeFast_sound endA_vst_chk_280 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_281 (by omega) (by omega)) else (if h : i < 32573 then checkRangeFast_sound endA_vst_chk_282 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_283 (by omega) (by omega))))
        else
          if h : i < 34986 then
            if h : i < 33834 then
              (if h : i < 33299 then (if h : i < 33018 then (if h : i < 32856 then checkRangeFast_sound endA_vst_chk_284 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_285 (by omega) (by omega)) else (if h : i < 33167 then checkRangeFast_sound endA_vst_chk_286 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_287 (by omega) (by omega))) else (if h : i < 33561 then (if h : i < 33431 then checkRangeFast_sound endA_vst_chk_288 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_289 (by omega) (by omega)) else (if h : i < 33700 then checkRangeFast_sound endA_vst_chk_290 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_291 (by omega) (by omega))))
            else
              (if h : i < 34370 then (if h : i < 34102 then (if h : i < 33956 then checkRangeFast_sound endA_vst_chk_292 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_293 (by omega) (by omega)) else (if h : i < 34233 then checkRangeFast_sound endA_vst_chk_294 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_295 (by omega) (by omega))) else (if h : i < 34683 then (if h : i < 34493 then checkRangeFast_sound endA_vst_chk_296 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_297 (by omega) (by omega)) else (if h : i < 34845 then checkRangeFast_sound endA_vst_chk_298 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_299 (by omega) (by omega))))
          else
            if h : i < 35924 then
              (if h : i < 35514 then (if h : i < 35240 then (if h : i < 35120 then checkRangeFast_sound endA_vst_chk_300 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_301 (by omega) (by omega)) else (if h : i < 35372 then checkRangeFast_sound endA_vst_chk_302 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_303 (by omega) (by omega))) else (if h : i < 35741 then (if h : i < 35640 then checkRangeFast_sound endA_vst_chk_304 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_305 (by omega) (by omega)) else (if h : i < 35818 then checkRangeFast_sound endA_vst_chk_306 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_307 (by omega) (by omega))))
            else
              (if h : i < 36367 then (if h : i < 36150 then (if h : i < 36045 then checkRangeFast_sound endA_vst_chk_308 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_309 (by omega) (by omega)) else (if h : i < 36250 then checkRangeFast_sound endA_vst_chk_310 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_311 (by omega) (by omega))) else (if h : i < 36627 then (if h : i < 36492 then checkRangeFast_sound endA_vst_chk_312 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_313 (by omega) (by omega)) else (if h : i < 36715 then checkRangeFast_sound endA_vst_chk_314 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_315 (by omega) (by omega))))
      else
        if h : i < 40844 then
          if h : i < 38851 then
            if h : i < 37775 then
              (if h : i < 37241 then (if h : i < 36960 then checkRangeFast_sound endA_vst_chk_316 (by omega) (by omega) else (if h : i < 37120 then checkRangeFast_sound endA_vst_chk_317 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_318 (by omega) (by omega))) else (if h : i < 37522 then (if h : i < 37389 then checkRangeFast_sound endA_vst_chk_319 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_320 (by omega) (by omega)) else (if h : i < 37666 then checkRangeFast_sound endA_vst_chk_321 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_322 (by omega) (by omega))))
            else
              (if h : i < 38324 then (if h : i < 38053 then (if h : i < 37932 then checkRangeFast_sound endA_vst_chk_323 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_324 (by omega) (by omega)) else (if h : i < 38196 then checkRangeFast_sound endA_vst_chk_325 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_326 (by omega) (by omega))) else (if h : i < 38601 then (if h : i < 38468 then checkRangeFast_sound endA_vst_chk_327 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_328 (by omega) (by omega)) else (if h : i < 38698 then checkRangeFast_sound endA_vst_chk_329 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_330 (by omega) (by omega))))
          else
            if h : i < 39848 then
              (if h : i < 39379 then (if h : i < 39128 then (if h : i < 38991 then checkRangeFast_sound endA_vst_chk_331 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_332 (by omega) (by omega)) else (if h : i < 39261 then checkRangeFast_sound endA_vst_chk_333 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_334 (by omega) (by omega))) else (if h : i < 39610 then (if h : i < 39491 then checkRangeFast_sound endA_vst_chk_335 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_336 (by omega) (by omega)) else (if h : i < 39721 then checkRangeFast_sound endA_vst_chk_337 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_338 (by omega) (by omega))))
            else
              (if h : i < 40374 then (if h : i < 40083 then (if h : i < 39964 then checkRangeFast_sound endA_vst_chk_339 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_340 (by omega) (by omega)) else (if h : i < 40231 then checkRangeFast_sound endA_vst_chk_341 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_342 (by omega) (by omega))) else (if h : i < 40595 then (if h : i < 40475 then checkRangeFast_sound endA_vst_chk_343 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_344 (by omega) (by omega)) else (if h : i < 40744 then checkRangeFast_sound endA_vst_chk_345 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_346 (by omega) (by omega))))
        else
          if h : i < 42962 then
            if h : i < 41921 then
              (if h : i < 41340 then (if h : i < 41096 then (if h : i < 40960 then checkRangeFast_sound endA_vst_chk_347 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_348 (by omega) (by omega)) else (if h : i < 41216 then checkRangeFast_sound endA_vst_chk_349 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_350 (by omega) (by omega))) else (if h : i < 41602 then (if h : i < 41468 then checkRangeFast_sound endA_vst_chk_351 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_352 (by omega) (by omega)) else (if h : i < 41770 then checkRangeFast_sound endA_vst_chk_353 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_354 (by omega) (by omega))))
            else
              (if h : i < 42449 then (if h : i < 42173 then (if h : i < 42029 then checkRangeFast_sound endA_vst_chk_355 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_356 (by omega) (by omega)) else (if h : i < 42302 then checkRangeFast_sound endA_vst_chk_357 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_358 (by omega) (by omega))) else (if h : i < 42703 then (if h : i < 42586 then checkRangeFast_sound endA_vst_chk_359 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_360 (by omega) (by omega)) else (if h : i < 42818 then checkRangeFast_sound endA_vst_chk_361 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_362 (by omega) (by omega))))
          else
            if h : i < 44062 then
              (if h : i < 43522 then (if h : i < 43240 then (if h : i < 43071 then checkRangeFast_sound endA_vst_chk_363 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_364 (by omega) (by omega)) else (if h : i < 43351 then checkRangeFast_sound endA_vst_chk_365 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_366 (by omega) (by omega))) else (if h : i < 43811 then (if h : i < 43645 then checkRangeFast_sound endA_vst_chk_367 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_368 (by omega) (by omega)) else (if h : i < 43950 then checkRangeFast_sound endA_vst_chk_369 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_370 (by omega) (by omega))))
            else
              (if h : i < 44636 then (if h : i < 44331 then (if h : i < 44208 then checkRangeFast_sound endA_vst_chk_371 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_372 (by omega) (by omega)) else (if h : i < 44499 then checkRangeFast_sound endA_vst_chk_373 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_374 (by omega) (by omega))) else (if h : i < 44954 then (if h : i < 44817 then checkRangeFast_sound endA_vst_chk_375 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_376 (by omega) (by omega)) else (if h : i < 45120 then checkRangeFast_sound endA_vst_chk_377 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_378 (by omega) (by omega))))
    else
      if h : i < 54478 then
        if h : i < 49728 then
          if h : i < 47292 then
            if h : i < 46227 then
              (if h : i < 45651 then (if h : i < 45384 then checkRangeFast_sound endA_vst_chk_379 (by omega) (by omega) else (if h : i < 45541 then checkRangeFast_sound endA_vst_chk_380 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_381 (by omega) (by omega))) else (if h : i < 45972 then (if h : i < 45820 then checkRangeFast_sound endA_vst_chk_382 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_383 (by omega) (by omega)) else (if h : i < 46098 then checkRangeFast_sound endA_vst_chk_384 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_385 (by omega) (by omega))))
            else
              (if h : i < 46743 then (if h : i < 46496 then (if h : i < 46360 then checkRangeFast_sound endA_vst_chk_386 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_387 (by omega) (by omega)) else (if h : i < 46623 then checkRangeFast_sound endA_vst_chk_388 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_389 (by omega) (by omega))) else (if h : i < 47017 then (if h : i < 46896 then checkRangeFast_sound endA_vst_chk_390 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_391 (by omega) (by omega)) else (if h : i < 47140 then checkRangeFast_sound endA_vst_chk_392 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_393 (by omega) (by omega))))
          else
            if h : i < 48466 then
              (if h : i < 47885 then (if h : i < 47601 then (if h : i < 47426 then checkRangeFast_sound endA_vst_chk_394 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_395 (by omega) (by omega)) else (if h : i < 47756 then checkRangeFast_sound endA_vst_chk_396 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_397 (by omega) (by omega))) else (if h : i < 48154 then (if h : i < 48025 then checkRangeFast_sound endA_vst_chk_398 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_399 (by omega) (by omega)) else (if h : i < 48299 then checkRangeFast_sound endA_vst_chk_400 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_401 (by omega) (by omega))))
            else
              (if h : i < 49096 then (if h : i < 48768 then (if h : i < 48628 then checkRangeFast_sound endA_vst_chk_402 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_403 (by omega) (by omega)) else (if h : i < 48935 then checkRangeFast_sound endA_vst_chk_404 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_405 (by omega) (by omega))) else (if h : i < 49391 then (if h : i < 49230 then checkRangeFast_sound endA_vst_chk_406 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_407 (by omega) (by omega)) else (if h : i < 49547 then checkRangeFast_sound endA_vst_chk_408 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_409 (by omega) (by omega))))
        else
          if h : i < 52230 then
            if h : i < 50805 then
              (if h : i < 50231 then (if h : i < 49998 then (if h : i < 49884 then checkRangeFast_sound endA_vst_chk_410 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_411 (by omega) (by omega)) else (if h : i < 50114 then checkRangeFast_sound endA_vst_chk_412 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_413 (by omega) (by omega))) else (if h : i < 50508 then (if h : i < 50379 then checkRangeFast_sound endA_vst_chk_414 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_415 (by omega) (by omega)) else (if h : i < 50646 then checkRangeFast_sound endA_vst_chk_416 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_417 (by omega) (by omega))))
            else
              (if h : i < 51568 then (if h : i < 51248 then (if h : i < 51096 then checkRangeFast_sound endA_vst_chk_418 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_419 (by omega) (by omega)) else (if h : i < 51408 then checkRangeFast_sound endA_vst_chk_420 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_421 (by omega) (by omega))) else (if h : i < 51916 then (if h : i < 51732 then checkRangeFast_sound endA_vst_chk_422 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_423 (by omega) (by omega)) else (if h : i < 52082 then checkRangeFast_sound endA_vst_chk_424 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_425 (by omega) (by omega))))
          else
            if h : i < 53340 then
              (if h : i < 52813 then (if h : i < 52549 then (if h : i < 52394 then checkRangeFast_sound endA_vst_chk_426 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_427 (by omega) (by omega)) else (if h : i < 52694 then checkRangeFast_sound endA_vst_chk_428 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_429 (by omega) (by omega))) else (if h : i < 53065 then (if h : i < 52959 then checkRangeFast_sound endA_vst_chk_430 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_431 (by omega) (by omega)) else (if h : i < 53203 then checkRangeFast_sound endA_vst_chk_432 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_433 (by omega) (by omega))))
            else
              (if h : i < 53946 then (if h : i < 53601 then (if h : i < 53479 then checkRangeFast_sound endA_vst_chk_434 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_435 (by omega) (by omega)) else (if h : i < 53804 then checkRangeFast_sound endA_vst_chk_436 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_437 (by omega) (by omega))) else (if h : i < 54231 then (if h : i < 54096 then checkRangeFast_sound endA_vst_chk_438 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_439 (by omega) (by omega)) else (if h : i < 54343 then checkRangeFast_sound endA_vst_chk_440 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_441 (by omega) (by omega))))
      else
        if h : i < 59045 then
          if h : i < 56783 then
            if h : i < 55684 then
              (if h : i < 55074 then (if h : i < 54776 then (if h : i < 54633 then checkRangeFast_sound endA_vst_chk_442 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_443 (by omega) (by omega)) else (if h : i < 54910 then checkRangeFast_sound endA_vst_chk_444 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_445 (by omega) (by omega))) else (if h : i < 55353 then (if h : i < 55212 then checkRangeFast_sound endA_vst_chk_446 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_447 (by omega) (by omega)) else (if h : i < 55509 then checkRangeFast_sound endA_vst_chk_448 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_449 (by omega) (by omega))))
            else
              (if h : i < 56239 then (if h : i < 55983 then (if h : i < 55848 then checkRangeFast_sound endA_vst_chk_450 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_451 (by omega) (by omega)) else (if h : i < 56110 then checkRangeFast_sound endA_vst_chk_452 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_453 (by omega) (by omega))) else (if h : i < 56495 then (if h : i < 56356 then checkRangeFast_sound endA_vst_chk_454 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_455 (by omega) (by omega)) else (if h : i < 56657 then checkRangeFast_sound endA_vst_chk_456 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_457 (by omega) (by omega))))
          else
            if h : i < 57931 then
              (if h : i < 57346 then (if h : i < 57091 then (if h : i < 56939 then checkRangeFast_sound endA_vst_chk_458 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_459 (by omega) (by omega)) else (if h : i < 57234 then checkRangeFast_sound endA_vst_chk_460 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_461 (by omega) (by omega))) else (if h : i < 57641 then (if h : i < 57513 then checkRangeFast_sound endA_vst_chk_462 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_463 (by omega) (by omega)) else (if h : i < 57768 then checkRangeFast_sound endA_vst_chk_464 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_465 (by omega) (by omega))))
            else
              (if h : i < 58565 then (if h : i < 58219 then (if h : i < 58076 then checkRangeFast_sound endA_vst_chk_466 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_467 (by omega) (by omega)) else (if h : i < 58389 then checkRangeFast_sound endA_vst_chk_468 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_469 (by omega) (by omega))) else (if h : i < 58817 then (if h : i < 58684 then checkRangeFast_sound endA_vst_chk_470 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_471 (by omega) (by omega)) else (if h : i < 58941 then checkRangeFast_sound endA_vst_chk_472 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_473 (by omega) (by omega))))
        else
          if h : i < 61389 then
            if h : i < 60233 then
              (if h : i < 59611 then (if h : i < 59333 then (if h : i < 59216 then checkRangeFast_sound endA_vst_chk_474 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_475 (by omega) (by omega)) else (if h : i < 59448 then checkRangeFast_sound endA_vst_chk_476 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_477 (by omega) (by omega))) else (if h : i < 59893 then (if h : i < 59765 then checkRangeFast_sound endA_vst_chk_478 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_479 (by omega) (by omega)) else (if h : i < 60088 then checkRangeFast_sound endA_vst_chk_480 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_481 (by omega) (by omega))))
            else
              (if h : i < 60767 then (if h : i < 60493 then (if h : i < 60374 then checkRangeFast_sound endA_vst_chk_482 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_483 (by omega) (by omega)) else (if h : i < 60634 then checkRangeFast_sound endA_vst_chk_484 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_485 (by omega) (by omega))) else (if h : i < 61085 then (if h : i < 60921 then checkRangeFast_sound endA_vst_chk_486 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_487 (by omega) (by omega)) else (if h : i < 61247 then checkRangeFast_sound endA_vst_chk_488 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_489 (by omega) (by omega))))
          else
            if h : i < 62608 then
              (if h : i < 61947 then (if h : i < 61660 then (if h : i < 61523 then checkRangeFast_sound endA_vst_chk_490 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_491 (by omega) (by omega)) else (if h : i < 61792 then checkRangeFast_sound endA_vst_chk_492 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_493 (by omega) (by omega))) else (if h : i < 62283 then (if h : i < 62131 then checkRangeFast_sound endA_vst_chk_494 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_495 (by omega) (by omega)) else (if h : i < 62469 then checkRangeFast_sound endA_vst_chk_496 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_497 (by omega) (by omega))))
            else
              (if h : i < 63246 then (if h : i < 62895 then (if h : i < 62745 then checkRangeFast_sound endA_vst_chk_498 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_499 (by omega) (by omega)) else (if h : i < 63063 then checkRangeFast_sound endA_vst_chk_500 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_501 (by omega) (by omega))) else (if h : i < 63637 then (if h : i < 63438 then checkRangeFast_sound endA_vst_chk_502 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_503 (by omega) (by omega)) else (if h : i < 63806 then checkRangeFast_sound endA_vst_chk_504 (by omega) (by omega) else checkRangeFast_sound endA_vst_chk_505 (by omega) (by omega))))

private theorem endA_pe_all : ∀ i < 22707, (checkPEdgeByVStepAt endA_Mv endA_pools endA_vStep endA_peByP1) i = true := fun i hi =>
  if h : i < 10977 then
    if h : i < 5502 then
      if h : i < 2921 then
        if h : i < 1438 then
          if h : i < 847 then
            (if h : i < 514 then (if h : i < 307 then (if h : i < 172 then checkRangeFast_sound endA_pe_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_1 (by omega) (by omega)) else (if h : i < 412 then checkRangeFast_sound endA_pe_chk_2 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_3 (by omega) (by omega))) else (if h : i < 672 then (if h : i < 590 then checkRangeFast_sound endA_pe_chk_4 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_5 (by omega) (by omega)) else (if h : i < 759 then checkRangeFast_sound endA_pe_chk_6 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_7 (by omega) (by omega))))
          else
            (if h : i < 1130 then (if h : i < 986 then (if h : i < 912 then checkRangeFast_sound endA_pe_chk_8 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_9 (by omega) (by omega)) else (if h : i < 1053 then checkRangeFast_sound endA_pe_chk_10 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_11 (by omega) (by omega))) else (if h : i < 1276 then (if h : i < 1205 then checkRangeFast_sound endA_pe_chk_12 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_13 (by omega) (by omega)) else (if h : i < 1354 then checkRangeFast_sound endA_pe_chk_14 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_15 (by omega) (by omega))))
        else
          if h : i < 2259 then
            (if h : i < 1875 then (if h : i < 1633 then (if h : i < 1530 then checkRangeFast_sound endA_pe_chk_16 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_17 (by omega) (by omega)) else (if h : i < 1798 then checkRangeFast_sound endA_pe_chk_18 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_19 (by omega) (by omega))) else (if h : i < 2074 then (if h : i < 1983 then checkRangeFast_sound endA_pe_chk_20 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_21 (by omega) (by omega)) else (if h : i < 2157 then checkRangeFast_sound endA_pe_chk_22 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_23 (by omega) (by omega))))
          else
            if h : i < 2560 then
              (if h : i < 2408 then (if h : i < 2332 then checkRangeFast_sound endA_pe_chk_24 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_25 (by omega) (by omega)) else (if h : i < 2491 then checkRangeFast_sound endA_pe_chk_26 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_27 (by omega) (by omega)))
            else
              (if h : i < 2703 then (if h : i < 2635 then checkRangeFast_sound endA_pe_chk_28 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_29 (by omega) (by omega)) else (if h : i < 2774 then checkRangeFast_sound endA_pe_chk_30 (by omega) (by omega) else (if h : i < 2837 then checkRangeFast_sound endA_pe_chk_31 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_32 (by omega) (by omega))))
      else
        if h : i < 4299 then
          if h : i < 3766 then
            (if h : i < 3254 then (if h : i < 3068 then (if h : i < 2986 then checkRangeFast_sound endA_pe_chk_33 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_34 (by omega) (by omega)) else (if h : i < 3157 then checkRangeFast_sound endA_pe_chk_35 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_36 (by omega) (by omega))) else (if h : i < 3517 then (if h : i < 3350 then checkRangeFast_sound endA_pe_chk_37 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_38 (by omega) (by omega)) else (if h : i < 3667 then checkRangeFast_sound endA_pe_chk_39 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_40 (by omega) (by omega))))
          else
            (if h : i < 4061 then (if h : i < 3923 then (if h : i < 3852 then checkRangeFast_sound endA_pe_chk_41 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_42 (by omega) (by omega)) else (if h : i < 4001 then checkRangeFast_sound endA_pe_chk_43 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_44 (by omega) (by omega))) else (if h : i < 4195 then (if h : i < 4129 then checkRangeFast_sound endA_pe_chk_45 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_46 (by omega) (by omega)) else (if h : i < 4249 then checkRangeFast_sound endA_pe_chk_47 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_48 (by omega) (by omega))))
        else
          if h : i < 4780 then
            (if h : i < 4538 then (if h : i < 4424 then (if h : i < 4366 then checkRangeFast_sound endA_pe_chk_49 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_50 (by omega) (by omega)) else (if h : i < 4484 then checkRangeFast_sound endA_pe_chk_51 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_52 (by omega) (by omega))) else (if h : i < 4654 then (if h : i < 4593 then checkRangeFast_sound endA_pe_chk_53 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_54 (by omega) (by omega)) else (if h : i < 4719 then checkRangeFast_sound endA_pe_chk_55 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_56 (by omega) (by omega))))
          else
            if h : i < 5102 then
              (if h : i < 4920 then (if h : i < 4859 then checkRangeFast_sound endA_pe_chk_57 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_58 (by omega) (by omega)) else (if h : i < 5005 then checkRangeFast_sound endA_pe_chk_59 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_60 (by omega) (by omega)))
            else
              (if h : i < 5311 then (if h : i < 5212 then checkRangeFast_sound endA_pe_chk_61 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_62 (by omega) (by omega)) else (if h : i < 5376 then checkRangeFast_sound endA_pe_chk_63 (by omega) (by omega) else (if h : i < 5444 then checkRangeFast_sound endA_pe_chk_64 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_65 (by omega) (by omega))))
    else
      if h : i < 8229 then
        if h : i < 6355 then
          if h : i < 5930 then
            (if h : i < 5724 then (if h : i < 5620 then (if h : i < 5560 then checkRangeFast_sound endA_pe_chk_66 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_67 (by omega) (by omega)) else (if h : i < 5674 then checkRangeFast_sound endA_pe_chk_68 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_69 (by omega) (by omega))) else (if h : i < 5829 then (if h : i < 5775 then checkRangeFast_sound endA_pe_chk_70 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_71 (by omega) (by omega)) else (if h : i < 5884 then checkRangeFast_sound endA_pe_chk_72 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_73 (by omega) (by omega))))
          else
            (if h : i < 6148 then (if h : i < 6034 then (if h : i < 5975 then checkRangeFast_sound endA_pe_chk_74 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_75 (by omega) (by omega)) else (if h : i < 6091 then checkRangeFast_sound endA_pe_chk_76 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_77 (by omega) (by omega))) else (if h : i < 6243 then (if h : i < 6191 then checkRangeFast_sound endA_pe_chk_78 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_79 (by omega) (by omega)) else (if h : i < 6297 then checkRangeFast_sound endA_pe_chk_80 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_81 (by omega) (by omega))))
        else
          if h : i < 7213 then
            (if h : i < 6778 then (if h : i < 6466 then (if h : i < 6408 then checkRangeFast_sound endA_pe_chk_82 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_83 (by omega) (by omega)) else (if h : i < 6622 then checkRangeFast_sound endA_pe_chk_84 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_85 (by omega) (by omega))) else (if h : i < 7004 then (if h : i < 6903 then checkRangeFast_sound endA_pe_chk_86 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_87 (by omega) (by omega)) else (if h : i < 7110 then checkRangeFast_sound endA_pe_chk_88 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_89 (by omega) (by omega))))
          else
            if h : i < 7636 then
              (if h : i < 7407 then (if h : i < 7308 then checkRangeFast_sound endA_pe_chk_90 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_91 (by omega) (by omega)) else (if h : i < 7479 then checkRangeFast_sound endA_pe_chk_92 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_93 (by omega) (by omega)))
            else
              (if h : i < 7909 then (if h : i < 7790 then checkRangeFast_sound endA_pe_chk_94 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_95 (by omega) (by omega)) else (if h : i < 8023 then checkRangeFast_sound endA_pe_chk_96 (by omega) (by omega) else (if h : i < 8127 then checkRangeFast_sound endA_pe_chk_97 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_98 (by omega) (by omega))))
      else
        if h : i < 9685 then
          if h : i < 8930 then
            (if h : i < 8638 then (if h : i < 8426 then (if h : i < 8337 then checkRangeFast_sound endA_pe_chk_99 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_100 (by omega) (by omega)) else (if h : i < 8533 then checkRangeFast_sound endA_pe_chk_101 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_102 (by omega) (by omega))) else (if h : i < 8808 then (if h : i < 8737 then checkRangeFast_sound endA_pe_chk_103 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_104 (by omega) (by omega)) else (if h : i < 8872 then checkRangeFast_sound endA_pe_chk_105 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_106 (by omega) (by omega))))
          else
            if h : i < 9221 then
              (if h : i < 9067 then (if h : i < 8990 then checkRangeFast_sound endA_pe_chk_107 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_108 (by omega) (by omega)) else (if h : i < 9120 then checkRangeFast_sound endA_pe_chk_109 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_110 (by omega) (by omega)))
            else
              (if h : i < 9435 then (if h : i < 9344 then checkRangeFast_sound endA_pe_chk_111 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_112 (by omega) (by omega)) else (if h : i < 9523 then checkRangeFast_sound endA_pe_chk_113 (by omega) (by omega) else (if h : i < 9595 then checkRangeFast_sound endA_pe_chk_114 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_115 (by omega) (by omega))))
        else
          if h : i < 10330 then
            (if h : i < 10068 then (if h : i < 9872 then (if h : i < 9770 then checkRangeFast_sound endA_pe_chk_116 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_117 (by omega) (by omega)) else (if h : i < 9992 then checkRangeFast_sound endA_pe_chk_118 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_119 (by omega) (by omega))) else (if h : i < 10203 then (if h : i < 10132 then checkRangeFast_sound endA_pe_chk_120 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_121 (by omega) (by omega)) else (if h : i < 10260 then checkRangeFast_sound endA_pe_chk_122 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_123 (by omega) (by omega))))
          else
            if h : i < 10675 then
              (if h : i < 10510 then (if h : i < 10401 then checkRangeFast_sound endA_pe_chk_124 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_125 (by omega) (by omega)) else (if h : i < 10598 then checkRangeFast_sound endA_pe_chk_126 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_127 (by omega) (by omega)))
            else
              (if h : i < 10815 then (if h : i < 10748 then checkRangeFast_sound endA_pe_chk_128 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_129 (by omega) (by omega)) else (if h : i < 10866 then checkRangeFast_sound endA_pe_chk_130 (by omega) (by omega) else (if h : i < 10924 then checkRangeFast_sound endA_pe_chk_131 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_132 (by omega) (by omega))))
  else
    if h : i < 16898 then
      if h : i < 13831 then
        if h : i < 12315 then
          if h : i < 11667 then
            (if h : i < 11316 then (if h : i < 11184 then (if h : i < 11103 then checkRangeFast_sound endA_pe_chk_133 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_134 (by omega) (by omega)) else (if h : i < 11252 then checkRangeFast_sound endA_pe_chk_135 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_136 (by omega) (by omega))) else (if h : i < 11466 then (if h : i < 11378 then checkRangeFast_sound endA_pe_chk_137 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_138 (by omega) (by omega)) else (if h : i < 11597 then checkRangeFast_sound endA_pe_chk_139 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_140 (by omega) (by omega))))
          else
            (if h : i < 11974 then (if h : i < 11777 then (if h : i < 11731 then checkRangeFast_sound endA_pe_chk_141 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_142 (by omega) (by omega)) else (if h : i < 11844 then checkRangeFast_sound endA_pe_chk_143 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_144 (by omega) (by omega))) else (if h : i < 12155 then (if h : i < 12066 then checkRangeFast_sound endA_pe_chk_145 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_146 (by omega) (by omega)) else (if h : i < 12233 then checkRangeFast_sound endA_pe_chk_147 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_148 (by omega) (by omega))))
        else
          if h : i < 12980 then
            (if h : i < 12707 then (if h : i < 12530 then (if h : i < 12396 then checkRangeFast_sound endA_pe_chk_149 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_150 (by omega) (by omega)) else (if h : i < 12627 then checkRangeFast_sound endA_pe_chk_151 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_152 (by omega) (by omega))) else (if h : i < 12842 then (if h : i < 12783 then checkRangeFast_sound endA_pe_chk_153 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_154 (by omega) (by omega)) else (if h : i < 12910 then checkRangeFast_sound endA_pe_chk_155 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_156 (by omega) (by omega))))
          else
            if h : i < 13370 then
              (if h : i < 13122 then (if h : i < 13046 then checkRangeFast_sound endA_pe_chk_157 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_158 (by omega) (by omega)) else (if h : i < 13277 then checkRangeFast_sound endA_pe_chk_159 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_160 (by omega) (by omega)))
            else
              (if h : i < 13521 then (if h : i < 13445 then checkRangeFast_sound endA_pe_chk_161 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_162 (by omega) (by omega)) else (if h : i < 13674 then checkRangeFast_sound endA_pe_chk_163 (by omega) (by omega) else (if h : i < 13764 then checkRangeFast_sound endA_pe_chk_164 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_165 (by omega) (by omega))))
      else
        if h : i < 15385 then
          if h : i < 14580 then
            (if h : i < 14149 then (if h : i < 13951 then (if h : i < 13897 then checkRangeFast_sound endA_pe_chk_166 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_167 (by omega) (by omega)) else (if h : i < 14006 then checkRangeFast_sound endA_pe_chk_168 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_169 (by omega) (by omega))) else (if h : i < 14375 then (if h : i < 14271 then checkRangeFast_sound endA_pe_chk_170 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_171 (by omega) (by omega)) else (if h : i < 14477 then checkRangeFast_sound endA_pe_chk_172 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_173 (by omega) (by omega))))
          else
            if h : i < 14942 then
              (if h : i < 14803 then (if h : i < 14723 then checkRangeFast_sound endA_pe_chk_174 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_175 (by omega) (by omega)) else (if h : i < 14874 then checkRangeFast_sound endA_pe_chk_176 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_177 (by omega) (by omega)))
            else
              (if h : i < 15074 then (if h : i < 15008 then checkRangeFast_sound endA_pe_chk_178 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_179 (by omega) (by omega)) else (if h : i < 15143 then checkRangeFast_sound endA_pe_chk_180 (by omega) (by omega) else (if h : i < 15274 then checkRangeFast_sound endA_pe_chk_181 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_182 (by omega) (by omega))))
        else
          if h : i < 16114 then
            (if h : i < 15703 then (if h : i < 15547 then (if h : i < 15466 then checkRangeFast_sound endA_pe_chk_183 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_184 (by omega) (by omega)) else (if h : i < 15628 then checkRangeFast_sound endA_pe_chk_185 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_186 (by omega) (by omega))) else (if h : i < 15915 then (if h : i < 15775 then checkRangeFast_sound endA_pe_chk_187 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_188 (by omega) (by omega)) else (if h : i < 16017 then checkRangeFast_sound endA_pe_chk_189 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_190 (by omega) (by omega))))
          else
            if h : i < 16465 then
              (if h : i < 16282 then (if h : i < 16196 then checkRangeFast_sound endA_pe_chk_191 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_192 (by omega) (by omega)) else (if h : i < 16362 then checkRangeFast_sound endA_pe_chk_193 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_194 (by omega) (by omega)))
            else
              (if h : i < 16704 then (if h : i < 16617 then checkRangeFast_sound endA_pe_chk_195 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_196 (by omega) (by omega)) else (if h : i < 16776 then checkRangeFast_sound endA_pe_chk_197 (by omega) (by omega) else (if h : i < 16840 then checkRangeFast_sound endA_pe_chk_198 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_199 (by omega) (by omega))))
    else
      if h : i < 19736 then
        if h : i < 18294 then
          if h : i < 17545 then
            (if h : i < 17191 then (if h : i < 17084 then (if h : i < 17000 then checkRangeFast_sound endA_pe_chk_200 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_201 (by omega) (by omega)) else (if h : i < 17140 then checkRangeFast_sound endA_pe_chk_202 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_203 (by omega) (by omega))) else (if h : i < 17289 then (if h : i < 17243 then checkRangeFast_sound endA_pe_chk_204 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_205 (by omega) (by omega)) else (if h : i < 17423 then checkRangeFast_sound endA_pe_chk_206 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_207 (by omega) (by omega))))
          else
            (if h : i < 17942 then (if h : i < 17788 then (if h : i < 17659 then checkRangeFast_sound endA_pe_chk_208 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_209 (by omega) (by omega)) else (if h : i < 17845 then checkRangeFast_sound endA_pe_chk_210 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_211 (by omega) (by omega))) else (if h : i < 18131 then (if h : i < 18030 then checkRangeFast_sound endA_pe_chk_212 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_213 (by omega) (by omega)) else (if h : i < 18223 then checkRangeFast_sound endA_pe_chk_214 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_215 (by omega) (by omega))))
        else
          if h : i < 18927 then
            (if h : i < 18670 then (if h : i < 18441 then (if h : i < 18356 then checkRangeFast_sound endA_pe_chk_216 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_217 (by omega) (by omega)) else (if h : i < 18579 then checkRangeFast_sound endA_pe_chk_218 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_219 (by omega) (by omega))) else (if h : i < 18797 then (if h : i < 18733 then checkRangeFast_sound endA_pe_chk_220 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_221 (by omega) (by omega)) else (if h : i < 18860 then checkRangeFast_sound endA_pe_chk_222 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_223 (by omega) (by omega))))
          else
            if h : i < 19307 then
              (if h : i < 19147 then (if h : i < 19064 then checkRangeFast_sound endA_pe_chk_224 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_225 (by omega) (by omega)) else (if h : i < 19221 then checkRangeFast_sound endA_pe_chk_226 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_227 (by omega) (by omega)))
            else
              (if h : i < 19501 then (if h : i < 19433 then checkRangeFast_sound endA_pe_chk_228 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_229 (by omega) (by omega)) else (if h : i < 19573 then checkRangeFast_sound endA_pe_chk_230 (by omega) (by omega) else (if h : i < 19634 then checkRangeFast_sound endA_pe_chk_231 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_232 (by omega) (by omega))))
      else
        if h : i < 20823 then
          if h : i < 20255 then
            (if h : i < 19970 then (if h : i < 19848 then (if h : i < 19796 then checkRangeFast_sound endA_pe_chk_233 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_234 (by omega) (by omega)) else (if h : i < 19910 then checkRangeFast_sound endA_pe_chk_235 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_236 (by omega) (by omega))) else (if h : i < 20142 then (if h : i < 20030 then checkRangeFast_sound endA_pe_chk_237 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_238 (by omega) (by omega)) else (if h : i < 20196 then checkRangeFast_sound endA_pe_chk_239 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_240 (by omega) (by omega))))
          else
            if h : i < 20552 then
              (if h : i < 20373 then (if h : i < 20310 then checkRangeFast_sound endA_pe_chk_241 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_242 (by omega) (by omega)) else (if h : i < 20437 then checkRangeFast_sound endA_pe_chk_243 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_244 (by omega) (by omega)))
            else
              (if h : i < 20654 then (if h : i < 20611 then checkRangeFast_sound endA_pe_chk_245 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_246 (by omega) (by omega)) else (if h : i < 20712 then checkRangeFast_sound endA_pe_chk_247 (by omega) (by omega) else (if h : i < 20773 then checkRangeFast_sound endA_pe_chk_248 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_249 (by omega) (by omega))))
        else
          if h : i < 21559 then
            (if h : i < 21093 then (if h : i < 20988 then (if h : i < 20931 then checkRangeFast_sound endA_pe_chk_250 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_251 (by omega) (by omega)) else (if h : i < 21042 then checkRangeFast_sound endA_pe_chk_252 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_253 (by omega) (by omega))) else (if h : i < 21201 then (if h : i < 21150 then checkRangeFast_sound endA_pe_chk_254 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_255 (by omega) (by omega)) else (if h : i < 21412 then checkRangeFast_sound endA_pe_chk_256 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_257 (by omega) (by omega))))
          else
            if h : i < 21778 then
              (if h : i < 21664 then (if h : i < 21611 then checkRangeFast_sound endA_pe_chk_258 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_259 (by omega) (by omega)) else (if h : i < 21720 then checkRangeFast_sound endA_pe_chk_260 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_261 (by omega) (by omega)))
            else
              (if h : i < 22035 then (if h : i < 21843 then checkRangeFast_sound endA_pe_chk_262 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_263 (by omega) (by omega)) else (if h : i < 22235 then checkRangeFast_sound endA_pe_chk_264 (by omega) (by omega) else (if h : i < 22460 then checkRangeFast_sound endA_pe_chk_265 (by omega) (by omega) else checkRangeFast_sound endA_pe_chk_266 (by omega) (by omega))))

private theorem endA_node_all : ∀ i < 142324, (endA_checkNodeAll) i = true := fun i hi =>
  if h : i < 38397 then
    if h : i < 15806 then
      if h : i < 6674 then
        if h : i < 3092 then
          (if h : i < 1300 then (if h : i < 433 then checkRangeFast_sound endA_node_chk_0 (by omega) (by omega) else (if h : i < 866 then checkRangeFast_sound endA_node_chk_1 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_2 (by omega) (by omega))) else (if h : i < 2220 then (if h : i < 1737 then checkRangeFast_sound endA_node_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_4 (by omega) (by omega)) else (if h : i < 2659 then checkRangeFast_sound endA_node_chk_5 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_6 (by omega) (by omega))))
        else
          (if h : i < 4881 then (if h : i < 3960 then (if h : i < 3529 then checkRangeFast_sound endA_node_chk_7 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_8 (by omega) (by omega)) else (if h : i < 4450 then checkRangeFast_sound endA_node_chk_9 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_10 (by omega) (by omega))) else (if h : i < 5751 then (if h : i < 5319 then checkRangeFast_sound endA_node_chk_11 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_12 (by omega) (by omega)) else (if h : i < 6193 then checkRangeFast_sound endA_node_chk_13 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_14 (by omega) (by omega))))
      else
        if h : i < 10900 then
          (if h : i < 8467 then (if h : i < 7544 then (if h : i < 7111 then checkRangeFast_sound endA_node_chk_15 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_16 (by omega) (by omega)) else (if h : i < 7978 then checkRangeFast_sound endA_node_chk_17 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_18 (by omega) (by omega))) else (if h : i < 9337 then (if h : i < 8902 then checkRangeFast_sound endA_node_chk_19 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_20 (by omega) (by omega)) else (if h : i < 10466 then checkRangeFast_sound endA_node_chk_21 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_22 (by omega) (by omega))))
        else
          (if h : i < 13328 then (if h : i < 12110 then (if h : i < 11333 then checkRangeFast_sound endA_node_chk_23 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_24 (by omega) (by omega)) else (if h : i < 12896 then checkRangeFast_sound endA_node_chk_25 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_26 (by omega) (by omega))) else (if h : i < 14891 then (if h : i < 13911 then checkRangeFast_sound endA_node_chk_27 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_28 (by omega) (by omega)) else (if h : i < 15323 then checkRangeFast_sound endA_node_chk_29 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_30 (by omega) (by omega))))
    else
      if h : i < 27225 then
        if h : i < 21340 then
          (if h : i < 18912 then (if h : i < 17349 then (if h : i < 16916 then checkRangeFast_sound endA_node_chk_31 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_32 (by omega) (by omega)) else (if h : i < 17788 then checkRangeFast_sound endA_node_chk_33 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_34 (by omega) (by omega))) else (if h : i < 19782 then (if h : i < 19345 then checkRangeFast_sound endA_node_chk_35 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_36 (by omega) (by omega)) else (if h : i < 20781 then checkRangeFast_sound endA_node_chk_37 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_38 (by omega) (by omega))))
        else
          (if h : i < 23803 then (if h : i < 22597 then (if h : i < 21776 then checkRangeFast_sound endA_node_chk_39 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_40 (by omega) (by omega)) else (if h : i < 23371 then checkRangeFast_sound endA_node_chk_41 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_42 (by omega) (by omega))) else (if h : i < 25496 then (if h : i < 24767 then checkRangeFast_sound endA_node_chk_43 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_44 (by omega) (by omega)) else (if h : i < 25929 then checkRangeFast_sound endA_node_chk_45 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_46 (by omega) (by omega))))
      else
        if h : i < 32417 then
          (if h : i < 29818 then (if h : i < 28093 then (if h : i < 27660 then checkRangeFast_sound endA_node_chk_47 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_48 (by omega) (by omega)) else (if h : i < 29387 then checkRangeFast_sound endA_node_chk_49 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_50 (by omega) (by omega))) else (if h : i < 31549 then (if h : i < 30258 then checkRangeFast_sound endA_node_chk_51 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_52 (by omega) (by omega)) else (if h : i < 31981 then checkRangeFast_sound endA_node_chk_53 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_54 (by omega) (by omega))))
        else
          (if h : i < 35801 then (if h : i < 34107 then (if h : i < 33675 then checkRangeFast_sound endA_node_chk_55 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_56 (by omega) (by omega)) else (if h : i < 34548 then checkRangeFast_sound endA_node_chk_57 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_58 (by omega) (by omega))) else (if h : i < 36698 then (if h : i < 36240 then checkRangeFast_sound endA_node_chk_59 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_60 (by omega) (by omega)) else (if h : i < 37964 then checkRangeFast_sound endA_node_chk_61 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_62 (by omega) (by omega))))
  else
    if h : i < 71329 then
      if h : i < 52538 then
        if h : i < 43978 then
          (if h : i < 40558 then (if h : i < 39253 then checkRangeFast_sound endA_node_chk_63 (by omega) (by omega) else (if h : i < 40126 then checkRangeFast_sound endA_node_chk_64 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_65 (by omega) (by omega))) else (if h : i < 42282 then (if h : i < 41809 then checkRangeFast_sound endA_node_chk_66 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_67 (by omega) (by omega)) else (if h : i < 42720 then checkRangeFast_sound endA_node_chk_68 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_69 (by omega) (by omega))))
        else
          (if h : i < 47299 then (if h : i < 44845 then (if h : i < 44414 then checkRangeFast_sound endA_node_chk_70 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_71 (by omega) (by omega)) else (if h : i < 46105 then checkRangeFast_sound endA_node_chk_72 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_73 (by omega) (by omega))) else (if h : i < 49123 then (if h : i < 48347 then checkRangeFast_sound endA_node_chk_74 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_75 (by omega) (by omega)) else (if h : i < 50810 then checkRangeFast_sound endA_node_chk_76 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_77 (by omega) (by omega))))
      else
        if h : i < 62898 then
          (if h : i < 57337 then (if h : i < 54992 then (if h : i < 54094 then checkRangeFast_sound endA_node_chk_78 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_79 (by omega) (by omega)) else (if h : i < 56634 then checkRangeFast_sound endA_node_chk_80 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_81 (by omega) (by omega))) else (if h : i < 60792 then (if h : i < 58746 then checkRangeFast_sound endA_node_chk_82 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_83 (by omega) (by omega)) else (if h : i < 61469 then checkRangeFast_sound endA_node_chk_84 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_85 (by omega) (by omega))))
        else
          (if h : i < 67114 then (if h : i < 65003 then (if h : i < 63585 then checkRangeFast_sound endA_node_chk_86 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_87 (by omega) (by omega)) else (if h : i < 65703 then checkRangeFast_sound endA_node_chk_88 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_89 (by omega) (by omega))) else (if h : i < 69222 then (if h : i < 67825 then checkRangeFast_sound endA_node_chk_90 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_91 (by omega) (by omega)) else (if h : i < 69940 then checkRangeFast_sound endA_node_chk_92 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_93 (by omega) (by omega))))
    else
      if h : i < 101786 then
        if h : i < 85145 then
          (if h : i < 75550 then (if h : i < 73435 then (if h : i < 72056 then checkRangeFast_sound endA_node_chk_94 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_95 (by omega) (by omega)) else (if h : i < 74174 then checkRangeFast_sound endA_node_chk_96 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_97 (by omega) (by omega))) else (if h : i < 80265 then (if h : i < 77825 then checkRangeFast_sound endA_node_chk_98 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_99 (by omega) (by omega)) else (if h : i < 82705 then checkRangeFast_sound endA_node_chk_100 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_101 (by omega) (by omega))))
        else
          (if h : i < 92200 then (if h : i < 90003 then (if h : i < 87585 then checkRangeFast_sound endA_node_chk_102 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_103 (by omega) (by omega)) else (if h : i < 90699 then checkRangeFast_sound endA_node_chk_104 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_105 (by omega) (by omega))) else (if h : i < 96906 then (if h : i < 94475 then checkRangeFast_sound endA_node_chk_106 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_107 (by omega) (by omega)) else (if h : i < 99346 then checkRangeFast_sound endA_node_chk_108 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_109 (by omega) (by omega))))
      else
        if h : i < 121523 then
          (if h : i < 111103 then (if h : i < 106666 then (if h : i < 104226 then checkRangeFast_sound endA_node_chk_110 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_111 (by omega) (by omega)) else (if h : i < 108883 then checkRangeFast_sound endA_node_chk_112 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_113 (by omega) (by omega))) else (if h : i < 116404 then (if h : i < 113703 then checkRangeFast_sound endA_node_chk_114 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_115 (by omega) (by omega)) else (if h : i < 119105 then checkRangeFast_sound endA_node_chk_116 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_117 (by omega) (by omega))))
        else
          (if h : i < 131898 then (if h : i < 126925 then (if h : i < 124224 then checkRangeFast_sound endA_node_chk_118 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_119 (by omega) (by omega)) else (if h : i < 129626 then checkRangeFast_sound endA_node_chk_120 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_121 (by omega) (by omega))) else (if h : i < 137188 then (if h : i < 134488 then checkRangeFast_sound endA_node_chk_122 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_123 (by omega) (by omega)) else (if h : i < 139625 then checkRangeFast_sound endA_node_chk_124 (by omega) (by omega) else checkRangeFast_sound endA_node_chk_125 (by omega) (by omega))))

private theorem endA_vext_all : ∀ i < 63975, (checkVExtAt endA_Ns 160 endA_vecs endA_extTbl endA_outPoolsI endA_vExt) i = true := fun i hi =>
  if h : i < 20660 then
    if h : i < 8886 then
      if h : i < 5170 then
        if h : i < 2061 then
          if h : i < 888 then
            (if h : i < 356 then (if h : i < 174 then (if h : i < 89 then checkRangeFast_sound endA_vext_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_1 (by omega) (by omega)) else (if h : i < 260 then checkRangeFast_sound endA_vext_chk_2 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_3 (by omega) (by omega))) else (if h : i < 617 then (if h : i < 437 then checkRangeFast_sound endA_vext_chk_4 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_5 (by omega) (by omega)) else (if h : i < 733 then checkRangeFast_sound endA_vext_chk_6 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_7 (by omega) (by omega))))
          else
            (if h : i < 1511 then (if h : i < 1207 then (if h : i < 1095 then checkRangeFast_sound endA_vext_chk_8 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_9 (by omega) (by omega)) else (if h : i < 1314 then checkRangeFast_sound endA_vext_chk_10 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_11 (by omega) (by omega))) else (if h : i < 1804 then (if h : i < 1684 then checkRangeFast_sound endA_vext_chk_12 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_13 (by omega) (by omega)) else (if h : i < 1922 then checkRangeFast_sound endA_vext_chk_14 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_15 (by omega) (by omega))))
        else
          if h : i < 4269 then
            (if h : i < 3065 then (if h : i < 2556 then (if h : i < 2323 then checkRangeFast_sound endA_vext_chk_16 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_17 (by omega) (by omega)) else (if h : i < 2831 then checkRangeFast_sound endA_vext_chk_18 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_19 (by omega) (by omega))) else (if h : i < 3723 then (if h : i < 3345 then checkRangeFast_sound endA_vext_chk_20 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_21 (by omega) (by omega)) else (if h : i < 3986 then checkRangeFast_sound endA_vext_chk_22 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_23 (by omega) (by omega))))
          else
            (if h : i < 5034 then (if h : i < 4728 then (if h : i < 4538 then checkRangeFast_sound endA_vext_chk_24 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_25 (by omega) (by omega)) else (if h : i < 4981 then checkRangeFast_sound endA_vext_chk_26 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_27 (by omega) (by omega))) else (if h : i < 5112 then (if h : i < 5077 then checkRangeFast_sound endA_vext_chk_28 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_29 (by omega) (by omega)) else (if h : i < 5148 then checkRangeFast_sound endA_vext_chk_30 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_31 (by omega) (by omega))))
      else
        if h : i < 6508 then
          if h : i < 5628 then
            (if h : i < 5363 then (if h : i < 5269 then (if h : i < 5219 then checkRangeFast_sound endA_vext_chk_32 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_33 (by omega) (by omega)) else (if h : i < 5313 then checkRangeFast_sound endA_vext_chk_34 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_35 (by omega) (by omega))) else (if h : i < 5476 then (if h : i < 5423 then checkRangeFast_sound endA_vext_chk_36 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_37 (by omega) (by omega)) else (if h : i < 5537 then checkRangeFast_sound endA_vext_chk_38 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_39 (by omega) (by omega))))
          else
            (if h : i < 5980 then (if h : i < 5839 then (if h : i < 5756 then checkRangeFast_sound endA_vext_chk_40 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_41 (by omega) (by omega)) else (if h : i < 5901 then checkRangeFast_sound endA_vext_chk_42 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_43 (by omega) (by omega))) else (if h : i < 6287 then (if h : i < 6075 then checkRangeFast_sound endA_vext_chk_44 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_45 (by omega) (by omega)) else (if h : i < 6412 then checkRangeFast_sound endA_vext_chk_46 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_47 (by omega) (by omega))))
        else
          if h : i < 7476 then
            (if h : i < 7043 then (if h : i < 6685 then (if h : i < 6596 then checkRangeFast_sound endA_vext_chk_48 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_49 (by omega) (by omega)) else (if h : i < 6865 then checkRangeFast_sound endA_vext_chk_50 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_51 (by omega) (by omega))) else (if h : i < 7269 then (if h : i < 7170 then checkRangeFast_sound endA_vext_chk_52 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_53 (by omega) (by omega)) else (if h : i < 7365 then checkRangeFast_sound endA_vext_chk_54 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_55 (by omega) (by omega))))
          else
            (if h : i < 8305 then (if h : i < 7893 then (if h : i < 7632 then checkRangeFast_sound endA_vext_chk_56 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_57 (by omega) (by omega)) else (if h : i < 8105 then checkRangeFast_sound endA_vext_chk_58 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_59 (by omega) (by omega))) else (if h : i < 8591 then (if h : i < 8452 then checkRangeFast_sound endA_vext_chk_60 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_61 (by omega) (by omega)) else (if h : i < 8734 then checkRangeFast_sound endA_vext_chk_62 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_63 (by omega) (by omega))))
    else
      if h : i < 13965 then
        if h : i < 10962 then
          if h : i < 9923 then
            (if h : i < 9489 then (if h : i < 9215 then (if h : i < 9078 then checkRangeFast_sound endA_vext_chk_64 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_65 (by omega) (by omega)) else (if h : i < 9332 then checkRangeFast_sound endA_vext_chk_66 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_67 (by omega) (by omega))) else (if h : i < 9756 then (if h : i < 9629 then checkRangeFast_sound endA_vext_chk_68 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_69 (by omega) (by omega)) else (if h : i < 9831 then checkRangeFast_sound endA_vext_chk_70 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_71 (by omega) (by omega))))
          else
            (if h : i < 10403 then (if h : i < 10187 then (if h : i < 10061 then checkRangeFast_sound endA_vext_chk_72 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_73 (by omega) (by omega)) else (if h : i < 10312 then checkRangeFast_sound endA_vext_chk_74 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_75 (by omega) (by omega))) else (if h : i < 10618 then (if h : i < 10511 then checkRangeFast_sound endA_vext_chk_76 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_77 (by omega) (by omega)) else (if h : i < 10798 then checkRangeFast_sound endA_vext_chk_78 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_79 (by omega) (by omega))))
        else
          if h : i < 12427 then
            (if h : i < 11674 then (if h : i < 11197 then (if h : i < 11079 then checkRangeFast_sound endA_vext_chk_80 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_81 (by omega) (by omega)) else (if h : i < 11471 then checkRangeFast_sound endA_vext_chk_82 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_83 (by omega) (by omega))) else (if h : i < 11931 then (if h : i < 11793 then checkRangeFast_sound endA_vext_chk_84 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_85 (by omega) (by omega)) else (if h : i < 12138 then checkRangeFast_sound endA_vext_chk_86 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_87 (by omega) (by omega))))
          else
            (if h : i < 12905 then (if h : i < 12698 then (if h : i < 12562 then checkRangeFast_sound endA_vext_chk_88 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_89 (by omega) (by omega)) else (if h : i < 12800 then checkRangeFast_sound endA_vext_chk_90 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_91 (by omega) (by omega))) else (if h : i < 13329 then (if h : i < 13009 then checkRangeFast_sound endA_vext_chk_92 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_93 (by omega) (by omega)) else (if h : i < 13622 then checkRangeFast_sound endA_vext_chk_94 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_95 (by omega) (by omega))))
      else
        if h : i < 17198 then
          if h : i < 15836 then
            (if h : i < 14869 then (if h : i < 14401 then (if h : i < 14219 then checkRangeFast_sound endA_vext_chk_96 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_97 (by omega) (by omega)) else (if h : i < 14614 then checkRangeFast_sound endA_vext_chk_98 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_99 (by omega) (by omega))) else (if h : i < 15337 then (if h : i < 15129 then checkRangeFast_sound endA_vext_chk_100 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_101 (by omega) (by omega)) else (if h : i < 15558 then checkRangeFast_sound endA_vext_chk_102 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_103 (by omega) (by omega))))
          else
            (if h : i < 16567 then (if h : i < 16308 then (if h : i < 16068 then checkRangeFast_sound endA_vext_chk_104 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_105 (by omega) (by omega)) else (if h : i < 16424 then checkRangeFast_sound endA_vext_chk_106 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_107 (by omega) (by omega))) else (if h : i < 16795 then (if h : i < 16685 then checkRangeFast_sound endA_vext_chk_108 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_109 (by omega) (by omega)) else (if h : i < 16985 then checkRangeFast_sound endA_vext_chk_110 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_111 (by omega) (by omega))))
        else
          if h : i < 18612 then
            (if h : i < 17884 then (if h : i < 17455 then (if h : i < 17329 then checkRangeFast_sound endA_vext_chk_112 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_113 (by omega) (by omega)) else (if h : i < 17716 then checkRangeFast_sound endA_vext_chk_114 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_115 (by omega) (by omega))) else (if h : i < 18147 then (if h : i < 17994 then checkRangeFast_sound endA_vext_chk_116 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_117 (by omega) (by omega)) else (if h : i < 18439 then checkRangeFast_sound endA_vext_chk_118 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_119 (by omega) (by omega))))
          else
            if h : i < 19477 then
              (if h : i < 18914 then (if h : i < 18754 then checkRangeFast_sound endA_vext_chk_120 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_121 (by omega) (by omega)) else (if h : i < 19172 then checkRangeFast_sound endA_vext_chk_122 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_123 (by omega) (by omega)))
            else
              (if h : i < 20002 then (if h : i < 19770 then checkRangeFast_sound endA_vext_chk_124 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_125 (by omega) (by omega)) else (if h : i < 20186 then checkRangeFast_sound endA_vext_chk_126 (by omega) (by omega) else (if h : i < 20400 then checkRangeFast_sound endA_vext_chk_127 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_128 (by omega) (by omega))))
  else
    if h : i < 32366 then
      if h : i < 26127 then
        if h : i < 23509 then
          if h : i < 22192 then
            (if h : i < 21322 then (if h : i < 21040 then (if h : i < 20866 then checkRangeFast_sound endA_vext_chk_129 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_130 (by omega) (by omega)) else (if h : i < 21171 then checkRangeFast_sound endA_vext_chk_131 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_132 (by omega) (by omega))) else (if h : i < 21747 then (if h : i < 21546 then checkRangeFast_sound endA_vext_chk_133 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_134 (by omega) (by omega)) else (if h : i < 22024 then checkRangeFast_sound endA_vext_chk_135 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_136 (by omega) (by omega))))
          else
            (if h : i < 22855 then (if h : i < 22561 then (if h : i < 22400 then checkRangeFast_sound endA_vext_chk_137 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_138 (by omega) (by omega)) else (if h : i < 22674 then checkRangeFast_sound endA_vext_chk_139 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_140 (by omega) (by omega))) else (if h : i < 23122 then (if h : i < 23000 then checkRangeFast_sound endA_vext_chk_141 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_142 (by omega) (by omega)) else (if h : i < 23328 then checkRangeFast_sound endA_vext_chk_143 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_144 (by omega) (by omega))))
        else
          if h : i < 24819 then
            (if h : i < 24079 then (if h : i < 23721 then (if h : i < 23611 then checkRangeFast_sound endA_vext_chk_145 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_146 (by omega) (by omega)) else (if h : i < 23850 then checkRangeFast_sound endA_vext_chk_147 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_148 (by omega) (by omega))) else (if h : i < 24448 then (if h : i < 24213 then checkRangeFast_sound endA_vext_chk_149 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_150 (by omega) (by omega)) else (if h : i < 24595 then checkRangeFast_sound endA_vext_chk_151 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_152 (by omega) (by omega))))
          else
            (if h : i < 25430 then (if h : i < 25138 then (if h : i < 24945 then checkRangeFast_sound endA_vext_chk_153 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_154 (by omega) (by omega)) else (if h : i < 25310 then checkRangeFast_sound endA_vext_chk_155 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_156 (by omega) (by omega))) else (if h : i < 25790 then (if h : i < 25551 then checkRangeFast_sound endA_vext_chk_157 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_158 (by omega) (by omega)) else (if h : i < 25923 then checkRangeFast_sound endA_vext_chk_159 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_160 (by omega) (by omega))))
      else
        if h : i < 28993 then
          if h : i < 27498 then
            (if h : i < 26798 then (if h : i < 26479 then (if h : i < 26354 then checkRangeFast_sound endA_vext_chk_161 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_162 (by omega) (by omega)) else (if h : i < 26707 then checkRangeFast_sound endA_vext_chk_163 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_164 (by omega) (by omega))) else (if h : i < 27069 then (if h : i < 26890 then checkRangeFast_sound endA_vext_chk_165 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_166 (by omega) (by omega)) else (if h : i < 27252 then checkRangeFast_sound endA_vext_chk_167 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_168 (by omega) (by omega))))
          else
            (if h : i < 28229 then (if h : i < 27825 then (if h : i < 27682 then checkRangeFast_sound endA_vext_chk_169 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_170 (by omega) (by omega)) else (if h : i < 28043 then checkRangeFast_sound endA_vext_chk_171 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_172 (by omega) (by omega))) else (if h : i < 28672 then (if h : i < 28475 then checkRangeFast_sound endA_vext_chk_173 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_174 (by omega) (by omega)) else (if h : i < 28862 then checkRangeFast_sound endA_vext_chk_175 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_176 (by omega) (by omega))))
        else
          if h : i < 30668 then
            (if h : i < 29917 then (if h : i < 29413 then (if h : i < 29238 then checkRangeFast_sound endA_vext_chk_177 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_178 (by omega) (by omega)) else (if h : i < 29671 then checkRangeFast_sound endA_vext_chk_179 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_180 (by omega) (by omega))) else (if h : i < 30238 then (if h : i < 30078 then checkRangeFast_sound endA_vext_chk_181 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_182 (by omega) (by omega)) else (if h : i < 30500 then checkRangeFast_sound endA_vext_chk_183 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_184 (by omega) (by omega))))
          else
            (if h : i < 31521 then (if h : i < 31131 then (if h : i < 30933 then checkRangeFast_sound endA_vext_chk_185 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_186 (by omega) (by omega)) else (if h : i < 31345 then checkRangeFast_sound endA_vext_chk_187 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_188 (by omega) (by omega))) else (if h : i < 31999 then (if h : i < 31775 then checkRangeFast_sound endA_vext_chk_189 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_190 (by omega) (by omega)) else (if h : i < 32172 then checkRangeFast_sound endA_vext_chk_191 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_192 (by omega) (by omega))))
    else
      if h : i < 43249 then
        if h : i < 37321 then
          if h : i < 34715 then
            (if h : i < 33268 then (if h : i < 32808 then (if h : i < 32600 then checkRangeFast_sound endA_vext_chk_193 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_194 (by omega) (by omega)) else (if h : i < 32983 then checkRangeFast_sound endA_vext_chk_195 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_196 (by omega) (by omega))) else (if h : i < 33885 then (if h : i < 33520 then checkRangeFast_sound endA_vext_chk_197 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_198 (by omega) (by omega)) else (if h : i < 34298 then checkRangeFast_sound endA_vext_chk_199 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_200 (by omega) (by omega))))
          else
            (if h : i < 35911 then (if h : i < 35461 then (if h : i < 35090 then checkRangeFast_sound endA_vext_chk_201 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_202 (by omega) (by omega)) else (if h : i < 35745 then checkRangeFast_sound endA_vext_chk_203 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_204 (by omega) (by omega))) else (if h : i < 36561 then (if h : i < 36148 then checkRangeFast_sound endA_vext_chk_205 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_206 (by omega) (by omega)) else (if h : i < 37015 then checkRangeFast_sound endA_vext_chk_207 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_208 (by omega) (by omega))))
        else
          if h : i < 40250 then
            (if h : i < 38837 then (if h : i < 37912 then (if h : i < 37630 then checkRangeFast_sound endA_vext_chk_209 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_210 (by omega) (by omega)) else (if h : i < 38420 then checkRangeFast_sound endA_vext_chk_211 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_212 (by omega) (by omega))) else (if h : i < 39498 then (if h : i < 39225 then checkRangeFast_sound endA_vext_chk_213 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_214 (by omega) (by omega)) else (if h : i < 39915 then checkRangeFast_sound endA_vext_chk_215 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_216 (by omega) (by omega))))
          else
            (if h : i < 41848 then (if h : i < 40984 then (if h : i < 40573 then checkRangeFast_sound endA_vext_chk_217 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_218 (by omega) (by omega)) else (if h : i < 41416 then checkRangeFast_sound endA_vext_chk_219 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_220 (by omega) (by omega))) else (if h : i < 42617 then (if h : i < 42200 then checkRangeFast_sound endA_vext_chk_221 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_222 (by omega) (by omega)) else (if h : i < 42971 then checkRangeFast_sound endA_vext_chk_223 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_224 (by omega) (by omega))))
      else
        if h : i < 49818 then
          if h : i < 46710 then
            (if h : i < 44956 then (if h : i < 44155 then (if h : i < 43769 then checkRangeFast_sound endA_vext_chk_225 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_226 (by omega) (by omega)) else (if h : i < 44539 then checkRangeFast_sound endA_vext_chk_227 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_228 (by omega) (by omega))) else (if h : i < 45935 then (if h : i < 45431 then checkRangeFast_sound endA_vext_chk_229 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_230 (by omega) (by omega)) else (if h : i < 46350 then checkRangeFast_sound endA_vext_chk_231 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_232 (by omega) (by omega))))
          else
            (if h : i < 48295 then (if h : i < 47453 then (if h : i < 47080 then checkRangeFast_sound endA_vext_chk_233 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_234 (by omega) (by omega)) else (if h : i < 47885 then checkRangeFast_sound endA_vext_chk_235 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_236 (by omega) (by omega))) else (if h : i < 48995 then (if h : i < 48626 then checkRangeFast_sound endA_vext_chk_237 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_238 (by omega) (by omega)) else (if h : i < 49379 then checkRangeFast_sound endA_vext_chk_239 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_240 (by omega) (by omega))))
        else
          if h : i < 55851 then
            (if h : i < 52215 then (if h : i < 51037 then (if h : i < 50514 then checkRangeFast_sound endA_vext_chk_241 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_242 (by omega) (by omega)) else (if h : i < 51546 then checkRangeFast_sound endA_vext_chk_243 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_244 (by omega) (by omega))) else (if h : i < 53927 then (if h : i < 53057 then checkRangeFast_sound endA_vext_chk_245 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_246 (by omega) (by omega)) else (if h : i < 54915 then checkRangeFast_sound endA_vext_chk_247 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_248 (by omega) (by omega))))
          else
            if h : i < 59599 then
              (if h : i < 57717 then (if h : i < 56793 then checkRangeFast_sound endA_vext_chk_249 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_250 (by omega) (by omega)) else (if h : i < 58610 then checkRangeFast_sound endA_vext_chk_251 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_252 (by omega) (by omega)))
            else
              (if h : i < 61452 then (if h : i < 60489 then checkRangeFast_sound endA_vext_chk_253 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_254 (by omega) (by omega)) else (if h : i < 62331 then checkRangeFast_sound endA_vext_chk_255 (by omega) (by omega) else (if h : i < 63189 then checkRangeFast_sound endA_vext_chk_256 (by omega) (by omega) else checkRangeFast_sound endA_vext_chk_257 (by omega) (by omega))))

private theorem endA_init_all : ∀ i < 163, (endA_checkInitOne) i = true := fun i hi =>
  if h : i < 84 then
    if h : i < 42 then
      (if h : i < 18 then (if h : i < 6 then checkRangeFast_sound endA_init_chk_0 (by omega) (by omega) else (if h : i < 12 then checkRangeFast_sound endA_init_chk_1 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_2 (by omega) (by omega))) else (if h : i < 30 then (if h : i < 24 then checkRangeFast_sound endA_init_chk_3 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_4 (by omega) (by omega)) else (if h : i < 36 then checkRangeFast_sound endA_init_chk_5 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_6 (by omega) (by omega))))
    else
      (if h : i < 60 then (if h : i < 48 then checkRangeFast_sound endA_init_chk_7 (by omega) (by omega) else (if h : i < 54 then checkRangeFast_sound endA_init_chk_8 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_9 (by omega) (by omega))) else (if h : i < 72 then (if h : i < 66 then checkRangeFast_sound endA_init_chk_10 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_11 (by omega) (by omega)) else (if h : i < 78 then checkRangeFast_sound endA_init_chk_12 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_13 (by omega) (by omega))))
  else
    if h : i < 126 then
      (if h : i < 102 then (if h : i < 90 then checkRangeFast_sound endA_init_chk_14 (by omega) (by omega) else (if h : i < 96 then checkRangeFast_sound endA_init_chk_15 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_16 (by omega) (by omega))) else (if h : i < 114 then (if h : i < 108 then checkRangeFast_sound endA_init_chk_17 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_18 (by omega) (by omega)) else (if h : i < 120 then checkRangeFast_sound endA_init_chk_19 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_20 (by omega) (by omega))))
    else
      (if h : i < 143 then (if h : i < 132 then checkRangeFast_sound endA_init_chk_21 (by omega) (by omega) else (if h : i < 138 then checkRangeFast_sound endA_init_chk_22 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_23 (by omega) (by omega))) else (if h : i < 153 then (if h : i < 148 then checkRangeFast_sound endA_init_chk_24 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_25 (by omega) (by omega)) else (if h : i < 158 then checkRangeFast_sound endA_init_chk_26 (by omega) (by omega) else checkRangeFast_sound endA_init_chk_27 (by omega) (by omega))))

private theorem endA_edge_all : ∀ i < 4534, (endA_checkEdgeOne) i = true := fun i hi =>
  if h : i < 2350 then
    if h : i < 1436 then
      if h : i < 599 then
        if h : i < 404 then
          if h : i < 125 then
            (if h : i < 86 then (if h : i < 60 then checkRangeFast_sound endA_edge_chk_0 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_1 (by omega) (by omega)) else (if h : i < 106 then checkRangeFast_sound endA_edge_chk_2 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_3 (by omega) (by omega)))
          else
            (if h : i < 245 then (if h : i < 185 then checkRangeFast_sound endA_edge_chk_4 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_5 (by omega) (by omega)) else (if h : i < 293 then checkRangeFast_sound endA_edge_chk_6 (by omega) (by omega) else (if h : i < 353 then checkRangeFast_sound endA_edge_chk_7 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_8 (by omega) (by omega))))
        else
          if h : i < 550 then
            (if h : i < 521 then (if h : i < 464 then checkRangeFast_sound endA_edge_chk_9 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_10 (by omega) (by omega)) else (if h : i < 530 then checkRangeFast_sound endA_edge_chk_11 (by omega) (by omega) else (if h : i < 540 then checkRangeFast_sound endA_edge_chk_12 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_13 (by omega) (by omega))))
          else
            (if h : i < 562 then (if h : i < 555 then checkRangeFast_sound endA_edge_chk_14 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_15 (by omega) (by omega)) else (if h : i < 577 then checkRangeFast_sound endA_edge_chk_16 (by omega) (by omega) else (if h : i < 592 then checkRangeFast_sound endA_edge_chk_17 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_18 (by omega) (by omega))))
      else
        if h : i < 1011 then
          if h : i < 772 then
            (if h : i < 652 then (if h : i < 625 then checkRangeFast_sound endA_edge_chk_19 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_20 (by omega) (by omega)) else (if h : i < 712 then checkRangeFast_sound endA_edge_chk_21 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_22 (by omega) (by omega)))
          else
            (if h : i < 847 then (if h : i < 793 then checkRangeFast_sound endA_edge_chk_23 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_24 (by omega) (by omega)) else (if h : i < 904 then checkRangeFast_sound endA_edge_chk_25 (by omega) (by omega) else (if h : i < 963 then checkRangeFast_sound endA_edge_chk_26 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_27 (by omega) (by omega))))
        else
          if h : i < 1164 then
            (if h : i < 1026 then (if h : i < 1021 then checkRangeFast_sound endA_edge_chk_28 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_29 (by omega) (by omega)) else (if h : i < 1058 then checkRangeFast_sound endA_edge_chk_30 (by omega) (by omega) else (if h : i < 1117 then checkRangeFast_sound endA_edge_chk_31 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_32 (by omega) (by omega))))
          else
            (if h : i < 1282 then (if h : i < 1223 then checkRangeFast_sound endA_edge_chk_33 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_34 (by omega) (by omega)) else (if h : i < 1341 then checkRangeFast_sound endA_edge_chk_35 (by omega) (by omega) else (if h : i < 1400 then checkRangeFast_sound endA_edge_chk_36 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_37 (by omega) (by omega))))
    else
      if h : i < 1793 then
        if h : i < 1563 then
          if h : i < 1468 then
            (if h : i < 1451 then (if h : i < 1446 then checkRangeFast_sound endA_edge_chk_38 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_39 (by omega) (by omega)) else (if h : i < 1458 then checkRangeFast_sound endA_edge_chk_40 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_41 (by omega) (by omega)))
          else
            (if h : i < 1491 then (if h : i < 1481 then checkRangeFast_sound endA_edge_chk_42 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_43 (by omega) (by omega)) else (if h : i < 1496 then checkRangeFast_sound endA_edge_chk_44 (by omega) (by omega) else (if h : i < 1504 then checkRangeFast_sound endA_edge_chk_45 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_46 (by omega) (by omega))))
        else
          if h : i < 1749 then
            (if h : i < 1664 then (if h : i < 1610 then checkRangeFast_sound endA_edge_chk_47 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_48 (by omega) (by omega)) else (if h : i < 1701 then checkRangeFast_sound endA_edge_chk_49 (by omega) (by omega) else (if h : i < 1732 then checkRangeFast_sound endA_edge_chk_50 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_51 (by omega) (by omega))))
          else
            (if h : i < 1769 then (if h : i < 1764 then checkRangeFast_sound endA_edge_chk_52 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_53 (by omega) (by omega)) else (if h : i < 1778 then checkRangeFast_sound endA_edge_chk_54 (by omega) (by omega) else (if h : i < 1788 then checkRangeFast_sound endA_edge_chk_55 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_56 (by omega) (by omega))))
      else
        if h : i < 1933 then
          if h : i < 1843 then
            (if h : i < 1812 then (if h : i < 1800 then checkRangeFast_sound endA_edge_chk_57 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_58 (by omega) (by omega)) else (if h : i < 1824 then checkRangeFast_sound endA_edge_chk_59 (by omega) (by omega) else (if h : i < 1839 then checkRangeFast_sound endA_edge_chk_60 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_61 (by omega) (by omega))))
          else
            (if h : i < 1862 then (if h : i < 1852 then checkRangeFast_sound endA_edge_chk_62 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_63 (by omega) (by omega)) else (if h : i < 1871 then checkRangeFast_sound endA_edge_chk_64 (by omega) (by omega) else (if h : i < 1876 then checkRangeFast_sound endA_edge_chk_65 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_66 (by omega) (by omega))))
        else
          if h : i < 2200 then
            (if h : i < 2041 then (if h : i < 1990 then checkRangeFast_sound endA_edge_chk_67 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_68 (by omega) (by omega)) else (if h : i < 2095 then checkRangeFast_sound endA_edge_chk_69 (by omega) (by omega) else (if h : i < 2143 then checkRangeFast_sound endA_edge_chk_70 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_71 (by omega) (by omega))))
          else
            (if h : i < 2278 then (if h : i < 2245 then checkRangeFast_sound endA_edge_chk_72 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_73 (by omega) (by omega)) else (if h : i < 2317 then checkRangeFast_sound endA_edge_chk_74 (by omega) (by omega) else (if h : i < 2333 then checkRangeFast_sound endA_edge_chk_75 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_76 (by omega) (by omega))))
  else
    if h : i < 3084 then
      if h : i < 2690 then
        if h : i < 2421 then
          if h : i < 2388 then
            (if h : i < 2365 then (if h : i < 2359 then checkRangeFast_sound endA_edge_chk_77 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_78 (by omega) (by omega)) else (if h : i < 2376 then checkRangeFast_sound endA_edge_chk_79 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_80 (by omega) (by omega)))
          else
            (if h : i < 2400 then (if h : i < 2396 then checkRangeFast_sound endA_edge_chk_81 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_82 (by omega) (by omega)) else (if h : i < 2406 then checkRangeFast_sound endA_edge_chk_83 (by omega) (by omega) else (if h : i < 2415 then checkRangeFast_sound endA_edge_chk_84 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_85 (by omega) (by omega))))
        else
          if h : i < 2524 then
            (if h : i < 2472 then (if h : i < 2425 then checkRangeFast_sound endA_edge_chk_86 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_87 (by omega) (by omega)) else (if h : i < 2504 then checkRangeFast_sound endA_edge_chk_88 (by omega) (by omega) else (if h : i < 2513 then checkRangeFast_sound endA_edge_chk_89 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_90 (by omega) (by omega))))
          else
            (if h : i < 2583 then (if h : i < 2536 then checkRangeFast_sound endA_edge_chk_91 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_92 (by omega) (by omega)) else (if h : i < 2639 then checkRangeFast_sound endA_edge_chk_93 (by omega) (by omega) else (if h : i < 2660 then checkRangeFast_sound endA_edge_chk_94 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_95 (by omega) (by omega))))
      else
        if h : i < 2882 then
          if h : i < 2816 then
            (if h : i < 2728 then (if h : i < 2699 then checkRangeFast_sound endA_edge_chk_96 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_97 (by omega) (by omega)) else (if h : i < 2784 then checkRangeFast_sound endA_edge_chk_98 (by omega) (by omega) else (if h : i < 2798 then checkRangeFast_sound endA_edge_chk_99 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_100 (by omega) (by omega))))
          else
            (if h : i < 2856 then (if h : i < 2847 then checkRangeFast_sound endA_edge_chk_101 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_102 (by omega) (by omega)) else (if h : i < 2860 then checkRangeFast_sound endA_edge_chk_103 (by omega) (by omega) else (if h : i < 2873 then checkRangeFast_sound endA_edge_chk_104 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_105 (by omega) (by omega))))
        else
          if h : i < 2937 then
            (if h : i < 2894 then (if h : i < 2891 then checkRangeFast_sound endA_edge_chk_106 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_107 (by omega) (by omega)) else (if h : i < 2898 then checkRangeFast_sound endA_edge_chk_108 (by omega) (by omega) else (if h : i < 2913 then checkRangeFast_sound endA_edge_chk_109 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_110 (by omega) (by omega))))
          else
            (if h : i < 3020 then (if h : i < 2988 then checkRangeFast_sound endA_edge_chk_111 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_112 (by omega) (by omega)) else (if h : i < 3029 then checkRangeFast_sound endA_edge_chk_113 (by omega) (by omega) else (if h : i < 3080 then checkRangeFast_sound endA_edge_chk_114 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_115 (by omega) (by omega))))
    else
      if h : i < 3704 then
        if h : i < 3197 then
          if h : i < 3109 then
            (if h : i < 3102 then (if h : i < 3093 then checkRangeFast_sound endA_edge_chk_116 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_117 (by omega) (by omega)) else (if h : i < 3105 then checkRangeFast_sound endA_edge_chk_118 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_119 (by omega) (by omega)))
          else
            (if h : i < 3182 then (if h : i < 3156 then checkRangeFast_sound endA_edge_chk_120 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_121 (by omega) (by omega)) else (if h : i < 3190 then checkRangeFast_sound endA_edge_chk_122 (by omega) (by omega) else (if h : i < 3193 then checkRangeFast_sound endA_edge_chk_123 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_124 (by omega) (by omega))))
        else
          if h : i < 3462 then
            (if h : i < 3303 then (if h : i < 3250 then checkRangeFast_sound endA_edge_chk_125 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_126 (by omega) (by omega)) else (if h : i < 3356 then checkRangeFast_sound endA_edge_chk_127 (by omega) (by omega) else (if h : i < 3409 then checkRangeFast_sound endA_edge_chk_128 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_129 (by omega) (by omega))))
          else
            (if h : i < 3568 then (if h : i < 3515 then checkRangeFast_sound endA_edge_chk_130 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_131 (by omega) (by omega)) else (if h : i < 3621 then checkRangeFast_sound endA_edge_chk_132 (by omega) (by omega) else (if h : i < 3674 then checkRangeFast_sound endA_edge_chk_133 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_134 (by omega) (by omega))))
      else
        if h : i < 4089 then
          if h : i < 3856 then
            (if h : i < 3749 then (if h : i < 3712 then checkRangeFast_sound endA_edge_chk_135 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_136 (by omega) (by omega)) else (if h : i < 3757 then checkRangeFast_sound endA_edge_chk_137 (by omega) (by omega) else (if h : i < 3805 then checkRangeFast_sound endA_edge_chk_138 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_139 (by omega) (by omega))))
          else
            (if h : i < 3948 then (if h : i < 3904 then checkRangeFast_sound endA_edge_chk_140 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_141 (by omega) (by omega)) else (if h : i < 3990 then checkRangeFast_sound endA_edge_chk_142 (by omega) (by omega) else (if h : i < 4038 then checkRangeFast_sound endA_edge_chk_143 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_144 (by omega) (by omega))))
        else
          if h : i < 4323 then
            (if h : i < 4191 then (if h : i < 4140 then checkRangeFast_sound endA_edge_chk_145 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_146 (by omega) (by omega)) else (if h : i < 4226 then checkRangeFast_sound endA_edge_chk_147 (by omega) (by omega) else (if h : i < 4273 then checkRangeFast_sound endA_edge_chk_148 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_149 (by omega) (by omega))))
          else
            (if h : i < 4406 then (if h : i < 4364 then checkRangeFast_sound endA_edge_chk_150 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_151 (by omega) (by omega)) else (if h : i < 4444 then checkRangeFast_sound endA_edge_chk_152 (by omega) (by omega) else (if h : i < 4494 then checkRangeFast_sound endA_edge_chk_153 (by omega) (by omega) else checkRangeFast_sound endA_edge_chk_154 (by omega) (by omega))))

theorem endA_closedOK (iid : Nat) : (endA_table iid).closedOK = true := by
  unfold endA_table endA_nodePool
  apply mkFixTableV2_closedOK endA_vecs0 endA_pools0 endA_stbl_all endA_vst_all endA_pe_all
  intro g1 hg1
  have hc : endA_clusterOf iid < endA_K := Nat.mod_lt _ (by decide)
  have hidx : endA_clusterOf iid * endA_NG + g1 < endA_K * endA_NG := by
    have h1 : (endA_clusterOf iid + 1) * endA_NG ≤ endA_K * endA_NG := Nat.mul_le_mul_right endA_NG hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn := endA_node_all (endA_clusterOf iid * endA_NG + g1) hidx
  unfold endA_checkNodeAll at hn
  have hdiv : (endA_clusterOf iid * endA_NG + g1) / endA_NG = endA_clusterOf iid := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < endA_NG), Nat.div_eq_of_lt hg1, Nat.add_zero]
  have hmod : (endA_clusterOf iid * endA_NG + g1) % endA_NG = g1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
  simpa only [hdiv, hmod] using hn

private lemma endA_code_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {p1 p2 : Bool}
    (_hk1 : k1 ≤ 23) (_hk2 : k2 ≤ 23)
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hrc1 : s1.rClosed ≤ 1) (hrc2 : s2.rClosed ≤ 1)
    (hrt1 : s1.rTele = 0) (hrt2 : s2.rTele = 0)
    (hh61 : s1.has60 = false) (hh62 : s2.has60 = false)
    (hlb1 : s1.leftBusy = false) (hlb2 : s2.leftBusy = false)
    (hox1_v : s1.inOneX.val = 0 ∨ s1.inOneX.val = 2) (hox2_v : s2.inOneX.val = 0 ∨ s2.inOneX.val = 2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (hp1_ok : p1 = true → s1.rClosed = 1) (hp2_ok : p2 = true → s2.rClosed = 1)
    (heq : endA_stateCode k1 s1 p1 = endA_stateCode k2 s2 p2) :
    k1 = k2 ∧ s1 = s2 ∧ p1 = p2 := by
  rcases s1 with ⟨pp1, q1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases s2 with ⟨pp2, q2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  simp only at hpp1 hpp2 hp1 hp2 hrc1 hrc2 hrt1 hrt2 hh61 hh62 hlb1 hlb2 hox1_v hox2_v hag1 hag2 hp1_ok hp2_ok
  subst hrt1 hrt2 hh61 hh62 hlb1 hlb2
  unfold endA_stateCode at heq; dsimp only at heq
  have hpp1_lt : colIdx6 pp1 < 5 := by cases pp1 <;> simp_all [colIdx6]
  have hpp2_lt : colIdx6 pp2 < 5 := by cases pp2 <;> simp_all [colIdx6]
  have hp1_lt : colIdx6 q1 < 5 := by cases q1 <;> simp_all [colIdx6]
  have hp2_lt : colIdx6 q2 < 5 := by cases q2 <;> simp_all [colIdx6]
  have har1 := ar1.isLt; have har2 := ar2.isLt
  have ha1 : (min ag1 2 + 1).toNat < 4 := by omega
  have ha2 : (min ag2 2 + 1).toNat < 4 := by omega
  have hax1 : endA_aux rc1 p1 < 3 := by unfold endA_aux; split_ifs <;> omega
  have hax2 : endA_aux rc2 p2 < 3 := by unfold endA_aux; split_ifs <;> omega
  set bm1 := if m1 = true then 1 else 0; set bm2 := if m2 = true then 1 else 0
  set br1 := if rn1 = true then 1 else 0; set br2 := if rn2 = true then 1 else 0
  set bx1 := if ox1.val == 0 then 0 else 1; set bx2 := if ox2.val == 0 then 0 else 1
  have hbm1 : bm1 < 2 := by dsimp [bm1]; split_ifs <;> omega
  have hbm2 : bm2 < 2 := by dsimp [bm2]; split_ifs <;> omega
  have hbr1 : br1 < 2 := by dsimp [br1]; split_ifs <;> omega
  have hbr2 : br2 < 2 := by dsimp [br2]; split_ifs <;> omega
  have hbx1 : bx1 < 2 := by dsimp [bx1]; split_ifs <;> omega
  have hbx2 : bx2 < 2 := by dsimp [bx2]; split_ifs <;> omega
  have hk : k1 = k2 := by omega
  have hpp_i : colIdx6 pp1 = colIdx6 pp2 := by omega
  have hp_i : colIdx6 q1 = colIdx6 q2 := by omega
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hbx : bx1 = bx2 := by omega
  have hba : (min ag1 2 + 1).toNat = (min ag2 2 + 1).toNat := by omega
  have har : ar1.val = ar2.val := by omega
  have hax : endA_aux rc1 p1 = endA_aux rc2 p2 := by omega
  have hpp_eq := colIdx6_inj hpp_i; have hp_eq := colIdx6_inj hp_i
  have hm_eq : m1 = m2 := by cases m1 <;> cases m2 <;> simp_all [bm1, bm2]
  have hrn_eq : rn1 = rn2 := by cases rn1 <;> cases rn2 <;> simp_all [br1, br2]
  have hox_eq : ox1 = ox2 := by apply Fin.ext; rcases hox1_v with h1 | h1 <;> rcases hox2_v with h2 | h2 <;> simp_all [bx1, bx2]
  have hag_eq : ag1 = ag2 := by omega
  have har_eq : ar1 = ar2 := Fin.ext har
  have hrc_eq : rc1 = rc2 := by unfold endA_aux at hax; simp only [beq_iff_eq] at hax; split_ifs at hax <;> omega
  subst hrc_eq
  have hp2_eq : p1 = p2 := by
    cases p1 <;> cases p2
    · rfl
    · have hr1 := hp2_ok rfl; unfold endA_aux at hax; split_ifs at hax <;> simp_all
    · have hr1 := hp1_ok rfl; unfold endA_aux at hax; split_ifs at hax <;> simp_all
    · rfl
  subst hk hpp_eq hp_eq hm_eq hrn_eq hox_eq hag_eq har_eq hp2_eq
  exact ⟨rfl, rfl, rfl⟩

theorem endA_decode_state {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endA_gidOf k s p2 < endA_NG)
    (hk : k ≤ 23) (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age) :
    let g := endA_gidOf k s p2
    k = endA_gK.get g ∧ stripLB s = endA_gFS.get g ∧ (decide (s.rClosed = 1) && p2) = endA_gP2.get g := by
  unfold endA_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have hpp : s.prevPrev ≠ .st3 := by intro h; exact h3 (by simp [h])
    have hq : s.prev ≠ .st3 := by intro h; exact h3 (by simp [h])
    set g := bsearchT16_24 endA_gCode endA_NG (endA_stateCode k (stripLB s) p2)
    have hg_eq : endA_gidOf k s p2 = g := by unfold endA_gidOf; simp [h3, g]
    dsimp only; rw [hg_eq]
    have hcode_eq := bsearchT16_24_sound hlt
    have hmeta := endA_gMeta_all g hlt
    unfold endA_checkGMetaOne at hmeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at hmeta
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk', hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hlb'⟩, hox'⟩, haglo'⟩, haghi'⟩, hp2'⟩, hceq'⟩ := hmeta
    set p2e := decide (s.rClosed = 1) && p2
    have hcd : endA_stateCode k (stripLB s) p2e = endA_stateCode (endA_gK.get g) (endA_gFS.get g) (endA_gP2.get g) := by
      rw [hceq', hcode_eq]; unfold endA_stateCode stripLB; dsimp only
      have hax : endA_aux s.rClosed p2e = endA_aux s.rClosed p2 := by
        unfold endA_aux; dsimp only [p2e]
        by_cases hr0 : s.rClosed = 0
        · simp [hr0]
        · have hr1 : s.rClosed = 1 := by omega
          cases p2 <;> simp [hr1]
      rw [hax]
    exact endA_code_inj hk hk' hpp hpp' hq hp' hrc hrc' hrt hrt' hh6 hh6' rfl hlb'
      (by unfold stripLB; dsimp; split_ifs <;> simp) hox'
      (by unfold stripLB; dsimp; omega) ⟨haglo', haghi'⟩
      (fun h => by simp only [p2e, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
      (fun h => by rcases hp2' with hc | hok; exact absurd h (by simp [hc]); exact hok) hcd

theorem endA_step_mem {iid k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} {p2 : Bool}
    (hlt : endA_gidOf k s p2 < endA_NG) (hk : k < 23) (hc : c ≠ .st3)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 1 s (k + 2) c) :
    let p2' := endA_nextP2 s s' c b p2
    endA_gidOf (k + 1) s' p2' < endA_NG ∧
    (s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age) ∧
    (endA_gidOf k s p2, endA_gidOf (k + 1) s' p2', b.params s c) ∈ (endA_table iid).edges := by
  obtain ⟨hk_eq, hs_eq, hp2_eq⟩ := endA_decode_state hlt (by omega) hrc hrt hh6 hag
  set g := endA_gidOf k s p2
  have hinv' : s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age := by
    have hage' := frozenTransitions_age_ge_neg1 hag htr
    unfold frozenTransitions at htr; split_ifs at htr
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
      obtain ⟨b0, ⟨_, hbud0⟩, hpair⟩ := htr
      have hs' : s' = frozenNormalize 1 (frozenAdvance s (k + 2) c b0) := (Prod.mk.inj hpair).2.symm
      have hc1 := frozenNormalize_cap1_counters hbud0
      rw [hs']; exact ⟨hc1.2.2, hc1.1, hc1.2.1, hs' ▸ hage'⟩
    · simp at htr
  obtain ⟨b', s'', htr_sl, hpar_eq, hbud_eq, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 1 (endA_gFS.get g) (endA_gK.get g + 2) c := by
    rw [← hk_eq, ← hs_eq]; exact htr_sl
  have hgt := endA_gTrans_all g hlt
  unfold endA_checkGTransOne at hgt
  simp only [show ¬ 23 ≤ endA_gK.get g by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hgt
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hgt c (mem_allCols5 hc)) (b', s'') htr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have htot'' : s''.total = s'.total := by have := congrArg FrozenState.total hsl_eq; simpa only [stripLB_total] using this
  have hp2_e : endA_nextP2 (endA_gFS.get g) s'' c b' (endA_gP2.get g) = endA_nextP2 s s' c b p2 := by
    rw [← hs_eq, ← hp2_eq]; unfold endA_nextP2; rw [stripLB_total, htot'', hbud_eq]
    have hprev : (stripLB s).prev = s.prev := rfl
    have hox0 : ((stripLB s).inOneX.val == 0) = (s.inOneX.val == 0) := by
      unfold stripLB; dsimp; split_ifs with hz <;> simp [hz]
    rw [hprev, hox0]; split_ifs with h0 h01
    · rfl
    · rfl
    · have hst' : s'.total = 1 := by
        have hle' : s'.total ≤ 1 := by unfold FrozenState.total runDefect; simp [hinv'.2.1, hinv'.2.2.1]; omega
        have hne0' : s'.total ≠ 0 := by intro hz; exact h0 (by simp [hz])
        omega
      have hrc1 : s.rClosed = 1 := by
        have hne : s.total ≠ 0 := by intro hz; exact h01 (by simp [hz, hst'])
        unfold FrozenState.total runDefect at hne; simp [hrt, hh6] at hne; omega
      simp [hrc1]
  have hgid_eq : endA_gidOf (k + 1) s' (endA_nextP2 s s' c b p2) =
      endA_gidOf (endA_gK.get g + 1) s'' (endA_nextP2 (endA_gFS.get g) s'' c b' (endA_gP2.get g)) := by
    rw [← hk_eq, hp2_e]; unfold endA_gidOf
    have hpp' : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
    have hp' : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
    rw [hpp', hp', hsl_eq]
  dsimp only; rw [hgid_eq]; refine ⟨h1.1, hinv', ?_⟩
  obtain ⟨e, he_mem, he_ok⟩ := List.any_eq_true.mp h1.2
  simp only [Bool.and_eq_true, beq_iff_eq] at he_ok
  have hpar_g : endA_rcps.get e.2 = b.params s c := by rw [he_ok.2, ← hs_eq]; exact hpar_eq
  rw [← he_ok.1, ← hpar_g]; exact mkFixTableV2_mem_edges hlt he_mem

private lemma endA_extByVExt_sound {kind p1 pout : Nat} {m2 hRm1 hRm hLm merged : Bool}
    (hk : kind ≤ 4) (hpout : pout < endA_NoutMax)
    (hcov : checkPoolExtByVExt endA_Mv endA_pools endA_vExt (endA_specId kind m2 hRm1 hRm hLm merged) p1 pout = true) :
    (kind = 0 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (poolExtractRunToFrontier m2 hRm1 hRm hLm merged false false 0 (decodePoolI endA_stMap endA_vecs (endA_pools.get p1))) = true) ∧
    (kind = 1 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (poolExtractRunToFrontier m2 hRm1 hRm hLm merged false true 0 (decodePoolI endA_stMap endA_vecs (endA_pools.get p1))) = true) ∧
    (kind = 2 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (poolExtractRunToM1In m2 hRm1 hRm hLm merged false (decodePoolI endA_stMap endA_vecs (endA_pools.get p1))) = true) ∧
    (kind = 3 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (DPEval.poolStepPlain13 0 true true false
          (poolExtractRunToFrontier m2 hRm1 hRm hLm merged false false 1 (decodePoolI endA_stMap endA_vecs (endA_pools.get p1)))) = true) ∧
    (kind = 4 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (DPEval.poolStepPlain13 0 false true false
          (poolExtractRunToFrontier m2 hRm1 hRm hLm merged false false 1 (decodePoolI endA_stMap endA_vecs (endA_pools.get p1)))) = true) := by
  have hpout_ok := endA_outPool_all pout hpout
  unfold endA_checkOutPoolOne at hpout_ok
  set sp := endA_specId kind m2 hRm1 hRm hLm merged
  have hsp_all : ∀ k ≤ 4, ∀ b0 b1 b2 b3 b4 : Bool,
      let sp' := ((((k * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)
      sp' < 160 ∧ (sp' % 2 == 1) = b4 ∧ ((sp' / 2) % 2 == 1) = b3 ∧ (((sp' / 2) / 2) % 2 == 1) = b2 ∧
      ((((sp' / 2) / 2) / 2) % 2 == 1) = b1 ∧ (((((sp' / 2) / 2) / 2) / 2) % 2 == 1) = b0 ∧
      (((((sp' / 2) / 2) / 2) / 2) / 2) = k := by
    intro k hk' b0 b1 b2 b3 b4
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  obtain ⟨hsp_lt, h4, h3, h2, h1, h0, hkd⟩ := hsp_all kind hk m2 hRm1 hRm hLm merged
  have hrow := endA_exttbl_all sp hsp_lt
  unfold endA_checkExtTblRow at hrow; dsimp only at hrow
  have h4' : (sp % 2 == 1) = merged := h4
  have h3' : ((sp / 2) % 2 == 1) = hLm := h3
  have h2' : (((sp / 2) / 2) % 2 == 1) = hRm := h2
  have h1' : ((((sp / 2) / 2) / 2) % 2 == 1) = hRm1 := h1
  have h0' : (((((sp / 2) / 2) / 2) / 2) % 2 == 1) = m2 := h0
  have hkd' : (((((sp / 2) / 2) / 2) / 2) / 2) = kind := hkd
  rw [h4', h3', h2', h1', h0', hkd'] at hrow
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; exact poolExtFrontierByVExt_sound hpout_ok endA_vext_all hcov hrow
  · subst h; exact poolExtFrontierByVExt_sound hpout_ok endA_vext_all hcov hrow
  · subst h; exact poolExtM1InByVExt_sound hpout_ok endA_vext_all hcov hrow
  · subst h; exact poolExtEndDefectByVExt_sound hpout_ok endA_vext_all hcov hrow
  · subst h; exact poolExtEndDefectByVExt_sound hpout_ok endA_vext_all hcov hrow

private theorem poolLeBool_paretoMap5_fast {α β γ δ ε ζ : Type}
    {leB : ζ → ζ → Bool} {leB4 : ε → ε → Bool} {leB3 : δ → δ → Bool} {leB2 : γ → γ → Bool} {leB1 : β → β → Bool}
    {f : α → β} {g : β → γ} {k : γ → δ} {m : δ → ε} {n : ε → ζ} {A : List ζ} {P : List α}
    (h : P.all (fun x => A.any (fun a => leB a (n (m (k (g (f x))))))) = true) :
    poolLeBool leB A (paretoMap leB n (paretoMap leB4 m (paretoMap leB3 k (paretoMap leB2 g (paretoMap leB1 f P))))) = true := by
  apply poolLeBool_paretoMap4_fast
  rw [List.all_eq_true]; intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_paretoMap hb
  exact List.all_eq_true.mp h x hx

theorem endA_init_std {iid : Nat} (hiid : iid < endA_Ninp)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (endA_inpPin.get iid) = (.std P13, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := endA_gidOf 0 (frozenInit c1) false
    let et0 := endA_inpEt0.get iid
    g0 < endA_NG ∧
    poolLeBool DP10.leBool ((endA_table iid).poolAt g0)
      (poolInitRunFromFrontier et0 false c1.hasL c1.qExt
        (DPEval.poolStepPlain13 1 et0 tL_in (tL_in && et0)
          (poolPrepNonM1 tL_in et0 (endA_inpFirst.get iid) (endA_inpEm.get iid) P13))) = true := by
  have hc := endA_init_all iid hiid; unfold endA_checkInitOne at hc
  have hmem_c1 : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by cases c1 <;> simp_all
  have h1c := List.all_eq_true.mp hc c1 hmem_c1; rw [Bool.and_eq_true, decide_eq_true_eq] at h1c
  refine ⟨h1c.1, ?_⟩; rw [endA_table, mkFixTableV2_poolAt h1c.1]
  have h2 := h1c.2
  by_cases hp0 : endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false) = 0
  · rw [hp0, endA_pools0]; exact poolLeBool_sink_poolI endA_vecs0 _
  · have hne0 : (endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false) == 0) = false := beq_false_of_ne hp0
    dsimp only at h2; rw [hne0] at h2; simp only [Bool.false_eq_true, ↓reduceIte, hpin] at h2
    have hlift : ∀ f : DP13 → DP10,
        P13.all (fun d => (endA_pools.get (endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false))).any (fun vid => DP10.leBool (decodeVecI endA_stMap (endA_vecs.get vid)) (f d))) = true →
        P13.all (fun d => (decodePoolI endA_stMap endA_vecs (endA_pools.get (endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false)))).any (fun w => DP10.leBool w (f d))) = true := by
      intro f hf; rw [List.all_eq_true]; intro d hd
      obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI endA_stMap (endA_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
    unfold poolPrepNonM1; dsimp only
    cases hcl : (!endA_inpFirst.get iid && endA_inpEm.get iid != 1) <;>
    cases hch : (!endA_inpFirst.get iid && !tL_in && !endA_inpEt0.get iid)
    · simp only [hcl, hch, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h2 ⊢; unfold poolInitRunFromFrontier DPEval.poolStepPlain13; apply poolLeBool_paretoMap2_fast; exact hlift _ h2
    · simp only [hcl, hch, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier DPEval.poolStepPlain13 DPEval.poolChargeXp13; apply poolLeBool_paretoMap3_fast; exact hlift _ h2
    · simp only [hcl, hch, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h2 ⊢; unfold poolInitRunFromFrontier DPEval.poolStepPlain13 poolCloseS13; apply poolLeBool_paretoMap3_fast; exact hlift _ h2
    · simp only [hcl, hch, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier DPEval.poolStepPlain13 DPEval.poolChargeXp13 poolCloseS13; apply poolLeBool_paretoMap4_fast; exact hlift _ h2

theorem endA_init_m1 {iid : Nat} (hiid : iid < endA_Ninp)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (endA_inpPin.get iid) = (.m1 P14, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := endA_gidOf 0 (frozenInit c1) false
    let et0 := endA_inpEt0.get iid
    let P1 := if et0 then poolStepA5FromM1 P14
              else DPEval.poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14))
    g0 < endA_NG ∧
    poolLeBool DP10.leBool ((endA_table iid).poolAt g0) (poolInitRunFromFrontier et0 false c1.hasL c1.qExt P1) = true := by
  have hc := endA_init_all iid hiid; unfold endA_checkInitOne at hc
  have hmem_c1 : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by cases c1 <;> simp_all
  have h1c := List.all_eq_true.mp hc c1 hmem_c1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1c
  refine ⟨h1c.1, ?_⟩; rw [endA_table, mkFixTableV2_poolAt h1c.1]
  have h2 := h1c.2
  by_cases hp0 : endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false) = 0
  · rw [hp0, endA_pools0]; exact poolLeBool_sink_poolI endA_vecs0 _
  · simp only [hp0, beq_iff_eq, ↓reduceIte, hpin] at h2
    have hlift : ∀ f : DP14 → DP10,
        P14.all (fun d => (endA_pools.get (endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false))).any (fun vid => DP10.leBool (decodeVecI endA_stMap (endA_vecs.get vid)) (f d))) = true →
        P14.all (fun d => (decodePoolI endA_stMap endA_vecs (endA_pools.get (endA_nodePool iid (endA_gidOf 0 (frozenInit c1) false)))).any (fun w => DP10.leBool w (f d))) = true := by
      intro f hf; rw [List.all_eq_true]; intro d hd
      obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI endA_stMap (endA_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
    cases het : endA_inpEt0.get iid with
    | true => simp only [het, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier poolStepA5FromM1; apply poolLeBool_paretoMap2_fast; exact hlift _ h2
    | false => simp only [het, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier DPEval.poolStepPlain13 DPEval.poolChargeXp13 poolCloseM1NonTri; apply poolLeBool_paretoMap4_fast; exact hlift _ h2

theorem endA_edge_multi_sound {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hmulti : endA_isMultiCid cid = true) :
    let iid := endA_edgeIid.get eid
    iid < endA_Ninp ∧ endA_inpPin.get iid = pid_in ∧ endA_inpEm.get iid = em_in ∧
    endA_inpFirst.get iid = is_first ∧ endA_inpEt0.get iid = endA_cidEt0 cid ∧
    (∀ P13 tL_in, poolGet pid_in = (.std P13, tL_in) → em_in ≠ 1 ∨ is_first = true) ∧
    (∃ A : List DP13, poolGet pid_out = (.std A, endA_cidTlOut cid)) ∧
    (if endA_isDECid cid then em_out = 0 else em_out ≤ 2) ∧
    ∀ g ∈ endA_tgtNodes.get cid, g < endA_NG →
      let m2 := decide (1 ≤ endA_gK.get g)
      let s := endA_gFS.get g
      match endA_cidKind cid em_out with
      | 0 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0 ((endA_table iid).poolAt g)) = true
      | 1 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0 ((endA_table iid).poolAt g)) = true
      | 2 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (poolExtractRunToM1In m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false ((endA_table iid).poolAt g)) = true
      | 3 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (DPEval.poolStepPlain13 0 true true false
            (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 1 ((endA_table iid).poolAt g))) = true
      | _ => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (DPEval.poolStepPlain13 0 false true false
            (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 1 ((endA_table iid).poolAt g))) = true := by
  have hc := endA_edge_all eid heid; unfold endA_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  unfold endA_isMultiCid at hmulti
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hmulti
  have hor : ((endA_isA5Cid cid || endA_isAntCid cid) || endA_isDECid cid) = true := hmulti.1
  have hne97 : (cid == 97 || cid == 106) = false := by simp [hmulti.2.1, hmulti.2.2]
  simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hc; cases hc
    | std A =>
      rw [hpo] at hc
      by_cases htlo : (tLo != endA_cidTlOut cid) = true
      · simp [htlo] at hc
      · simp only [htlo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        have htlo_eq : tLo = endA_cidTlOut cid := by clear * - htlo; cases tLo <;> cases h : endA_cidTlOut cid <;> simp_all
        have hM := hc.2; simp only [hne97, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hM
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hiid_lt, hpout_lt⟩, hpin_eq⟩, hemi_eq⟩, hisf_eq⟩, het0_eq⟩, hem_ok⟩, hemin_ok⟩, hall_g⟩ := hM
        refine ⟨hiid_lt, hpin_eq, hemi_eq, hisf_eq, het0_eq, ?_, ⟨A, by rw [htlo_eq]⟩, ?_, ?_⟩
        · intro P13 tL_in hpi; rw [hpi] at hemin_ok
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hemin_ok; exact hemin_ok
        · by_cases hde : endA_isDECid cid = true
          · have hna : (endA_isA5Cid cid || endA_isAntCid cid) = false := by
              unfold endA_isDECid at hde; unfold endA_isA5Cid endA_isAntCid
              revert hde; generalize cid = x; intro hde
              simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hde
              rcases hde with ⟨y, hy, hyx⟩; have := Nat.eq_of_beq_eq_true hyx; subst this
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [hde, hna] at hem_ok ⊢; exact hem_ok
          · have ha : (endA_isA5Cid cid || endA_isAntCid cid) = true := by simp_all
            simp [hde, ha] at hem_ok ⊢; exact hem_ok
        · intro g hg hg_lt
          have h1 := List.all_eq_true.mp hall_g g hg
          have hkind_le : endA_cidKind cid em_out ≤ 4 := by unfold endA_cidKind; split_ifs <;> omega
          have hres := endA_extByVExt_sound hkind_le hpout_lt h1
          rw [endA_table, mkFixTableV2_poolAt hg_lt]
          rcases (by omega : endA_cidKind cid em_out = 0 ∨ endA_cidKind cid em_out = 1 ∨ endA_cidKind cid em_out = 2 ∨ endA_cidKind cid em_out = 3 ∨ endA_cidKind cid em_out = 4) with h0 | h1' | h2' | h3' | h4'
          · simp only [h0]; exact hres.1 h0
          · simp only [h1']; exact hres.2.1 h1'
          · simp only [h2']; exact hres.2.2.1 h2'
          · simp only [h3']; exact hres.2.2.2.1 h3'
          · simp only [h4']; exact hres.2.2.2.2 h4'

theorem endA_edge_d3_std {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hd3 : (endA_isD3ACid cid || endA_isK0DECid cid) = true)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet pid_in = (.std P13, tL_in)) :
    let et0 := endA_cidEt0 cid
    let etL := endA_cidTlOut cid
    em_out = 0 ∧ (em_in ≠ 1 ∨ is_first = true) ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, etL) ∧
      poolLeBool DP13.leBool A
        (if endA_isDECid cid then
          DPEval.poolStepPlain13 0 etL true false
            (DPEval.poolStepPlain13 1 true et0 false
              (DPEval.poolStepPlain13 1 et0 tL_in (tL_in && et0)
                (poolPrepNonM1 tL_in et0 is_first em_in P13)))
         else
          DPEval.poolStepPlain13 0 true true false
            (DPEval.poolStepPlain13 0 true et0 false
              (DPEval.poolStepPlain13 1 et0 tL_in (tL_in && et0)
                (poolPrepNonM1 tL_in et0 is_first em_in P13)))) = true := by
  have hc := endA_edge_all eid heid; unfold endA_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  have hcid_cases : cid = 97 ∨ cid = 106 ∨ cid = 157 ∨ cid = 189 ∨ cid = 237 ∨ cid = 241 ∨ cid = 244 ∨ cid = 248 := by
    unfold endA_isD3ACid endA_isK0DECid at hd3; simp only [Bool.or_eq_true, beq_iff_eq] at hd3; tauto
  have hor : ((endA_isA5Cid cid || endA_isAntCid cid) || endA_isDECid cid) = true := by
    rcases hcid_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hc; cases hc
    | std A =>
      rw [hpo] at hc
      by_cases htlo : (tLo != endA_cidTlOut cid) = true
      · simp [htlo] at hc
      · simp only [htlo, Bool.false_eq_true, ↓reduceIte, hd3] at hc
        rw [Bool.and_eq_true] at hc
        have htlo_eq : tLo = endA_cidTlOut cid := by clear * - htlo; cases tLo <;> cases h : endA_cidTlOut cid <;> simp_all
        have hd3c := hc.1; unfold endA_checkD3Fast at hd3c
        by_cases hem0 : (em_out != 0) = true
        · simp [hem0] at hd3c
        · have hem0' : em_out = 0 := by simp at hem0; exact hem0
          simp only [hem0, Bool.false_eq_true, ↓reduceIte, hpin] at hd3c
          rw [Bool.and_eq_true] at hd3c
          have hem_in' : em_in ≠ 1 ∨ is_first = true := by
            have h1 := hd3c.1; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h1; exact h1
          refine ⟨hem0', hem_in', A, by rw [htlo_eq], ?_⟩
          unfold poolPrepNonM1; dsimp only
          have hd3p := hd3c.2
          cases hde : endA_isDECid cid <;>
          cases hcl : (!is_first && em_in != 1) <;>
          cases hch : (!is_first && !tL_in && !endA_cidEt0 cid) <;>
          · simp only [hde, hcl, hch, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hd3p ⊢
            simp only [DPEval.poolStepPlain13, DPEval.poolChargeXp13, poolCloseS13]
            first
            | (apply poolLeBool_paretoMap5_fast; exact hd3p)
            | (apply poolLeBool_paretoMap4_fast; exact hd3p)
            | (apply poolLeBool_paretoMap3_fast; exact hd3p)

theorem endA_edge_d3_m1 {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hd3 : (endA_isD3ACid cid || endA_isK0DECid cid) = true)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet pid_in = (.m1 P14, tL_in)) :
    let et0 := endA_cidEt0 cid
    let etL := endA_cidTlOut cid
    em_out = 0 ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, etL) ∧
      poolLeBool DP13.leBool A
        (if endA_isDECid cid then
          if et0 then
            DPEval.poolStepPlain13 0 etL true false (DPEval.poolStepPlain13 1 true true false (poolStepA5FromM1 P14))
          else
            DPEval.poolStepPlain13 0 etL true false
              (DPEval.poolStepPlain13 1 true false false
                (DPEval.poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14))))
         else
          if et0 then
            DPEval.poolStepPlain13 0 true true false (DPEval.poolStepPlain13 0 true true false (poolStepA5FromM1 P14))
          else
            DPEval.poolStepPlain13 0 true true false
              (DPEval.poolStepPlain13 0 true false false
                (DPEval.poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14))))) = true := by
  have hc := endA_edge_all eid heid; unfold endA_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  have hcid_cases : cid = 97 ∨ cid = 106 ∨ cid = 157 ∨ cid = 189 ∨ cid = 237 ∨ cid = 241 ∨ cid = 244 ∨ cid = 248 := by
    unfold endA_isD3ACid endA_isK0DECid at hd3; simp only [Bool.or_eq_true, beq_iff_eq] at hd3; tauto
  have hor : ((endA_isA5Cid cid || endA_isAntCid cid) || endA_isDECid cid) = true := by
    rcases hcid_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hc; cases hc
    | std A =>
      rw [hpo] at hc
      by_cases htlo : (tLo != endA_cidTlOut cid) = true
      · simp [htlo] at hc
      · simp only [htlo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hd3] at hc
        have htlo_eq : tLo = endA_cidTlOut cid := by clear * - htlo; cases tLo <;> cases h : endA_cidTlOut cid <;> simp_all
        have hd3c := hc.1; unfold endA_checkD3Fast at hd3c
        by_cases hem0 : (em_out != 0) = true
        · simp [hem0] at hd3c
        · have hem0' : em_out = 0 := by simp at hem0; exact hem0
          simp only [hem0, Bool.false_eq_true, ↓reduceIte, hpin] at hd3c
          refine ⟨hem0', A, by rw [htlo_eq], ?_⟩
          cases hde : endA_isDECid cid <;> cases het0 : endA_cidEt0 cid <;>
          · simp only [hde, het0, Bool.false_eq_true, ↓reduceIte] at hd3c ⊢
            simp only [DPEval.poolStepPlain13, DPEval.poolChargeXp13, poolStepA5FromM1, poolCloseM1NonTri]
            first
            | (apply poolLeBool_paretoMap5_fast; exact hd3c)
            | (apply poolLeBool_paretoMap3_fast; exact hd3c)

theorem endA_tgt_complete {g : Nat} (hg : g < endA_NG) :
    endA_checkTgtOne g = true :=
  endA_tgt_all g hg

end Erdos1066.Lower19_72.CertRuleEndA
